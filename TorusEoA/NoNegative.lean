import TorusEoA.ContractNetStatement
import TorusEoA.Reduce
import TorusEoA.Rivals

/-!
# No negative vector rates (`prop:nonneg`, torus paper L827–830, L889–905)

At `p = 1/2`, for a fixed pair `F`. Scales `n = 3^r`, `k = K r`, `τ = δ_k / 16`. The final
statement `noNegative` is exactly the hypothesis `hneg` of `expandingOnAverage_of_twoCriteria`,
under `TreeLossBound`, freeness almost surely for stationary laws, and `lem:contractnet`
(`ContractNetHolds`, `ContractNetStatement.lean`).

* Step 1, `lem:rivals` for tuples (L787–806). `bernoulli_hitAt_inter_le`: conditionally on the
  first `s` letters, a retained block lands near a fixed point with probability `≤ 2^{-k}`.
  `bernoulli_many_hitsAt_le`: many hits of one path against a fixed finite target set, from
  `measure_many_hits_le` with the filtration `prefixFiltration`. `pi_many_nonprivate_le`:
  conditioning on the other paths (`measurePreserving_piFinSuccAbove` and Fubini), a nonprivate
  mark is a hit against their at most `q (n + 1)` vertices. `tendsto_rivals_bound` and
  `tupleRivalsHolds`: the bound tends to zero uniformly in the root.
* Step 2, early private visits (L889–895). `NoEarlyPrivate`, `EarlyPrivateHolds`;
  `exists_many_of_noEarlyPrivate` (counting) and `earlyPrivateHolds_of_rivals` (Markov's
  inequality with `tendsto_nonmarks`, and `TupleRivalsHolds`).
* Step 3, Jensen (L897–901). `lintegral_pow_le_of_prob`: `(∫ f)^q ≤ ∫ f^q`;
  `tendsto_measure_contract`: `(ρ ⊗ β){S_n ≤ -a n} → 0` along `n = 3^r`.
* Step 4, Fatou (L903–905). `exists_rat_of_limsup_lt_zero` and `noNegative_of_earlyPrivate`.
-/
open MeasureTheory Filter Topology

namespace TorusEoA

/-- **Finite-power Jensen inequality** on a probability space: `(∫ f)^q ≤ ∫ f^q`. -/
lemma lintegral_pow_le_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ENNReal} (hf : Measurable f) (q : ℕ) (hq : 1 ≤ q) :
    (∫⁻ a, f a ∂μ) ^ q ≤ ∫⁻ a, f a ^ q ∂μ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) (p := 1) (q := (q : ℝ)) one_pos
    (by exact_mod_cast hq) μ hf.aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, div_one] at h
  calc (∫⁻ a, f a ∂μ) ^ q = (∫⁻ a, f a ∂μ) ^ (q : ℝ) := (ENNReal.rpow_natCast _ _).symm
    _ ≤ ((∫⁻ a, f a ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ))) ^ (q : ℝ) := ENNReal.rpow_le_rpow h hq0.le
    _ = ∫⁻ a, f a ^ (q : ℝ) ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ = ∫⁻ a, f a ^ q ∂μ := by simp_rw [ENNReal.rpow_natCast]

/-- If `m_r^q ≤ ε + e_r` eventually for every `ε > 0`, and `e_r → 0`, then `m_r → 0`. -/
lemma tendsto_zero_of_pow_le_add {m e : ℕ → ENNReal} {q : ℕ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, m r ^ q ≤ ENNReal.ofReal ε + e r) :
    Tendsto m atTop (𝓝 0) := by
  -- first `m_r^q → 0`
  have hpow : Tendsto (fun r => m r ^ q) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · exact Eventually.of_forall fun _ => le_top
    have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    have hε : 0 < (δ / 2).toReal := ENNReal.toReal_pos hδ2.ne' (ENNReal.div_ne_top hδt
      two_ne_zero)
    filter_upwards [h _ hε, ENNReal.tendsto_nhds_zero.1 he _ hδ2] with r h1 h2
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hδt two_ne_zero)] at h1
    calc m r ^ q ≤ δ / 2 + e r := h1
      _ ≤ δ / 2 + δ / 2 := add_le_add le_rfl h2
      _ = δ := ENNReal.add_halves δ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hεq : 0 < ε ^ q := ENNReal.pow_pos hε q
  have hεqt : ε ^ q ≠ ⊤ := ENNReal.pow_ne_top hεt
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hpow _ (ENNReal.half_pos hεq.ne')] with r hr
  by_contra hlt
  push Not at hlt
  have h1 : ε ^ q ≤ m r ^ q := pow_le_pow_left₀ (zero_le) hlt.le q
  have h2 := ENNReal.half_lt_self hεq.ne' hεqt
  exact absurd (h1.trans hr) (not_le.2 h2)

/-- If `limsup f(l)/l < 0`, some rational `a > 0` has `f(3^r) ≤ -a 3^r` for all large `r`.
No boundedness is needed: in `ℝ`, `sInf` of an empty or unbounded-below set is `0`. -/
lemma exists_rat_of_limsup_lt_zero (f : ℕ → ℝ) (h : limsup (fun l : ℕ => f l / l) atTop < 0) :
    ∃ a : ℚ, 0 < a ∧ ∀ᶠ r in atTop, f (3 ^ r) ≤ -(a : ℝ) * (3 : ℝ) ^ r := by
  rw [Filter.limsup_eq] at h
  set T := {c : ℝ | ∀ᶠ n in atTop, f n / n ≤ c} with hT
  have hne : T.Nonempty := by
    by_contra hT0
    rw [Set.not_nonempty_iff_eq_empty] at hT0
    rw [hT0, Real.sInf_empty] at h
    exact lt_irrefl _ h
  obtain ⟨c, hcT, hc⟩ := exists_lt_of_csInf_lt hne h
  obtain ⟨b, hcb, hb0⟩ := exists_rat_btwn hc
  have hb : b < 0 := by exact_mod_cast hb0
  refine ⟨-b, neg_pos.2 hb, ?_⟩
  have h3 : Tendsto (fun r : ℕ => 3 ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h3.eventually hcT] with r hr
  have hpos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos] at hr
  push_cast at hr hpos ⊢
  nlinarith

/-- The bound of `lem:rivals` tends to zero: `k 2^{n/k+1} (q (n+1) 2^{-k})^{m/k} → 0` with
`n = 3^r`, `k = K r` (`K ≥ 4`) and `m = ⌈b n⌉`. -/
lemma tendsto_rivals_bound (K : ℕ) (hK : 4 ≤ K) (q : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun r : ℕ => ((K * r : ℕ) : ℝ) * 2 ^ (3 ^ r / (K * r) + 1) *
      (((q * (3 ^ r + 1) : ℕ) : ℝ) * (1 / 2) ^ (K * r)) ^ (⌈b * (3 : ℝ) ^ r⌉₊ / (K * r)))
      atTop (𝓝 0) := by
  obtain ⟨L, hL1, hLb⟩ : ∃ L : ℕ, 1 ≤ L ∧ 1 ≤ b * L := by
    refine ⟨⌈1 / b⌉₊ + 1, by omega, ?_⟩
    have := Nat.le_ceil (1 / b)
    have h2 : (1 / b) * b = 1 := by field_simp
    push_cast
    nlinarith
  set P : ℕ → ℝ := fun r => ((q * (3 ^ r + 1) : ℕ) : ℝ) * (1 / 2) ^ (K * r) with hPdef
  have hP0 : ∀ r, 0 ≤ P r := fun r => by positivity
  have hP : Tendsto P atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16)
      (by norm_num : (3 / 16 : ℝ) < 1)).const_mul (2 * q : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero hP0 (fun r => ?_) h
    have h1 : ((q * (3 ^ r + 1) : ℕ) : ℝ) ≤ 2 * q * 3 ^ r := by
      push_cast
      have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
    have h2 : (1 / 2 : ℝ) ^ (K * r) ≤ (1 / 16) ^ r := by
      calc (1 / 2 : ℝ) ^ (K * r) ≤ (1 / 2) ^ (4 * r) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
        _ = (1 / 16) ^ r := by rw [pow_mul]; norm_num
    calc P r ≤ (2 * q * 3 ^ r) * (1 / 16) ^ r := by
          simp only [hPdef]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * q * (3 / 16) ^ r := by rw [mul_assoc, ← mul_pow]; norm_num
  have hevP : ∀ᶠ r in atTop, P r ≤ (1 / 4) ^ L :=
    (hP.eventually (gt_mem_nhds (by positivity))).mono fun r h => h.le
  have hev2 : ∀ᶠ r : ℕ in atTop, 2 * K * (r : ℝ) ^ 2 ≤ 3 ^ r := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 3)
    have hK0 : (0 : ℝ) < 2 * K := by positivity
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * K)))]
      with r hr
    rw [div_lt_iff₀ (by positivity)] at hr
    have : (2 * K : ℝ) * (1 / (2 * K) * 3 ^ r) = 3 ^ r := by field_simp
    nlinarith
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).const_mul
    (2 * 4 ^ L * K : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hlim
  filter_upwards [hevP, hev2, eventually_ge_atTop 1] with r hPr hr2 hr1
  set k := K * r with hk
  set n := 3 ^ r with hn
  set m := ⌈b * (3 : ℝ) ^ r⌉₊ with hm
  have hk1 : 1 ≤ k := by nlinarith
  -- `n / k ≥ 2 r`
  have ha : 2 * r ≤ n / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : ((2 * r * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [hk, hn]; push_cast; nlinarith
    exact_mod_cast this
  -- `L (m / k) + L ≥ n / k`
  have hLm : n ≤ L * m := by
    have h1 : b * (3 : ℝ) ^ r ≤ m := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ L * m := by
      rw [hn]; push_cast
      have h3 : (0 : ℝ) ≤ 3 ^ r := by positivity
      nlinarith
    exact_mod_cast h2
  have hj : n / k ≤ L * (m / k) + L := by
    apply Nat.div_le_of_le_mul
    have := Nat.div_add_mod m k
    have := Nat.mod_lt m (show 0 < k by omega)
    nlinarith
  set a := n / k with ha_def
  set j := m / k with hj_def
  have hpow : P r ^ j ≤ ((1 / 4 : ℝ) ^ L) ^ j := pow_le_pow_left₀ (hP0 r) hPr j
  have hq4 : ((1 / 4 : ℝ) ^ L) ^ j ≤ 4 ^ L * (1 / 2) ^ (2 * a) := by
    have e1 : ((1 / 4 : ℝ) ^ L) ^ j = (1 / 4) ^ (L * j + L) * 4 ^ L := by
      rw [← pow_mul, pow_add, mul_assoc, ← mul_pow]; norm_num
    have e2 : (1 / 2 : ℝ) ^ (2 * a) = (1 / 4) ^ a := by rw [pow_mul]; norm_num
    rw [e1, e2, mul_comm ((4 : ℝ) ^ L)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (by positivity)
  have h2a : (2 : ℝ) ^ (a + 1) * (1 / 2) ^ (2 * a) = 2 * (1 / 2) ^ a := by
    rw [pow_succ, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
    have : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
    linear_combination (2 * (1 / 2 : ℝ) ^ a) * this
  have hra : (1 / 2 : ℝ) ^ a ≤ (1 / 4) ^ r := by
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ (2 * r) := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = (1 / 4) ^ r := by rw [pow_mul]; norm_num
  have hk0 : (0 : ℝ) ≤ ((K * r : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((K * r : ℕ) : ℝ) * 2 ^ (a + 1) * P r ^ j
      ≤ ((K * r : ℕ) : ℝ) * 2 ^ (a + 1) * (4 ^ L * (1 / 2) ^ (2 * a)) := by
        gcongr
        exact hpow.trans hq4
    _ = 4 ^ L * ((K * r : ℕ) : ℝ) * (2 ^ (a + 1) * (1 / 2) ^ (2 * a)) := by ring
    _ = 4 ^ L * ((K * r : ℕ) : ℝ) * (2 * (1 / 2) ^ a) := by rw [h2a]
    _ ≤ 4 ^ L * ((K * r : ℕ) : ℝ) * (2 * (1 / 4) ^ r) := by gcongr
    _ = 2 * 4 ^ L * K * ((r : ℝ) ^ 1 / 4 ^ r) := by
        rw [one_div_pow (4 : ℝ) r]
        push_cast
        ring

namespace ConservativePair

variable (F : ConservativePair)

/-- Some path of the tuple has no early (`1 ≤ t ≤ ⌊η n⌋`) visit private at radius `τ`. -/
def NoEarlyPrivate (B : ℝ) (J K : ℕ) (η : ℝ) (q r : ℕ) (x : Torus) (ωs : Fin q → ℕ → Bool) :
    Prop :=
  ∃ p : Fin q, ∀ t, 1 ≤ t → t ≤ ⌊η * (3 : ℝ) ^ r⌋₊ →
    ¬ F.TuplePrivate x ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t

/-- Steps 1–2 of `prop:nonneg`: under `ν ⊗ β^q`, for every stationary law `ν` of free points,
every path of the tuple has an early private visit with probability tending to one. -/
def EarlyPrivateHolds (B : ℝ) (J K : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ q : ℕ, ∀ ν : Measure Torus, IsProbabilityMeasure ν →
    IsStationary F.1.torusMap F.2.torusMap ν → (∀ᵐ x ∂ν, F.IsFree x) →
    Tendsto (fun r => (ν.prod (Measure.pi fun _ : Fin q => bernoulli))
      {p | F.NoEarlyPrivate B J K η q r p.1 p.2}) atTop (𝓝 0)

lemma measurable_fwdPos_tuple {q : ℕ} (p : Fin q) (t : ℕ) :
    Measurable fun z : Torus × (Fin q → ℕ → Bool) => F.fwdPos z.1 (z.2 p) t :=
  (F.measurable_fwdPos t).comp (measurable_fst.prodMk ((measurable_pi_apply p).comp measurable_snd))

lemma measurableSet_noEarlyPrivate (B : ℝ) (J K : ℕ) (η : ℝ) (q r : ℕ) :
    MeasurableSet {z : Torus × (Fin q → ℕ → Bool) | F.NoEarlyPrivate B J K η q r z.1 z.2} := by
  refine measurableSet_setOfPred.2 ?_
  unfold NoEarlyPrivate TuplePrivate
  refine Measurable.exists fun p => Measurable.forall fun t => ?_
  refine measurable_const.imp (measurable_const.imp (Measurable.not ?_))
  refine Measurable.forall fun p' => Measurable.forall fun i => ?_
  refine measurable_const.imp (measurable_const.imp ?_)
  exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const
    ((F.measurable_fwdPos_tuple p t).dist (F.measurable_fwdPos_tuple p' i)))

/-- **Jensen and `lem:contractnet`** (L897–901): along `n = 3^r`, the probability
`(ρ ⊗ β){S_n ≤ -a n}` tends to zero. With `u_n(z) = β{S_n(z, ·) ≤ -a n}`,
`(∫ u_n dρ)^q ≤ ∫ u_n^q dρ ≤ ε + (ν ⊗ β^q)(NoEarlyPrivate)`. -/
theorem tendsto_measure_contract (B : ℝ) (J K : ℕ) (hearly : F.EarlyPrivateHolds B J K)
    (ρ : Measure Bundle) (hρ : F.IsStationaryLift ρ)
    (hfreeν : ∀ᵐ x ∂(ρ.map Prod.fst), F.IsFree x)
    (a η : ℝ) (q : ℕ) (hη : 0 < η) (hc : F.ContractNetHolds B J K a η q) :
    Tendsto (fun r : ℕ => (ρ.prod bernoulli) {p : Bundle × (ℕ → Bool) |
      F.S (3 ^ r) p.1 p.2 ≤ -a * (3 : ℝ) ^ r}) atTop (𝓝 0) := by
  have := hρ.1
  set ν := ρ.map Prod.fst with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 ‹_›
  set β := Measure.pi fun _ : Fin q => bernoulli with hβ
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · exfalso
      obtain ⟨z⟩ : Nonempty Bundle := inferInstance
      obtain ⟨r, hr⟩ := (hc (1 / 2) (by norm_num)).exists
      have huniv : F.ContractEvent B J K a η 0 r z = Set.univ :=
        Set.eq_univ_of_forall fun ωs p => p.elim0
      have h1 := hr z
      rw [huniv, measure_univ] at h1
      have : ENNReal.ofReal (1 / 2) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
      exact absurd h1 (not_le.2 this)
    · exact h
  set NE : ℕ → Set (Torus × (Fin q → ℕ → Bool)) :=
    fun r => {p | F.NoEarlyPrivate B J K η q r p.1 p.2} with hNE
  have hNEm : ∀ r, MeasurableSet (NE r) := fun r => F.measurableSet_noEarlyPrivate B J K η q r
  have he := hearly η hη q ν inferInstance (F.isStationary_map_fst ρ hρ) hfreeν
  set A : ℕ → Set (Bundle × (ℕ → Bool)) :=
    fun r => {p | F.S (3 ^ r) p.1 p.2 ≤ -a * (3 : ℝ) ^ r} with hAdef
  have hA : ∀ r, MeasurableSet (A r) := fun r =>
    measurableSet_le (F.measurable_S _) measurable_const
  set g : ℕ → Torus → ENNReal := fun r x => β (Prod.mk x ⁻¹' NE r) with hg
  have hgm : ∀ r, Measurable (g r) := fun r => measurable_measure_prodMk_left (hNEm r)
  set u : ℕ → Bundle → ENNReal := fun r z => bernoulli (Prod.mk z ⁻¹' A r) with hu
  have hum : ∀ r, Measurable (u r) := fun r => measurable_measure_prodMk_left (hA r)
  refine tendsto_zero_of_pow_le_add (q := q) he fun ε hε => ?_
  filter_upwards [hc ε hε] with r hr
  have hpt : ∀ z : Bundle, u r z ^ q ≤ ENNReal.ofReal ε + g r z.1 := by
    intro z
    have hpi : u r z ^ q = β (Set.univ.pi fun _ : Fin q => Prod.mk z ⁻¹' A r) := by
      rw [hβ, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpi]
    have hsub : (Set.univ.pi fun _ : Fin q => Prod.mk z ⁻¹' A r) ⊆
        F.ContractEvent B J K a η q r z ∪ Prod.mk z.1 ⁻¹' NE r := by
      intro ωs hωs
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage, hAdef,
        Set.mem_ofPred_eq] at hωs
      by_cases hall : ∀ p : Fin q, ∃ t, 1 ≤ t ∧ t ≤ ⌊η * (3 : ℝ) ^ r⌋₊ ∧
          F.TuplePrivate z.1 ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t
      · left
        exact fun p => ⟨hall p, hωs p⟩
      · right
        push Not at hall
        obtain ⟨p, hp⟩ := hall
        exact ⟨p, fun t h1 h2 => hp t h1 h2⟩
    calc β (Set.univ.pi fun _ : Fin q => Prod.mk z ⁻¹' A r)
        ≤ β (F.ContractEvent B J K a η q r z ∪ Prod.mk z.1 ⁻¹' NE r) := measure_mono hsub
      _ ≤ β (F.ContractEvent B J K a η q r z) + β (Prod.mk z.1 ⁻¹' NE r) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + g r z.1 := add_le_add (hr z) le_rfl
  calc (ρ.prod bernoulli) (A r) ^ q = (∫⁻ z, u r z ∂ρ) ^ q := by
        rw [Measure.prod_apply (hA r)]
    _ ≤ ∫⁻ z, u r z ^ q ∂ρ := lintegral_pow_le_of_prob ρ (hum r) q hq
    _ ≤ ∫⁻ z, (ENNReal.ofReal ε + g r z.1) ∂ρ := lintegral_mono hpt
    _ = ENNReal.ofReal ε + ∫⁻ z, g r z.1 ∂ρ := by
        rw [lintegral_add_left measurable_const]
        simp
    _ = ENNReal.ofReal ε + ∫⁻ x, g r x ∂ν := by
        rw [hν, lintegral_map (hgm r) measurable_fst]
    _ = ENNReal.ofReal ε + (ν.prod β) (NE r) := by
        rw [Measure.prod_apply (hNEm r)]

/-- **`prop:nonneg` from steps 1–2** (Fatou, L903–905): given early private visits for tuples
(`EarlyPrivateHolds`), freeness, and `lem:contractnet`, no stationary lift has negative
vector rates with positive probability. -/
theorem noNegative_of_earlyPrivate (B : ℝ) (J K : ℕ) (hearly : F.EarlyPrivateHolds B J K)
    (hfree : ∀ ν : Measure Torus, IsProbabilityMeasure ν →
      IsStationary F.1.torusMap F.2.torusMap ν → ∀ᵐ x ∂ν, F.IsFree x)
    (hcn : ∀ a : ℚ, 0 < a → ∃ η : ℝ, ∃ q : ℕ, 0 < η ∧ F.ContractNetHolds B J K a η q) :
    ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      (ρ.prod bernoulli) {p | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} = 0 := by
  intro ρ hρ
  have := hρ.1
  have hν : IsProbabilityMeasure (ρ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 ‹_›
  have hfreeν := hfree _ hν (F.isStationary_map_fst ρ hρ)
  set A : ℚ → ℕ → Set (Bundle × (ℕ → Bool)) :=
    fun a r => {p | F.S (3 ^ r) p.1 p.2 ≤ -(a : ℝ) * (3 : ℝ) ^ r} with hAdef
  have hA0 : ∀ a : ℚ, 0 < a → Tendsto (fun r => (ρ.prod bernoulli) (A a r)) atTop (𝓝 0) := by
    intro a ha
    obtain ⟨η, q, hη, hc⟩ := hcn a ha
    exact F.tendsto_measure_contract B J K hearly ρ hρ hfreeν a η q hη hc
  have hsub : {p : Bundle × (ℕ → Bool) | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} ⊆
      ⋃ a : {a : ℚ // 0 < a}, ⋃ N : ℕ, ⋂ r ∈ Set.Ici N, A a r := by
    intro p hp
    obtain ⟨a, ha, hev⟩ := exists_rat_of_limsup_lt_zero (fun l => F.S l p.1 p.2) hp
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    simp only [Set.mem_iUnion, Set.mem_iInter]
    exact ⟨⟨a, ha⟩, N, fun r hr => hN r hr⟩
  refine measure_mono_null hsub (measure_iUnion_null fun a => measure_iUnion_null fun N => ?_)
  refine nonpos_iff_eq_zero.1 ?_
  exact ge_of_tendsto (hA0 a.1 a.2) ((eventually_ge_atTop N).mono fun m hm =>
    measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.2 hm)))

/-! ### Step 2: early private visits from `lem:marks` and `lem:rivals` -/

open Classical in
/-- **Statement of `lem:rivals` for tuples** (L787–806), uniformly in the root: for each
`b > 0`, `q` and path `p`, the probability that path `p` has at least `b n` marks that are not
private for the tuple tends to zero. -/
def TupleRivalsHolds (B : ℝ) (J K : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ q : ℕ, ∀ p : Fin q, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ x : Torus,
    (Measure.pi fun _ : Fin q => bernoulli) {ωs | b * (3 : ℝ) ^ r ≤
      (((Finset.range (3 ^ r)).filter fun t =>
        F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t ∧
        ¬ F.TuplePrivate x ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t).card : ℝ)} ≤
      ENNReal.ofReal ε

lemma measurableSet_isMark (B : ℝ) (J r n k : ℕ) (τ : ℝ) (t : ℕ) :
    MeasurableSet {p : Torus × (ℕ → Bool) | F.IsMark B J r p.1 p.2 n k τ t} := by
  by_cases hkt : k ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + k := ⟨t - k, by omega⟩
    have h1 : MeasurableSet {p : Torus × (ℕ → Bool) | F.BlockRetained B J r p.1 p.2 (s + k) k} := by
      have := (F.measurableSet_not_blockRetained B J r s k).compl
      convert this using 1
      ext p
      simp
    refine measurableSet_setOfPred.2 ?_
    unfold IsMark
    refine measurable_const.and ((measurableSet_setOfPred.1 h1).and ?_)
    refine Measurable.forall fun i => measurable_const.imp (measurable_const.imp ?_)
    exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      ((F.measurable_fwdPos _).dist (F.measurable_fwdPos _)))
  · have : {p : Torus × (ℕ → Bool) | F.IsMark B J r p.1 p.2 n k τ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hkt hp.1
    rw [this]
    exact MeasurableSet.empty

open Classical in
lemma measurable_card_nonmarks (B : ℝ) (J r n k : ℕ) (τ : ℝ) :
    Measurable fun p : Torus × (ℕ → Bool) =>
      (((Finset.range n).filter fun t => ¬ F.IsMark B J r p.1 p.2 n k τ t).card : ℝ) := by
  have : (fun p : Torus × (ℕ → Bool) =>
      (((Finset.range n).filter fun t => ¬ F.IsMark B J r p.1 p.2 n k τ t).card : ℝ)) =
      fun p => ∑ t ∈ Finset.range n, if ¬ F.IsMark B J r p.1 p.2 n k τ t then (1 : ℝ) else 0 := by
    funext p
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [this]
  refine Finset.measurable_sum _ fun t _ => Measurable.ite ?_ measurable_const measurable_const
  exact (F.measurableSet_isMark B J r n k τ t).compl

open Classical in
/-- **Counting** (L889–895): if some path has no early private visit, then that path has many
non-marks or many non-private marks. -/
lemma exists_many_of_noEarlyPrivate (B : ℝ) (J K : ℕ) (η b : ℝ) (q r : ℕ)
    (hN : ⌊η * (3 : ℝ) ^ r⌋₊ < 3 ^ r) (hb : 2 * b * (3 : ℝ) ^ r ≤ ⌊η * (3 : ℝ) ^ r⌋₊)
    (x : Torus) (ωs : Fin q → ℕ → Bool) (h : F.NoEarlyPrivate B J K η q r x ωs) :
    ∃ p : Fin q, b * (3 : ℝ) ^ r ≤ (((Finset.range (3 ^ r)).filter fun t =>
        ¬ F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ) ∨
      b * (3 : ℝ) ^ r ≤ (((Finset.range (3 ^ r)).filter fun t =>
        F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t ∧
        ¬ F.TuplePrivate x ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t).card : ℝ) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  set N := ⌊η * (3 : ℝ) ^ r⌋₊
  have hsub : Finset.Icc 1 N ⊆ ((Finset.range (3 ^ r)).filter fun t =>
        ¬ F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t) ∪
      ((Finset.range (3 ^ r)).filter fun t =>
        F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t ∧
        ¬ F.TuplePrivate x ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have htn : t < 3 ^ r := lt_of_le_of_lt ht.2 hN
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    by_cases hm : F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t
    · exact Or.inr ⟨htn, hm, hp t ht.1 ht.2⟩
    · exact Or.inl ⟨htn, hm⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  by_contra hne
  push Not at hne
  linarith [hne.1, hne.2]

lemma noEarlyPrivate_mono (B : ℝ) (J K : ℕ) {η η' : ℝ} (hη : η' ≤ η) (q r : ℕ) (x : Torus)
    (ωs : Fin q → ℕ → Bool) (h : F.NoEarlyPrivate B J K η q r x ωs) :
    F.NoEarlyPrivate B J K η' q r x ωs := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun t h1 h2 => hp t h1 (h2.trans (Nat.floor_le_floor ?_))⟩
  exact mul_le_mul_of_nonneg_right hη (by positivity)

open Classical in
/-- **Step 2 of `prop:nonneg`** (L889–895): `lem:marks` (`tendsto_nonmarks`) with Markov's
inequality, and `lem:rivals` for tuples, give early private visits on every path. -/
theorem earlyPrivateHolds_of_rivals (B : ℝ) (hB : 1 < B) (J K : ℕ) (hJ : 1 ≤ J) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J) (hriv : F.TupleRivalsHolds B J K) :
    F.EarlyPrivateHolds B J K := by
  intro η hη q ν hνP hν hfreeν
  set η' : ℝ := min η (1 / 2) with hη'def
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'le : η' ≤ η := min_le_left _ _
  have hη'2 : η' ≤ 1 / 2 := min_le_right _ _
  set b : ℝ := η' / 4 with hbdef
  have hb : 0 < b := by positivity
  set Nm : ℕ → Torus × (ℕ → Bool) → ℝ := fun r p =>
    (((Finset.range (3 ^ r)).filter fun t =>
      ¬ F.IsMark B J r p.1 p.2 (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ)
    with hNm
  set A : ℕ → Set (Torus × (ℕ → Bool)) := fun r => {p | b * (3 : ℝ) ^ r ≤ Nm r p} with hA
  have hNmm : ∀ r, Measurable (Nm r) := fun r => F.measurable_card_nonmarks B J r _ _ _
  have hAm : ∀ r, MeasurableSet (A r) := fun r => measurableSet_le measurable_const (hNmm r)
  -- Markov's inequality and `lem:marks`
  have hA0 : Tendsto (fun r => (ν.prod bernoulli) (A r)) atTop (𝓝 0) := by
    have hlim := (F.tendsto_nonmarks B hB J K hJ hK htree ν hν hfreeν).const_mul (1 / b)
    rw [mul_zero] at hlim
    have hreal : Tendsto (fun r => (ν.prod bernoulli).real (A r)) atTop (𝓝 0) := by
      refine squeeze_zero (fun r => measureReal_nonneg) (fun r => ?_) hlim
      have hint : Integrable (Nm r) (ν.prod bernoulli) := by
        refine Integrable.of_bound (hNmm r).aestronglyMeasurable ((3 : ℝ) ^ r)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have := (Finset.card_filter_le (Finset.range (3 ^ r)) fun t =>
          ¬ F.IsMark B J r p.1 p.2 (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).trans
          (Finset.card_range (3 ^ r)).le
        simp only [hNm]
        exact_mod_cast this
      have hM := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun p => (Nat.cast_nonneg _ : (0 : ℝ) ≤ Nm r p)) hint
        (b * (3 : ℝ) ^ r)
      have h3 : (0 : ℝ) < 3 ^ r := by positivity
      have hb3 : 0 < b * (3 : ℝ) ^ r := by positivity
      calc (ν.prod bernoulli).real (A r)
          = (b * 3 ^ r * (ν.prod bernoulli).real (A r)) / (b * 3 ^ r) := by field_simp
        _ ≤ (∫ p, Nm r p ∂(ν.prod bernoulli)) / (b * 3 ^ r) :=
            div_le_div_of_nonneg_right hM hb3.le
        _ = 1 / b * (1 / 3 ^ r * ∫ p, Nm r p ∂(ν.prod bernoulli)) := by field_simp
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hqA : Tendsto (fun r => (q : ENNReal) * (ν.prod bernoulli) (A r)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hA0 (Or.inr (ENNReal.natCast_ne_top q))
  refine tendsto_zero_of_pow_le_add (q := 1) hqA fun ε hε => ?_
  have hε' : 0 < ε / (q + 1) := by positivity
  have hq1 : (q : ENNReal) * ENNReal.ofReal (ε / (q + 1)) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
    apply ENNReal.ofReal_le_ofReal
    have hq0 : (0 : ℝ) < q + 1 := by positivity
    calc (q : ℝ) * (ε / (q + 1)) = ε * (q / (q + 1)) := by ring
      _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one hq0]
          linarith
      _ = ε := mul_one ε
  have hriv' := eventually_all.2 fun p : Fin q => hriv b hb q p _ hε'
  have hbig : ∀ᶠ r : ℕ in atTop, 2 / η' ≤ (3 : ℝ) ^ r :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop _
  filter_upwards [hriv', hbig] with r hr hr3
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  have hX : 2 ≤ η' * (3 : ℝ) ^ r := by
    rw [div_le_iff₀ hη'] at hr3
    linarith
  have hN : ⌊η' * (3 : ℝ) ^ r⌋₊ < 3 ^ r := by
    have := Nat.floor_le (by positivity : 0 ≤ η' * (3 : ℝ) ^ r)
    have h' : (⌊η' * (3 : ℝ) ^ r⌋₊ : ℝ) < ((3 ^ r : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h'
  have hb2 : 2 * b * (3 : ℝ) ^ r ≤ ⌊η' * (3 : ℝ) ^ r⌋₊ := by
    have := Nat.lt_floor_add_one (η' * (3 : ℝ) ^ r)
    have hbe : 2 * b * (3 : ℝ) ^ r = η' * 3 ^ r / 2 := by rw [hbdef]; ring
    linarith
  set NE := {p : Torus × (Fin q → ℕ → Bool) | F.NoEarlyPrivate B J K η q r p.1 p.2} with hNE
  have hsub : ∀ x : Torus, Prod.mk x ⁻¹' NE ⊆ ⋃ p : Fin q,
      (Function.eval p ⁻¹' (Prod.mk x ⁻¹' A r) ∪ {ωs | b * (3 : ℝ) ^ r ≤
        (((Finset.range (3 ^ r)).filter fun t =>
          F.IsMark B J r x (ωs p) (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t ∧
          ¬ F.TuplePrivate x ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t).card : ℝ)}) := by
    intro x ωs hωs
    obtain ⟨p, hp⟩ := F.exists_many_of_noEarlyPrivate B J K η' b q r hN hb2 x ωs
      (F.noEarlyPrivate_mono B J K hη'le q r x ωs hωs)
    exact Set.mem_iUnion.2 ⟨p, hp⟩
  have hpt : ∀ x : Torus, (Measure.pi fun _ : Fin q => bernoulli) (Prod.mk x ⁻¹' NE) ≤
      q * (bernoulli (Prod.mk x ⁻¹' A r) + ENNReal.ofReal (ε / (q + 1))) := by
    intro x
    refine (measure_mono (hsub x)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    calc _ ≤ ∑ _p : Fin q, (bernoulli (Prod.mk x ⁻¹' A r) + ENNReal.ofReal (ε / (q + 1))) := by
          refine Finset.sum_le_sum fun p _ => (measure_union_le _ _).trans (add_le_add ?_ (hr p x))
          rw [(measurePreserving_eval (fun _ : Fin q => bernoulli) p).measure_preimage
            (measurable_prodMk_left (hAm r)).nullMeasurableSet]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [pow_one, Measure.prod_apply (F.measurableSet_noEarlyPrivate B J K η q r)]
  calc ∫⁻ x, (Measure.pi fun _ : Fin q => bernoulli) (Prod.mk x ⁻¹' NE) ∂ν
      ≤ ∫⁻ x, q * (bernoulli (Prod.mk x ⁻¹' A r) + ENNReal.ofReal (ε / (q + 1))) ∂ν :=
        lintegral_mono hpt
    _ = q * ((ν.prod bernoulli) (A r) + ENNReal.ofReal (ε / (q + 1))) := by
        have hmeas : Measurable fun x : Torus =>
            bernoulli (Prod.mk x ⁻¹' A r) + ENNReal.ofReal (ε / (q + 1)) :=
          (measurable_measure_prodMk_left (hAm r)).add measurable_const
        rw [lintegral_const_mul _ hmeas,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          Measure.prod_apply (hAm r)]
    _ = q * (ν.prod bernoulli) (A r) + q * ENNReal.ofReal (ε / (q + 1)) := mul_add _ _ _
    _ ≤ ENNReal.ofReal ε + q * (ν.prod bernoulli) (A r) := by
        rw [add_comm]
        exact add_le_add hq1 le_rfl

/-- **`prop:nonneg` at `p = 1/2`** (L827–830, L889–905), assuming `lem:rivals` for tuples
(`TupleRivalsHolds`): the hypothesis `hneg` of `expandingOnAverage_of_twoCriteria`. -/
theorem noNegative_of_rivals (B : ℝ) (hB : 1 < B) (J K : ℕ) (hJ : 1 ≤ J) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J) (hriv : F.TupleRivalsHolds B J K)
    (hfree : ∀ ν : Measure Torus, IsProbabilityMeasure ν →
      IsStationary F.1.torusMap F.2.torusMap ν → ∀ᵐ x ∂ν, F.IsFree x)
    (hcn : ∀ a : ℚ, 0 < a → ∃ η : ℝ, ∃ q : ℕ, 0 < η ∧ F.ContractNetHolds B J K a η q) :
    ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      (ρ.prod bernoulli) {p | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} = 0 :=
  F.noNegative_of_earlyPrivate B J K (F.earlyPrivateHolds_of_rivals B hB J K hJ hK htree hriv)
    hfree hcn

/-! ### Step 1, single hits: a retained block lands near a fixed point with probability `≤ 2^{-k}`

The single-hit estimate of `lem:rivals` (L795–800) against an arbitrary fixed target point `y`
(when conditioning on the other paths, the targets are their fixed vertices). -/

/-- The incoming block at time `s + k` is retained and lands within `ρ` of the point `y`. -/
def HitAt (B : ℝ) (J r : ℕ) (s k : ℕ) (ρ : ℝ) (y x : Torus) (ω : ℕ → Bool) : Prop :=
  F.BlockRetained B J r x ω (s + k) k ∧ dist (F.fwdPos x ω (s + k)) y ≤ ρ

lemma hitAt_congr (B : ℝ) (J r : ℕ) (s k : ℕ) (ρ : ℝ) (y x : Torus)
    {ω ω' : ℕ → Bool} (h : ∀ n < s + k, ω n = ω' n) :
    F.HitAt B J r s k ρ y x ω ↔ F.HitAt B J r s k ρ y x ω' := by
  have hb : blockWord ω (s + k) k = blockWord ω' (s + k) k := by
    rw [blockWord_eq_seg, blockWord_eq_seg]
    exact seg_congr fun n _ hn => h n (by omega)
  have hs : F.fwdPos x ω (s + k - k) = F.fwdPos x ω' (s + k - k) :=
    F.fwdPos_congr x fun n hn => h n (by omega)
  have ht : F.fwdPos x ω (s + k) = F.fwdPos x ω' (s + k) := F.fwdPos_congr x h
  simp only [HitAt, BlockRetained, hb, hs, ht]

/-- Two futures with the same first `s` letters that both hit `y` coincide through `s + k`. -/
lemma hitAt_unique (B : ℝ) (J r : ℕ) (s k : ℕ) (hk : 1 ≤ k) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (y x : Torus) {ω ω' : ℕ → Bool}
    (h : F.HitAt B J r s k ρ y x ω) (h' : F.HitAt B J r s k ρ y x ω')
    (hpre : ∀ n < s, ω n = ω' n) : ∀ n < s + k, ω n = ω' n := by
  have hXs : F.fwdPos x ω s = F.fwdPos x ω' s := F.fwdPos_congr x hpre
  have hret : ∀ {η : ℕ → Bool}, F.HitAt B J r s k ρ y x η →
      seg η s k ∈ F.retained B J r (F.fwdPos x η s) k := by
    intro η hη
    have := hη.1 k le_rfl
    rwa [Nat.sub_self, List.drop_zero, blockWord_eq_seg, Nat.add_sub_cancel] at this
  have hc := hret h
  have hc' := hret h'
  rw [← hXs] at hc'
  have hseg : seg ω s k = seg ω' s k := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hsep := F.dist_retained_sibling B J r (F.fwdPos x ω s) j hc hc' hne
    rw [F.wordLoc_seg x ω s, hXs, F.wordLoc_seg x ω' s] at hsep
    have h1 := h.2
    have h2 := h'.2
    have := dist_triangle_right (F.fwdPos x ω (s + (j + 1))) (F.fwdPos x ω' (s + (j + 1))) y
    linarith
  intro n hn
  rcases Nat.lt_or_ge n s with h1 | h1
  · exact hpre n h1
  · exact seg_inj hseg n h1 hn

open Classical in
/-- **Conditional single hit** (L795–800): given any event `A'` of the first `s` letters, the
incoming block at time `s + k` is retained and lands within `ρ` of `y` with conditional
probability at most `2^{-k}`. -/
lemma bernoulli_hitAt_inter_le (B : ℝ) (J r : ℕ) (s k : ℕ) (hk : 1 ≤ k) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (y x : Torus) (A' : Set (Fin s → Bool)) :
    bernoulli ({ω | F.HitAt B J r s k ρ y x ω} ∩ prefixMap s ⁻¹' A') ≤
      (2⁻¹ : ENNReal) ^ k * bernoulli (prefixMap s ⁻¹' A') := by
  let res : (Fin (s + k) → Bool) → (Fin s → Bool) := fun a j => a (Fin.castLE (by omega) j)
  let Aset : Finset (Fin (s + k) → Bool) :=
    Finset.univ.filter fun a => F.HitAt B J r s k ρ y x (extWord a) ∧ res a ∈ A'
  have hsub : {ω | F.HitAt B J r s k ρ y x ω} ∩ prefixMap s ⁻¹' A' ⊆
      ⋃ a ∈ Aset, prefixMap (s + k) ⁻¹' {a} := by
    rintro ω ⟨hω, hA⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨prefixMap (s + k) ω, ?_, rfl⟩
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(F.hitAt_congr B J r s k ρ y x (extWord_prefix ω)).mpr hω, hA⟩
  have hcard : Aset.card ≤ A'.toFinset.card := by
    refine Finset.card_le_card_of_injOn res (fun a ha => ?_) ?_
    · simp only [Aset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simpa using ha.2
    intro a ha a' ha' heq
    simp only [Aset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
    have hpre : ∀ n < s, extWord a n = extWord a' n := by
      intro n hn
      have := congrFun heq ⟨n, hn⟩
      simpa [res, extWord, show n < s + k by omega] using this
    have hall := F.hitAt_unique B J r s k hk ρ hρ y x ha.1 ha'.1 hpre
    funext j
    have := hall j j.2
    simpa [extWord, j.2] using this
  have hA : bernoulli (prefixMap s ⁻¹' A') = A'.toFinset.card * (2⁻¹ : ENNReal) ^ s := by
    rw [← Set.coe_toFinset A', ← sum_measure_preimage_singleton _
      (fun _ _ => measurable_prefixMap s (MeasurableSet.singleton _))]
    simp [bernoulli_prefix_preimage]
  calc bernoulli ({ω | F.HitAt B J r s k ρ y x ω} ∩ prefixMap s ⁻¹' A')
      ≤ bernoulli (⋃ a ∈ Aset, prefixMap (s + k) ⁻¹' {a}) := measure_mono hsub
    _ ≤ ∑ a ∈ Aset, bernoulli (prefixMap (s + k) ⁻¹' {a}) := measure_biUnion_finset_le _ _
    _ = Aset.card * (2⁻¹ : ENNReal) ^ (s + k) := by
        simp [bernoulli_prefix_preimage]
    _ ≤ A'.toFinset.card * (2⁻¹ : ENNReal) ^ (s + k) := by
        gcongr
    _ = (2⁻¹ : ENNReal) ^ k * bernoulli (prefixMap s ⁻¹' A') := by
        rw [hA, pow_add]
        ring

/-- Hits of a single path against a finite set `Y` of targets: at time `t ≥ k`, the incoming
block is retained and lands within `ρ` of some target. -/
def HitsAt (B : ℝ) (J r k : ℕ) (ρ : ℝ) (Y : Finset Torus) (x : Torus) (t : ℕ) :
    Set (ℕ → Bool) :=
  {ω | k ≤ t ∧ ∃ y ∈ Y, F.HitAt B J r (t - k) k ρ y x ω}

lemma hitsAt_eq_preimage (B : ℝ) (J r k : ℕ) (ρ : ℝ) (Y : Finset Torus) (x : Torus) (t : ℕ) :
    F.HitsAt B J r k ρ Y x t = prefixMap t ⁻¹' {a | extWord a ∈ F.HitsAt B J r k ρ Y x t} := by
  ext ω
  simp only [HitsAt, Set.mem_ofPred_eq, Set.mem_preimage]
  refine and_congr_right fun hkt => exists_congr fun y => and_congr_right fun _ => ?_
  refine (F.hitAt_congr B J r (t - k) k ρ y x fun n hn => ?_)
  rw [Nat.sub_add_cancel hkt] at hn
  exact (extWord_prefix ω n hn).symm

end ConservativePair

/-- The filtration of the first `s` letters of a future. -/
@[instance_reducible] def prefixFiltration (s : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (prefixMap s) inferInstance

lemma monotone_prefixFiltration : Monotone prefixFiltration := by
  intro s s' hss'
  have : prefixMap s =
      (fun a : Fin s' → Bool => fun j : Fin s => a (Fin.castLE hss' j)) ∘ prefixMap s' := rfl
  unfold prefixFiltration
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_discrete).comap_le

lemma measurableSet_prefixFiltration (s : ℕ) (S : Set (Fin s → Bool)) :
    MeasurableSet[prefixFiltration s] (prefixMap s ⁻¹' S) :=
  MeasurableSpace.measurableSet_comap.2 ⟨S, MeasurableSet.of_discrete, rfl⟩

namespace ConservativePair

variable (F : ConservativePair)

open Classical in
/-- **`lem:rivals` against fixed targets** (L787–806): a single path hits a finite target set
`Y` at least `m` times among `k ≤ t < n` with probability at most
`k 2^{n/k+1} (#Y 2^{-k})^{m/k}`. -/
theorem bernoulli_many_hitsAt_le (B : ℝ) (J r k : ℕ) (hk : 1 ≤ k) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (Y : Finset Torus) (x : Torus) (n m : ℕ) :
    bernoulli {ω | m ≤ ((Finset.range n).filter
        (fun t => k ≤ t ∧ ω ∈ F.HitsAt B J r k ρ Y x t)).card} ≤
      k * 2 ^ (n / k + 1) * (Y.card * (2⁻¹ : ENNReal) ^ k) ^ (m / k) := by
  refine measure_many_hits_le bernoulli prefixFiltration monotone_prefixFiltration n k hk
    (F.HitsAt B J r k ρ Y x) (fun t => ?_) _ (fun t hkt A hA => ?_) m
  · rw [F.hitsAt_eq_preimage]
    exact measurableSet_prefixFiltration t _
  · obtain ⟨A', -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    have hsub : F.HitsAt B J r k ρ Y x t ∩ prefixMap (t - k) ⁻¹' A' ⊆
        ⋃ y ∈ Y, {ω | F.HitAt B J r (t - k) k ρ y x ω} ∩ prefixMap (t - k) ⁻¹' A' := by
      rintro ω ⟨⟨-, y, hy, hω⟩, hA⟩
      exact Set.mem_biUnion hy ⟨hω, hA⟩
    calc bernoulli (F.HitsAt B J r k ρ Y x t ∩ prefixMap (t - k) ⁻¹' A')
        ≤ ∑ y ∈ Y, bernoulli ({ω | F.HitAt B J r (t - k) k ρ y x ω} ∩
            prefixMap (t - k) ⁻¹' A') :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _y ∈ Y, (2⁻¹ : ENNReal) ^ k * bernoulli (prefixMap (t - k) ⁻¹' A') :=
          Finset.sum_le_sum fun y _ => F.bernoulli_hitAt_inter_le B J r (t - k) k hk ρ hρ y x A'
      _ = Y.card * (2⁻¹ : ENNReal) ^ k * bernoulli (prefixMap (t - k) ⁻¹' A') := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

open Classical in
/-- The targets offered by the other paths: their vertices `X_{p'}(i)`, `0 ≤ i ≤ n`. -/
noncomputable def otherTargets {q' : ℕ} (x : Torus) (ωo : Fin q' → ℕ → Bool) (n : ℕ) :
    Finset Torus :=
  ((Finset.univ : Finset (Fin q')) ×ˢ Finset.range (n + 1)).image
    fun ji => F.fwdPos x (ωo ji.1) ji.2

open Classical in
lemma card_otherTargets_le {q' : ℕ} (x : Torus) (ωo : Fin q' → ℕ → Bool) (n : ℕ) :
    (F.otherTargets x ωo n).card ≤ q' * (n + 1) := by
  refine Finset.card_image_le.trans ?_
  simp

open Classical in
lemma measurableSet_many_hits_other {q' : ℕ} (B : ℝ) (J r k : ℕ) (ρ : ℝ) (x : Torus) (n m : ℕ) :
    MeasurableSet {z : (ℕ → Bool) × (Fin q' → ℕ → Bool) | m ≤ ((Finset.range n).filter
      (fun t => k ≤ t ∧ z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t)).card} := by
  have hP : ∀ t, Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) =>
      k ≤ t ∧ z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t := by
    intro t
    have hiff : ∀ z : (ℕ → Bool) × (Fin q' → ℕ → Bool),
        (k ≤ t ∧ z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t) ↔
        (k ≤ t ∧ ∃ j : Fin q', ∃ i : ℕ, i ≤ n ∧
          (F.BlockRetained B J r x z.1 (t - k + k) k ∧
            dist (F.fwdPos x z.1 (t - k + k)) (F.fwdPos x (z.2 j) i) ≤ ρ)) := by
      intro z
      simp only [HitsAt, otherTargets, HitAt, Set.mem_ofPred_eq, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨hkt, -, y, ⟨⟨j, i⟩, hi, rfl⟩, h⟩
        exact ⟨hkt, j, i, by omega, h⟩
      · rintro ⟨hkt, j, i, hi, h⟩
        exact ⟨hkt, hkt, _, ⟨⟨j, i⟩, by omega, rfl⟩, h⟩
    simp_rw [hiff]
    have hpos1 : ∀ s, Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) => F.fwdPos x z.1 s :=
      fun s => (F.measurable_fwdPos s).comp (measurable_const.prodMk measurable_fst)
    have hpos2 : ∀ (j : Fin q') (i : ℕ),
        Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) => F.fwdPos x (z.2 j) i :=
      fun j i => (F.measurable_fwdPos i).comp
        (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd))
    have hret : Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) =>
        F.BlockRetained B J r x z.1 (t - k + k) k := by
      have h1 := (F.measurableSet_not_blockRetained B J r (t - k) k).compl
      have h2 : Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) => (x, z.1) :=
        measurable_const.prodMk measurable_fst
      have h3 := h2 h1
      refine measurableSet_setOfPred.1 ?_
      convert h3 using 1
      ext z
      simp
    refine measurable_const.and (Measurable.exists fun j => Measurable.exists fun i =>
      measurable_const.and (hret.and ?_))
    exact measurableSet_setOfPred.1 (measurableSet_le ((hpos1 _).dist (hpos2 j i)) measurable_const)
  have hcard : Measurable fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) =>
      ((((Finset.range n).filter (fun t => k ≤ t ∧
        z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t)).card : ℕ) : ℝ) := by
    have : (fun z : (ℕ → Bool) × (Fin q' → ℕ → Bool) =>
        ((((Finset.range n).filter (fun t => k ≤ t ∧
          z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t)).card : ℕ) : ℝ)) =
        fun z => ∑ t ∈ Finset.range n,
          if (k ≤ t ∧ z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t) then (1 : ℝ)
          else 0 := by
      funext z
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [this]
    exact Finset.measurable_sum _ fun t _ =>
      Measurable.ite (measurableSet_setOfPred.2 (hP t)) measurable_const measurable_const
  have : {z : (ℕ → Bool) × (Fin q' → ℕ → Bool) | m ≤ ((Finset.range n).filter
      (fun t => k ≤ t ∧ z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t)).card} =
      {z | (m : ℝ) ≤ ((((Finset.range n).filter (fun t => k ≤ t ∧
        z.1 ∈ F.HitsAt B J r k ρ (F.otherTargets x z.2 n) x t)).card : ℕ) : ℝ)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Nat.cast_le]
  rw [this]
  exact measurableSet_le measurable_const hcard

open Classical in
/-- **`lem:rivals` for tuples at a fixed scale** (L787–806): conditioning on the other paths,
whose vertices are at most `q (n + 1)` fixed targets, a path has at least `m` marks that are not
private for the tuple with probability at most `k 2^{n/k+1} (q (n+1) 2^{-k})^{m/k}`. -/
theorem pi_many_nonprivate_le (B : ℝ) (J r k : ℕ) (hk : 1 ≤ k) (τ : ℝ)
    (hτ : 2 * τ < treeDelta B J r k) (q : ℕ) (p : Fin q) (x : Torus) (n m : ℕ) :
    (Measure.pi fun _ : Fin q => bernoulli) {ωs | m ≤ ((Finset.range n).filter fun t =>
        F.IsMark B J r x (ωs p) n k τ t ∧ ¬ F.TuplePrivate x ωs n τ p t).card} ≤
      k * 2 ^ (n / k + 1) * (((q * (n + 1) : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ k) ^ (m / k) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := p.pos; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q' + 1) => ℕ → Bool) p
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (q' + 1) => bernoulli) p
  have he_apply : ∀ ωs : Fin (q' + 1) → ℕ → Bool,
      e ωs = (ωs p, fun j => ωs (p.succAbove j)) := fun ωs => rfl
  let S' := {z : (ℕ → Bool) × (Fin q' → ℕ → Bool) | m ≤ ((Finset.range n).filter
      (fun t => k ≤ t ∧ z.1 ∈ F.HitsAt B J r k τ (F.otherTargets x z.2 n) x t)).card}
  have hS'm : MeasurableSet S' := F.measurableSet_many_hits_other B J r k τ x n m
  have hsub : {ωs : Fin (q' + 1) → ℕ → Bool | m ≤ ((Finset.range n).filter fun t =>
        F.IsMark B J r x (ωs p) n k τ t ∧ ¬ F.TuplePrivate x ωs n τ p t).card} ⊆ e ⁻¹' S' := by
    intro ωs hωs
    rw [Set.mem_preimage, he_apply]
    refine le_trans hωs (Finset.card_le_card fun t ht => ?_)
    rw [Finset.mem_filter] at ht ⊢
    obtain ⟨htn, hm, hnp⟩ := ht
    refine ⟨htn, hm.1, hm.1, ?_⟩
    unfold TuplePrivate at hnp
    push Not at hnp
    obtain ⟨p', i, hi, hne, hd⟩ := hnp
    by_cases hpp : p' = p
    · rw [hpp] at hd hne
      have hit : i ≠ t := fun h => hne (by rw [h])
      exact absurd hd (not_le.2 (hm.2.2 i hi hit))
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hpp
      refine ⟨F.fwdPos x (ωs (p.succAbove j)) i, ?_, ?_⟩
      · simp only [otherTargets, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨(j, i), by omega, rfl⟩
      · rw [HitAt, Nat.sub_add_cancel hm.1]
        exact ⟨hm.2.1, hd⟩
  have hbd : ∀ ωo : Fin q' → ℕ → Bool, bernoulli ((fun ω => (ω, ωo)) ⁻¹' S') ≤
      k * 2 ^ (n / k + 1) * ((((q' + 1) * (n + 1) : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ k) ^
        (m / k) := by
    intro ωo
    refine (F.bernoulli_many_hitsAt_le B J r k hk τ hτ (F.otherTargets x ωo n) x n m).trans ?_
    gcongr
    have := F.card_otherTargets_le x ωo n
    exact_mod_cast this.trans (Nat.mul_le_mul_right _ (Nat.le_succ q'))
  calc _ ≤ (Measure.pi fun _ : Fin (q' + 1) => bernoulli) (e ⁻¹' S') := measure_mono hsub
    _ = (bernoulli.prod (Measure.pi fun _ : Fin q' => bernoulli)) S' :=
        hmp.measure_preimage hS'm.nullMeasurableSet
    _ = ∫⁻ ωo, bernoulli ((fun ω => (ω, ωo)) ⁻¹' S') ∂(Measure.pi fun _ : Fin q' => bernoulli) :=
        Measure.prod_apply_symm hS'm
    _ ≤ ∫⁻ _ωo, (k * 2 ^ (n / k + 1) * ((((q' + 1) * (n + 1) : ℕ) : ENNReal) *
          (2⁻¹ : ENNReal) ^ k) ^ (m / k)) ∂(Measure.pi fun _ : Fin q' => bernoulli) :=
        lintegral_mono hbd
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **`lem:rivals` for tuples** (L787–806), uniformly in the root. -/
theorem tupleRivalsHolds (B : ℝ) (J K : ℕ) (hK : 4 ≤ K) : F.TupleRivalsHolds B J K := by
  intro b hb q p ε hε
  have hlim := tendsto_rivals_bound K hK q b hb
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with r hr hr1 x
  have hk : 1 ≤ K * r := by nlinarith
  have hτ : 2 * (treeDelta B J r (K * r) / 16) < treeDelta B J r (K * r) := by
    have : 0 < treeDelta B J r (K * r) := by unfold treeDelta; positivity
    linarith
  refine le_trans ?_ ((F.pi_many_nonprivate_le B J r (K * r) hk _ hτ q p x (3 ^ r)
    ⌈b * (3 : ℝ) ^ r⌉₊).trans ?_)
  · exact measure_mono fun ωs h => Nat.ceil_le.2 h
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hr.le)
  have hne : ((K * r : ℕ) : ENNReal) * 2 ^ (3 ^ r / (K * r) + 1) *
      (((q * (3 ^ r + 1) : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ (K * r)) ^
        (⌈b * (3 : ℝ) ^ r⌉₊ / (K * r)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)))
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [one_div]

/-- **`prop:nonneg` at `p = 1/2`** (L827–830, L889–905) for the pair `F`: the hypothesis `hneg`
of `expandingOnAverage_of_twoCriteria`. -/
theorem noNegative (B : ℝ) (hB : 1 < B) (J K : ℕ) (hJ : 1 ≤ J) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J)
    (hfree : ∀ ν : Measure Torus, IsProbabilityMeasure ν →
      IsStationary F.1.torusMap F.2.torusMap ν → ∀ᵐ x ∂ν, F.IsFree x)
    (hcn : ∀ a : ℚ, 0 < a → ∃ η : ℝ, ∃ q : ℕ, 0 < η ∧ F.ContractNetHolds B J K a η q) :
    ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      (ρ.prod bernoulli) {p | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} = 0 :=
  F.noNegative_of_rivals B hB J K hJ hK htree (F.tupleRivalsHolds B J K hK) hfree hcn

end ConservativePair

end TorusEoA

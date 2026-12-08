import TorusEoA.Rates
import TorusEoA.Restrict
import TorusEoA.Dichotomy
import TorusEoA.TwoCrit

/-!
# `prop:reduce` and `prop:twocrit`

* `EntropyUpperBound F`: the upper bound of `lem:entropy`, `𝓗(ρ) ≤ K ∫ λ₊ d(ν ⊗ β)` for every
  stationary lift with marginal `ν`, for some constant `K > 0` (the paper has `K = 4`; any
  constant suffices here). It is proved separately (see `T2_DESIGN.md`, Section 6) and is a
  hypothesis in this file.
* `ae_le_topRate` (`prop:reduce`, qualitative-uniform form): without a common lift, the top rate
  is at least a constant `c > 0` almost surely, for every stationary law.
* `expandingOnAverage_of_criteria` (`prop:twocrit`): no common lift and no negative vector
  rates give expansion on average, assuming Kingman's theorem (E2) and the entropy upper bound.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The upper bound of `lem:entropy` (L326), with an arbitrary constant `K`. -/
def EntropyUpperBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
    walkEntropy F.1.bundleMap F.2.bundleMap ρ ≤
      K * ∫ p, F.topRate p ∂((ρ.map Prod.fst).prod bernoulli)

/-- The marginal of a stationary lift is stationary. -/
lemma isStationary_map_fst (ρ : Measure Bundle) (hρ : F.IsStationaryLift ρ) :
    IsStationary F.1.torusMap F.2.torusMap (ρ.map Prod.fst) := by
  have h := map_markovDual (T₁ := F.1.bundleMap) (T₂ := F.2.bundleMap) (S₁ := F.1.torusMap)
    (S₂ := F.2.torusMap) (π := Prod.fst) F.1.continuous_bundleMap.measurable
    F.2.continuous_bundleMap.measurable F.1.continuous_torusMap.measurable
    F.2.continuous_torusMap.measurable measurable_fst (fun _ => rfl) (fun _ => rfl) ρ
  unfold IsStationary
  rw [← h, hρ.2]

lemma exists_abs_topRate_le : ∃ C : ℝ, ∀ p, |F.topRate p| ≤ C := by
  obtain ⟨C, hC⟩ := F.exists_abs_logNorm_le
  refine ⟨|C|, fun p => ?_⟩
  have hb : ∀ n : ℕ, |F.logNorm n p / n| ≤ |C| := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      exact (hC n p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hn'.le)
  have hlo : ∀ n : ℕ, -|C| ≤ F.logNorm n p / n := fun n => (abs_le.mp (hb n)).1
  have hhi : ∀ n : ℕ, F.logNorm n p / n ≤ |C| := fun n => (abs_le.mp (hb n)).2
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => F.logNorm n p / n) :=
    isBoundedUnder_of ⟨|C|, hhi⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => F.logNorm n p / n) :=
    isCoboundedUnder_le_of_le atTop hlo
  rw [abs_le]
  constructor
  · exact le_limsup_of_frequently_le (Frequently.of_forall hlo) hbdd
  · exact limsup_le_of_le hcobdd (Eventually.of_forall hhi)

/-- **`prop:reduce`** (L315, L401). Without a common lift, and given the entropy upper bound,
the top rate is almost surely at least a positive constant, for every stationary law. -/
theorem ae_le_topRate (hup : F.EntropyUpperBound) (hno : F.NoCommonLift) :
    ∃ c > 0, ∀ ν : Measure Torus, IsProbabilityMeasure ν →
      IsStationary F.1.torusMap F.2.torusMap ν → ∀ᵐ p ∂(ν.prod bernoulli), c ≤ F.topRate p := by
  obtain ⟨c₀, hc₀, hlow⟩ := F.exists_entropy_lower_bound hno
  obtain ⟨K, hK, hup⟩ := hup
  obtain ⟨C, hC⟩ := F.exists_abs_topRate_le
  refine ⟨c₀ / (2 * K), by positivity, fun ν hνp hν => ?_⟩
  set c := c₀ / (2 * K) with hcdef
  set E : Set (Torus × (ℕ → Bool)) := {p | F.topRate p < c} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt F.measurable_topRate measurable_const
  have hEinv : F.skew ⁻¹' E = E := by
    ext p; simp only [hEdef, Set.mem_preimage, Set.mem_ofPred_eq, F.topRate_skew]
  rw [ae_iff]
  by_contra hpos
  have hpos' : (ν.prod bernoulli) E ≠ 0 := by
    convert hpos using 2; ext p; simp [hEdef, not_le]
  obtain ⟨ν', hν'p, hν', -, hfull⟩ := F.exists_stationary_restrict ν hν E hEm hEinv hpos'
  obtain ⟨ρ', hρ', hmap⟩ := F.exists_stationaryLift ν' hν'
  have hH := hlow ρ' hρ'
  have hU := hup ρ' hρ'
  rw [hmap] at hU
  have hint : ∫ p, F.topRate p ∂(ν'.prod bernoulli) ≤ c := by
    have hae : ∀ᵐ p ∂(ν'.prod bernoulli), F.topRate p ≤ c := by
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) hfull
      simp only [Set.mem_ofPred_eq, not_le] at hp
      simp only [Set.mem_compl_iff, hEdef, Set.mem_ofPred_eq, not_lt]
      exact hp.le
    have hI : Integrable F.topRate (ν'.prod bernoulli) :=
      Integrable.of_bound F.measurable_topRate.aestronglyMeasurable C
        (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC p)
    calc ∫ p, F.topRate p ∂(ν'.prod bernoulli) ≤ ∫ _p, c ∂(ν'.prod bernoulli) :=
          integral_mono_ae hI (integrable_const c) hae
      _ = c := by simp
  have : K * c = c₀ / 2 := by rw [hcdef]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hint hK.le]


/-! ### `prop:twocrit` -/

/-- The derivative of the generator applied at step `n` along the path of `q` under `ω`. -/
noncomputable def stepDer (q : Torus) (ω : ℕ → Bool) (n : ℕ) : R2 →L[ℝ] R2 :=
  (F.sel (ω n)).derT (F.wordTorus (prefixWord n ω) q)

lemma prefixWord_succ_append (n : ℕ) (ω : ℕ → Bool) :
    prefixWord (n + 1) ω = prefixWord n ω ++ [ω n] := by
  unfold prefixWord
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma wordDer_singleton (b : Bool) (q : Torus) : F.wordDer [b] q = (F.sel b).derT q := by
  rw [wordDer_cons, wordDer_nil]
  rfl

lemma wordDer_prefixWord (q : Torus) (ω : ℕ → Bool) (n : ℕ) :
    F.wordDer (prefixWord n ω) q = prodMap (F.stepDer q ω) n := by
  induction n with
  | zero => simp only [prefixWord, List.ofFn_zero, prodMap]; exact F.wordDer_nil q
  | succ n ih =>
    rw [prefixWord_succ_append, wordDer_append, ih, wordDer_singleton]
    rfl


/-- **`prop:twocrit`** (L457–470), at `p = 1/2`. Assume Kingman's theorem (E2) and the upper
bound of `lem:entropy`. If no probability on the bundle is a common lift, and under every
stationary lift the event `limsup S_l/l < 0` is null, the pair is expanding on average. -/
theorem expandingOnAverage_of_criteria (hK : KingmanStatement) (hup : F.EntropyUpperBound)
    (hno : F.NoCommonLift)
    (hneg : ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      (ρ.prod bernoulli) {p | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} = 0) :
    ExpandingOnAverage F := by
  obtain ⟨c, hc, hrate⟩ := F.ae_le_topRate hup hno
  obtain ⟨L, -, hL⟩ := F.exists_norm_derT_le
  obtain ⟨LS, hLS0, hLS⟩ := F.exists_abs_S_le
  refine F.expandingOnAverage_of_ae_liminf_pos fun ρ hρ => ⟨c, hc, ?_⟩
  have : IsProbabilityMeasure ρ := hρ.1
  have hνs := F.isStationary_map_fst ρ hρ
  have : IsProbabilityMeasure (ρ.map Prod.fst) := inferInstance
  set π : Bundle × (ℕ → Bool) → Torus × (ℕ → Bool) := fun p => (p.1.1, p.2) with hπdef
  have hπ : Measurable π := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hmap : (ρ.prod bernoulli).map π = (ρ.map Prod.fst).prod bernoulli := by
    have h := Measure.map_prod_map ρ bernoulli measurable_fst measurable_id
    rw [Measure.map_id] at h
    rw [h]
    rfl
  have hbase : ∀ᵐ p ∂((ρ.map Prod.fst).prod bernoulli), c ≤ F.topRate p ∧
      Tendsto (fun n : ℕ => F.logNorm n p / n) atTop (𝓝 (F.topRate p)) :=
    (hrate _ inferInstance hνs).and (F.ae_tendsto_topRate hK _ hνs)
  rw [← hmap] at hbase
  have hbase' := ae_of_ae_map hπ.aemeasurable hbase
  have hnull : ∀ᵐ p ∂(ρ.prod bernoulli),
      ¬ limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0 := by
    rw [ae_iff]
    simpa using hneg ρ hρ
  filter_upwards [hbase', hnull] with p hp hnn
  obtain ⟨hcl, hlim⟩ := hp
  obtain ⟨⟨q, d⟩, ω⟩ := p
  simp only [hπdef] at hcl hlim hnn ⊢
  set lam := F.topRate (q, ω) with hlam
  have hlampos : 0 < lam := hc.trans_le hcl
  have hA : ∀ n, ‖F.stepDer q ω n‖ ≤ L := fun n => hL _ _
  have hdetA : ∀ n, |(F.stepDer q ω n).det| = 1 := fun n => (F.sel _).abs_det_derT _
  have hlim' : Tendsto (fun l : ℕ => Real.log ‖prodMap (F.stepDer q ω) l‖ / l) atTop
      (𝓝 lam) := by
    convert hlim using 2 with l
    simp only [logNorm, wordDer_prefixWord]
  have hd0 := Dir.ne_zero d
  have hed : 0 < euclNorm d := euclNorm_pos hd0
  have hS : ∀ l : ℕ, F.S l (q, d) ω / l =
      Real.log (euclNorm (prodMap (F.stepDer q ω) l d)) / l - Real.log (euclNorm d) / l := by
    intro l
    have hMd : prodMap (F.stepDer q ω) l d ≠ 0 :=
      apply_ne_zero_of_abs_det _ (abs_det_prodMap _ hdetA l) hd0
    rw [S_eq_stretch, wordDer_prefixWord, stretch,
      Real.log_div (euclNorm_pos hMd).ne' hed.ne', sub_div]
  have hzero : Tendsto (fun l : ℕ => Real.log (euclNorm d) / l) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hSb : ∀ l : ℕ, |F.S l (q, d) ω / l| ≤ LS := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hLS0
    · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      rw [abs_div, abs_of_pos hl', div_le_iff₀ hl']
      exact hLS l (q, d) ω
  rcases vector_dichotomy (F.stepDer q ω) L hA hdetA lam hlim' (d : R2) hd0 with h1 | h2
  · have hT : Tendsto (fun l : ℕ => F.S l (q, d) ω / l) atTop (𝓝 lam) := by
      simp_rw [hS]
      simpa using h1.sub hzero
    rw [hT.liminf_eq]
    exact hcl
  · exfalso
    apply hnn
    have hev1 := h2 (lam / 4) (by positivity)
    have hev2 : ∀ᶠ l : ℕ in atTop, |Real.log (euclNorm d) / l| ≤ lam / 4 := by
      have := (hzero.abs).eventually (ge_mem_nhds (show |(0:ℝ)| < lam / 4 by
        rw [abs_zero]; positivity))
      simpa using this
    have hev : ∀ᶠ l : ℕ in atTop, F.S l (q, d) ω / l ≤ -(lam / 2) := by
      filter_upwards [hev1, hev2] with l h1 h2
      rw [hS]
      have := (abs_le.mp h2).1
      linarith
    have hlow : ∀ l : ℕ, -LS ≤ F.S l (q, d) ω / l := fun l => (abs_le.mp (hSb l)).1
    calc limsup (fun l : ℕ => F.S l (q, d) ω / l) atTop ≤ -(lam / 2) :=
          limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlow) hev
      _ < 0 := by linarith

end ConservativePair

end TorusEoA

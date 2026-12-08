import TorusEoA.Criterion
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The random walk on words and the last step of `prop:twocrit`

* `coin` is the fair coin on `Bool`, and `bernoulli` is the Bernoulli measure `β_{1/2}` on
  futures `ω : ℕ → Bool` (L292).
* `ConservativePair.S l z ω = log ‖D W_l|_d‖` is the stretch along the first `l` letters of
  `ω` (L294).
* `integral_prod_S`: for a stationary lift `ρ`, `∫ S_l d(ρ ⊗ β) = l ρ(Γ)` (L297).
* `le_drift_of_ae_le_liminf`: an almost sure lower bound for the lower rate of `S_l` bounds
  the drift `ρ(Γ)` from below (Fatou).
-/

open MeasureTheory Filter

namespace TorusEoA

/-- The fair coin. -/
noncomputable def coin : MeasureTheory.Measure Bool :=
  (2 : ENNReal)⁻¹ • (MeasureTheory.Measure.dirac true + MeasureTheory.Measure.dirac false)

instance : MeasureTheory.IsProbabilityMeasure coin := by
  constructor
  simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma coin_singleton (b : Bool) : coin {b} = (2 : ENNReal)⁻¹ := by
  cases b <;> simp [coin]

/-- The Bernoulli measure `β_{1/2}` on futures `ω : ℕ → Bool` (L292). -/
noncomputable def bernoulli : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ => coin)

instance : MeasureTheory.IsProbabilityMeasure bernoulli := by
  unfold bernoulli; infer_instance

/-- The prefix of length `l` of a future. -/
def prefixMap (l : ℕ) (ω : ℕ → Bool) : Fin l → Bool := fun i => ω i

lemma measurable_prefixMap (l : ℕ) : Measurable (prefixMap l) := by
  unfold prefixMap; fun_prop

lemma bernoulli_prefix_preimage (l : ℕ) (w : Fin l → Bool) :
    bernoulli (prefixMap l ⁻¹' {w}) = ((2 : ENNReal)⁻¹) ^ l := by
  have hset : prefixMap l ⁻¹' {w} = Set.pi (Finset.range l : Set ℕ)
      (fun n => {if h : n < l then w ⟨n, h⟩ else true}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · rintro rfl n hn
      simp [hn, prefixMap]
    · intro h
      funext i
      have := h i i.2
      simpa [i.2, prefixMap] using this
  rw [hset, bernoulli, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]
  simp [coin_singleton]

theorem integral_bernoulli_prefix (l : ℕ) (g : (Fin l → Bool) → ℝ) :
    ∫ ω, g (fun i => ω i) ∂bernoulli = (1 / 2 ^ l) * ∑ w, g w := by
  change ∫ ω, g (prefixMap l ω) ∂bernoulli = _
  rw [← integral_map (measurable_prefixMap l).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  rw [integral_fintype (Integrable.of_finite)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [measureReal_def, Measure.map_apply (measurable_prefixMap l) (MeasurableSet.singleton w),
    bernoulli_prefix_preimage, smul_eq_mul]
  congr 1
  simp [ENNReal.toReal_pow, ENNReal.toReal_inv]

namespace ConservativePair
variable (F : ConservativePair)

/-- `S_l (z, ω) = log ‖D W_l|_d‖` for the first `l` letters of `ω` (L294). -/
noncomputable def S (l : ℕ) (z : Bundle) (ω : ℕ → Bool) : ℝ :=
  F.wordStretch (List.ofFn fun i : Fin l => ω i) z

theorem integral_S (l : ℕ) (z : Bundle) :
    ∫ ω, F.S l z ω ∂bernoulli = ∑ j ∈ Finset.range l, (F.P)^[j] F.drift z := by
  unfold S
  rw [integral_bernoulli_prefix l (fun w => F.wordStretch (List.ofFn w) z), sum_wordStretch]
  field_simp

lemma continuous_wordStretch (w : List Bool) : Continuous (F.wordStretch w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    exact (F.sel b).continuous_gamma.add (ih.comp (F.sel b).continuous_bundleMap)

lemma continuous_iterate_drift (j : ℕ) : Continuous ((F.P)^[j] F.drift) :=
  continuous_markovOp_iterate F.1.continuous_bundleMap F.2.continuous_bundleMap j
    F.continuous_drift

theorem integral_iterate_drift (ρ : MeasureTheory.Measure Bundle) (hρ : F.IsStationaryLift ρ)
    (j : ℕ) : ∫ z, (F.P)^[j] F.drift z ∂ρ = ∫ z, F.drift z ∂ρ := by
  have := hρ.1
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih,
      ← integral_markovDual F.1.continuous_bundleMap F.2.continuous_bundleMap
        (F.continuous_iterate_drift j) ρ, hρ.2]

lemma measurable_S (l : ℕ) : Measurable fun p : Bundle × (ℕ → Bool) => F.S l p.1 p.2 := by
  have hG : Measurable fun q : Bundle × (Fin l → Bool) => F.wordStretch (List.ofFn q.2) q.1 :=
    measurable_from_prod_countable_left fun w => (F.continuous_wordStretch (List.ofFn w)).measurable
  exact hG.comp (measurable_fst.prodMk ((measurable_prefixMap l).comp measurable_snd))

lemma exists_abs_gamma_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ b z, |(F.sel b).gamma z| ≤ L := by
  let f1 := BoundedContinuousFunction.mkOfCompact ⟨F.1.gamma, F.1.continuous_gamma⟩
  let f2 := BoundedContinuousFunction.mkOfCompact ⟨F.2.gamma, F.2.continuous_gamma⟩
  refine ⟨max ‖f1‖ ‖f2‖, le_max_of_le_left (norm_nonneg _), fun b z => ?_⟩
  rw [← Real.norm_eq_abs]
  cases b
  · exact (f2.norm_coe_le_norm z).trans (le_max_right _ _)
  · exact (f1.norm_coe_le_norm z).trans (le_max_left _ _)

lemma abs_wordStretch_le {L : ℝ} (hL : ∀ b z, |(F.sel b).gamma z| ≤ L) (w : List Bool)
    (z : Bundle) : |F.wordStretch w z| ≤ L * w.length := by
  induction w generalizing z with
  | nil => simp [wordStretch]
  | cons b w ih =>
    simp only [wordStretch, List.length_cons, Nat.cast_succ]
    calc _ ≤ |(F.sel b).gamma z| + |F.wordStretch w ((F.sel b).bundleMap z)| := abs_add_le _ _
      _ ≤ L + L * w.length := add_le_add (hL b z) (ih _)
      _ = _ := by ring

theorem exists_abs_S_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ l z ω, |F.S l z ω| ≤ L * l := by
  obtain ⟨L, hL0, hL⟩ := F.exists_abs_gamma_le
  refine ⟨L, hL0, fun l z ω => ?_⟩
  have := F.abs_wordStretch_le hL (List.ofFn fun i : Fin l => ω i) z
  simpa [S] using this

/-- For a stationary lift, `∫ S_l d(ρ ⊗ β) = l ρ(Γ)` (L297). -/
theorem integral_prod_S (ρ : MeasureTheory.Measure Bundle) (hρ : F.IsStationaryLift ρ) (l : ℕ) :
    ∫ p, F.S l p.1 p.2 ∂(ρ.prod bernoulli) = l * ∫ z, F.drift z ∂ρ := by
  have := hρ.1
  obtain ⟨L, -, hL⟩ := F.exists_abs_S_le
  have hint : Integrable (fun p : Bundle × (ℕ → Bool) => F.S l p.1 p.2) (ρ.prod bernoulli) :=
    Integrable.of_bound (F.measurable_S l).aestronglyMeasurable (L * l)
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hL l p.1 p.2)
  rw [integral_prod _ hint]
  simp only [integral_S]
  rw [integral_finsetSum _ (f := fun j z => (F.P)^[j] F.drift z) (fun j _ =>
    (BoundedContinuousFunction.mkOfCompact ⟨_, F.continuous_iterate_drift j⟩).integrable ρ)]
  simp only [F.integral_iterate_drift ρ hρ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Last step of `prop:twocrit`.** An almost sure lower bound for the lower rate of
`S_l` bounds the drift from below. -/
theorem le_drift_of_ae_le_liminf (ρ : MeasureTheory.Measure Bundle) (hρ : F.IsStationaryLift ρ)
    (c : ℝ) (h : ∀ᵐ p ∂(ρ.prod bernoulli),
      c ≤ Filter.liminf (fun l : ℕ => F.S l p.1 p.2 / l) Filter.atTop) :
    c ≤ ∫ z, F.drift z ∂ρ := by
  have := hρ.1
  set μ := ρ.prod bernoulli with hμ
  set D := ∫ z, F.drift z ∂ρ with hD
  obtain ⟨L, hL0, hL⟩ := F.exists_abs_S_le
  -- the normalized sums are bounded by `L`
  have hbd : ∀ l p, |F.S l (p : Bundle × (ℕ → Bool)).1 p.2 / l| ≤ L := by
    intro l p
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hL0
    · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hl']
      exact hL l p.1 p.2
  have hmeas : ∀ l, Measurable fun p : Bundle × (ℕ → Bool) => F.S l p.1 p.2 / l :=
    fun l => (F.measurable_S l).div_const _
  have hint0 : ∀ l, Integrable (fun p : Bundle × (ℕ → Bool) => F.S l p.1 p.2 / l) μ :=
    fun l => Integrable.of_bound (hmeas l).aestronglyMeasurable L
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbd l p)
  have hint : ∀ l, Integrable (fun p : Bundle × (ℕ → Bool) => F.S l p.1 p.2 / l + L) μ :=
    fun l => (hint0 l).add (integrable_const L)
  have hnn : ∀ l p, 0 ≤ F.S l (p : Bundle × (ℕ → Bool)).1 p.2 / l + L := fun l p => by
    have := (abs_le.1 (hbd l p)).1; linarith
  -- the integrals of the shifted normalized sums
  have hintegral : ∀ l, 1 ≤ l → ∫ p, (F.S l p.1 p.2 / l + L) ∂μ = D + L := by
    intro l hl
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    rw [integral_add (hint0 l) (integrable_const L), integral_div, hμ,
      F.integral_prod_S ρ hρ l, integral_const]
    simp only [probReal_univ, one_smul]
    field_simp
    rfl
  -- Fatou
  have hfatou := lintegral_liminf_le (μ := μ) (u := atTop)
    (f := fun l p => ENNReal.ofReal (F.S l p.1 p.2 / l + L))
    (fun l => ENNReal.measurable_ofReal.comp ((hmeas l).add_const L))
  have hrhs : liminf (fun l => ∫⁻ p, ENNReal.ofReal (F.S l p.1 p.2 / l + L) ∂μ) atTop =
      ENNReal.ofReal (D + L) := by
    have : ∀ᶠ l in atTop,
        ∫⁻ p, ENNReal.ofReal (F.S l p.1 p.2 / l + L) ∂μ = ENNReal.ofReal (D + L) := by
      filter_upwards [eventually_ge_atTop 1] with l hl
      rw [← ofReal_integral_eq_lintegral_ofReal (hint l) (ae_of_all _ (hnn l)),
        hintegral l hl]
    rw [liminf_congr this, liminf_const]
  have hlhs : ENNReal.ofReal (c + L) ≤
      ∫⁻ p, liminf (fun l => ENNReal.ofReal (F.S l p.1 p.2 / l + L)) atTop ∂μ := by
    calc ENNReal.ofReal (c + L) = ∫⁻ _, ENNReal.ofReal (c + L) ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae ?_
    filter_upwards [h] with p hp
    refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    have hy_top : y ≠ ⊤ := ne_top_of_lt hy
    have hy' : y.toReal < c + L := (ENNReal.lt_ofReal_iff_toReal_lt hy_top).1 hy
    have hev : ∀ᶠ l in atTop, y.toReal - L < F.S l p.1 p.2 / l :=
      eventually_lt_of_lt_liminf (by linarith)
        (isBoundedUnder_of ⟨-L, fun l => (abs_le.1 (hbd l p)).1⟩)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with l hl
    rw [ENNReal.le_ofReal_iff_toReal_le hy_top (hnn l p)]
    linarith
  have hDL : 0 ≤ D + L := by
    rw [← hintegral 1 le_rfl]
    exact integral_nonneg (hnn 1)
  have := hlhs.trans (hfatou.trans hrhs.le)
  rw [ENNReal.ofReal_le_ofReal_iff hDL] at this
  linarith

end ConservativePair

end TorusEoA

import TorusEoA.EntropyAdd
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Relative entropy as a limit of partition entropies

This file formalizes the partition step of the upper bound in `lem:entropy` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L355–363): for
`μ ≤ K ρ`, the relative entropy of `μ` with respect to `ρ` seen through a finite partition
converges to `∫ r log r dρ`, `r = dμ/dρ`, as the mesh of the partition goes to zero.

The proof follows the paper.
* Inside `tendsto_partitionKL` (step `hPK`): the partition sum equals `∫ r̄ log r̄ dρ`, with `r̄`
  the cell average of `r` (cells of `ρ`-measure zero contribute nothing, by `Real.log 0 = 0`).
* `integral_abs_cellMean_sub_le`: for a test function `g` whose oscillation on cells is at most
  `η`, `‖r̄ - r‖₁ ≤ 2 ‖r - g‖₁ + η`; cell averaging is an `L¹` contraction and averages of
  continuous functions converge uniformly. With density of bounded continuous functions in
  `L¹(ρ)` this gives `r̄ → r` in `L¹(ρ)` (`tendsto_integral_abs_cellMean_sub`).
* `abs_mul_log_sub_le`: `t ↦ t log t` is uniformly continuous on `[0, B]`, in the form
  `|φ s - φ t| ≤ η + L |s - t|`, which turns `L¹` convergence into convergence of the integrals.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TorusEoA

/-- The relative entropy of `μ` with respect to `ρ` seen through a finite partition, given by
the cell map `c : X → ι`. -/
noncomputable def partitionKL {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ ρ : Measure X) (c : X → ι) : ℝ :=
  ∑ i, (μ (c ⁻¹' {i})).toReal * Real.log ((μ (c ⁻¹' {i})).toReal / (ρ (c ⁻¹' {i})).toReal)

section Cells

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- The mean of `f` over the cell `c ⁻¹' {i}` (zero on cells of measure zero). -/
noncomputable def cellMean (ρ : Measure X) (c : X → ι) (f : X → ℝ) (i : ι) : ℝ :=
  (∫ z in c ⁻¹' {i}, f z ∂ρ) / ρ.real (c ⁻¹' {i})

lemma measurable_comp_cell (c : X → ι) (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (a : ι → ℝ) :
    Measurable fun x => a (c x) := by
  let _ : MeasurableSpace ι := ⊤
  exact (measurable_from_top (f := a)).comp (measurable_to_countable' hc)

lemma integrable_comp_cell (ρ : Measure X) [IsFiniteMeasure ρ] (c : X → ι)
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (a : ι → ℝ) : Integrable (fun x => a (c x)) ρ :=
  (integrable_const (∑ i, |a i|)).mono' (measurable_comp_cell c hc a).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ (c x)))

/-- Integrals split over the cells. -/
lemma integral_eq_sum_cells (ρ : Measure X) (c : X → ι) (hc : ∀ i, MeasurableSet (c ⁻¹' {i}))
    (F : X → ℝ) (hF : Integrable F ρ) :
    ∫ x, F x ∂ρ = ∑ i, ∫ x in c ⁻¹' {i}, F x ∂ρ := by
  have hsum : (fun x => F x) = fun x => ∑ i, (c ⁻¹' {i}).indicator F x := by
    funext x
    rw [Finset.sum_eq_single (c x)]
    · simp
    · intro i _ hi
      refine Set.indicator_of_notMem ?_ _
      intro h
      exact hi (Set.mem_singleton_iff.1 (Set.mem_preimage.1 h)).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hsum]
  rw [integral_finsetSum _ (fun i _ => hF.indicator (hc i))]
  simp_rw [integral_indicator (hc _)]

omit [Fintype ι] in
lemma setIntegral_comp_cell (ρ : Measure X) (c : X → ι) (hc : ∀ i, MeasurableSet (c ⁻¹' {i}))
    (a : ι → ℝ) (i : ι) : ∫ x in c ⁻¹' {i}, a (c x) ∂ρ = ρ.real (c ⁻¹' {i}) * a i := by
  rw [setIntegral_congr_fun (hc i) (g := fun _ => a i) (fun x hx => by
    simp only
    rw [show c x = i from hx]), setIntegral_const, smul_eq_mul]

lemma sum_measureReal_cells (ρ : Measure X) [IsFiniteMeasure ρ] (c : X → ι)
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) :
    ∑ i, ρ.real (c ⁻¹' {i}) = ρ.real Set.univ := by
  have := integral_eq_sum_cells ρ c hc (fun _ => (1 : ℝ)) (integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
  exact this.symm

omit [Fintype ι] in
/-- **One cell.** If `g` oscillates by at most `η` on cells, then on each cell
`∫ |f̄ - f| ≤ 2 ∫ |f - g| + η ρ(Q)`. -/
lemma setIntegral_abs_cellMean_sub_le (ρ : Measure X) [IsFiniteMeasure ρ] (c : X → ι)
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (f g : X → ℝ) (hf : Integrable f ρ)
    (hg : Integrable g ρ) (η : ℝ) (hgη : ∀ x y, c x = c y → |g x - g y| ≤ η) (i : ι) :
    ∫ x in c ⁻¹' {i}, |cellMean ρ c f i - f x| ∂ρ ≤
      2 * ∫ x in c ⁻¹' {i}, |f x - g x| ∂ρ + η * ρ.real (c ⁻¹' {i}) := by
  set Q := c ⁻¹' {i} with hQ
  by_cases hp : ρ.real Q = 0
  · have hQ0 : ρ Q = 0 := (measureReal_eq_zero_iff (measure_ne_top ρ Q)).1 hp
    have hr : ρ.restrict Q = 0 := Measure.restrict_eq_zero.2 hQ0
    simp [hr, hp]
  have hppos : 0 < ρ.real Q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  have hfg : Integrable (fun x => |f x - g x|) ρ := (hf.sub hg).abs
  set mf := cellMean ρ c f i with hmf
  set mg := cellMean ρ c g i with hmg_def
  have hmg : ∀ x ∈ Q, |mg - g x| ≤ η := by
    intro x hx
    have hx' : c x = i := hx
    have h1 : mg - g x = (∫ z in Q, (g z - g x) ∂ρ) / ρ.real Q := by
      rw [integral_sub hg.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
        hmg_def, cellMean, ← hQ]
      field_simp
    rw [h1, abs_div, abs_of_pos hppos, div_le_iff₀ hppos]
    have := norm_setIntegral_le_of_norm_le_const (μ := ρ) (s := Q) (measure_lt_top ρ Q)
      (f := fun z => g z - g x) (C := η) (fun z hz => by
        rw [Real.norm_eq_abs]
        exact hgη z x (by rw [show c z = i from hz, hx']))
    simpa [Real.norm_eq_abs] using this
  have hmfg : ρ.real Q * |mf - mg| ≤ ∫ x in Q, |f x - g x| ∂ρ := by
    have h1 : ρ.real Q * (mf - mg) = ∫ x in Q, (f x - g x) ∂ρ := by
      rw [integral_sub hf.integrableOn hg.integrableOn, hmf, hmg_def, cellMean, cellMean, ← hQ]
      field_simp
    calc ρ.real Q * |mf - mg| = |ρ.real Q * (mf - mg)| := by
          rw [abs_mul, abs_of_pos hppos]
      _ = |∫ x in Q, (f x - g x) ∂ρ| := by rw [h1]
      _ ≤ ∫ x in Q, |f x - g x| ∂ρ := abs_integral_le_integral_abs
  calc ∫ x in Q, |mf - f x| ∂ρ ≤ ∫ x in Q, (|mf - mg| + η + |f x - g x|) ∂ρ := by
        refine setIntegral_mono_on ((integrable_const mf).sub hf).abs.integrableOn
          ((integrable_const (|mf - mg| + η)).add hfg).integrableOn (hc i)
          fun x hx => ?_
        have h2 := hmg x hx
        have h3 : |mf - f x| ≤ |mf - mg| + |mg - g x| + |g x - f x| := by
          have := abs_add_three (mf - mg) (mg - g x) (g x - f x)
          ring_nf at this ⊢
          linarith
        rw [abs_sub_comm (g x)] at h3
        linarith
    _ = ρ.real Q * (|mf - mg| + η) + ∫ x in Q, |f x - g x| ∂ρ := by
        rw [integral_add (integrable_const _).integrableOn hfg.integrableOn,
          setIntegral_const, smul_eq_mul]
    _ ≤ 2 * ∫ x in Q, |f x - g x| ∂ρ + η * ρ.real Q := by
        have h0 : 0 ≤ ∫ x in Q, |f x - g x| ∂ρ :=
          setIntegral_nonneg (hc i) fun _ _ => abs_nonneg _
        rw [mul_add]
        linarith

/-- **`L¹` estimate.** If `g` oscillates by at most `η` on cells, then
`‖f̄ - f‖₁ ≤ 2 ‖f - g‖₁ + η ρ(X)`. -/
lemma integral_abs_cellMean_sub_le (ρ : Measure X) [IsFiniteMeasure ρ] (c : X → ι)
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (f g : X → ℝ) (hf : Integrable f ρ)
    (hg : Integrable g ρ) (η : ℝ) (hgη : ∀ x y, c x = c y → |g x - g y| ≤ η) :
    ∫ x, |cellMean ρ c f (c x) - f x| ∂ρ ≤ 2 * ∫ x, |f x - g x| ∂ρ + η * ρ.real Set.univ := by
  have hint : Integrable (fun x => |cellMean ρ c f (c x) - f x|) ρ :=
    ((integrable_comp_cell ρ c hc (cellMean ρ c f)).sub hf).abs
  rw [integral_eq_sum_cells ρ c hc _ hint,
    integral_eq_sum_cells ρ c hc (fun x => |f x - g x|) (hf.sub hg).abs,
    ← sum_measureReal_cells ρ c hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [setIntegral_congr_fun (hc i) (g := fun x => |cellMean ρ c f i - f x|) (fun x hx => by
    simp only
    rw [show c x = i from hx])]
  exact setIntegral_abs_cellMean_sub_le ρ c hc f g hf hg η hgη i

end Cells

/-- **Cell averages converge in `L¹`** when the mesh goes to zero. -/
lemma tendsto_integral_abs_cellMean_sub {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, X → ι j)
    (hc : ∀ j i, MeasurableSet (c j ⁻¹' {i}))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdiam : ∀ j x y, c j x = c j y → dist x y ≤ δ j) (f : X → ℝ) (hf : Integrable f ρ) :
    Tendsto (fun j => ∫ x, |cellMean ρ (c j) f (c j x) - f x| ∂ρ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hgi⟩ :=
    hf.exists_boundedContinuous_integral_sub_le (μ := ρ) (ε := ε / 4) (by positivity)
  have hgu := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ', hδ', hgδ⟩ := Metric.uniformContinuous_iff.1 hgu (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hδ'))
  refine ⟨N, fun j hj => ?_⟩
  have hgη : ∀ x y, c j x = c j y → |g x - g y| ≤ ε / 4 := fun x y hxy => by
    have := hgδ (lt_of_le_of_lt (hdiam j x y hxy) (hN j hj))
    rw [Real.dist_eq] at this
    exact this.le
  have hb := integral_abs_cellMean_sub_le ρ (c j) (hc j) f g hf hgi (ε / 4) hgη
  have hnn : 0 ≤ ∫ x, |cellMean ρ (c j) f (c j x) - f x| ∂ρ :=
    integral_nonneg fun _ => abs_nonneg _
  simp only [Real.norm_eq_abs] at hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [probReal_univ] at hb
  linarith

/-- Uniform continuity of `t ↦ t log t` on `[0, B]`, in the form
`|φ s - φ t| ≤ η + L |s - t|`. -/
lemma abs_mul_log_sub_le (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ B → 0 ≤ t → t ≤ B →
      |s * Real.log s - t * Real.log t| ≤ η + L * |s - t| := by
  have hcont : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc 0 B) :=
    Real.continuous_mul_log.continuousOn
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨d, hd, hdη⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  refine ⟨2 * (1 + B ^ 2) / d, by positivity, fun s t hs0 hsB ht0 htB => ?_⟩
  have hL : 0 ≤ 2 * (1 + B ^ 2) / d * |s - t| := by positivity
  by_cases hst : |s - t| < d
  · have := hdη s ⟨hs0, hsB⟩ t ⟨ht0, htB⟩ (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    linarith
  · push Not at hst
    have h1 := abs_le.1 (SurfacePaper.abs_mul_log_le hs0 hsB)
    have h2 := abs_le.1 (SurfacePaper.abs_mul_log_le ht0 htB)
    have h3 : 2 * (1 + B ^ 2) ≤ 2 * (1 + B ^ 2) / d * |s - t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hst (by positivity)
    have h4 : |s * Real.log s - t * Real.log t| ≤ 2 * (1 + B ^ 2) :=
      abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    linarith

/-- **Partition step of `lem:entropy`** (L355–363): the partition relative entropies converge to
the relative entropy `∫ r log r dρ` as the mesh goes to zero. -/
theorem tendsto_partitionKL {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (hμρ : μ ≤ K • ρ)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, X → ι j)
    (hc : ∀ j i, MeasurableSet (c j ⁻¹' {i}))
    (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hdiam : ∀ j x y, c j x = c j y → dist x y ≤ δ j) :
    Filter.Tendsto (fun j => partitionKL μ ρ (c j)) Filter.atTop
      (nhds (∫ z, (μ.rnDeriv ρ z).toReal * Real.log (μ.rnDeriv ρ z).toReal ∂ρ)) := by
  set r : X → ℝ := fun z => (μ.rnDeriv ρ z).toReal with hr_def
  have hac : μ ≪ ρ := Measure.absolutelyContinuous_of_le_smul hμρ
  have hrm : Measurable r := (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
  set B := K.toReal with hB_def
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hrle : ∀ᵐ z ∂ρ, μ.rnDeriv ρ z ≤ K := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := ρ)
      (Measure.measurable_rnDeriv _ _) (g := fun _ => K) fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]
    calc μ s ≤ (K • ρ) s := hμρ s
      _ = K * ρ s := by simp
  have hrB : ∀ᵐ z ∂ρ, 0 ≤ r z ∧ r z ≤ B := by
    filter_upwards [hrle] with z hz
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hK hz⟩
  have hri : Integrable r ρ := (integrable_const B).mono' hrm.aestronglyMeasurable (by
    filter_upwards [hrB] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2)
  -- the cell averages of `r` are `μ(Q)/ρ(Q)`
  have hmean : ∀ j i, cellMean ρ (c j) r i = μ.real (c j ⁻¹' {i}) / ρ.real (c j ⁻¹' {i}) := by
    intro j i
    unfold cellMean
    rw [hr_def, Measure.setIntegral_toReal_rnDeriv_eq_withDensity' (hc j i),
      Measure.withDensity_rnDeriv_eq μ ρ hac]
  have hmB : ∀ j i, 0 ≤ cellMean ρ (c j) r i ∧ cellMean ρ (c j) r i ≤ B := by
    intro j i
    rw [hmean]
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    have h1 : μ.real (c j ⁻¹' {i}) ≤ B * ρ.real (c j ⁻¹' {i}) := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (measure_ne_top ρ _))
        (hμρ (c j ⁻¹' {i}))
      simpa [measureReal_def, ENNReal.toReal_mul, hB_def] using this
    rcases (measureReal_nonneg (μ := ρ) (s := c j ⁻¹' {i})).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact hB
    · rw [div_le_iff₀ h0]
      exact h1
  -- the partition sum as an integral of the cell average
  have hPK : ∀ j, partitionKL μ ρ (c j) =
      ∫ x, cellMean ρ (c j) r (c j x) * Real.log (cellMean ρ (c j) r (c j x)) ∂ρ := by
    intro j
    rw [integral_eq_sum_cells ρ (c j) (hc j) _ (integrable_comp_cell ρ (c j) (hc j)
      (fun i => cellMean ρ (c j) r i * Real.log (cellMean ρ (c j) r i)))]
    unfold partitionKL
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_comp_cell ρ (c j) (hc j)
      (fun i => cellMean ρ (c j) r i * Real.log (cellMean ρ (c j) r i)) i, hmean]
    simp only [measureReal_def]
    by_cases hp : (ρ (c j ⁻¹' {i})).toReal = 0
    · simp [hp]
    · rw [← mul_assoc, show (ρ (c j ⁻¹' {i})).toReal * ((μ (c j ⁻¹' {i})).toReal /
          (ρ (c j ⁻¹' {i})).toReal) = (μ (c j ⁻¹' {i})).toReal by field_simp]
  have hL1 := tendsto_integral_abs_cellMean_sub ρ c hc δ hδ hdiam r hri
  have hφi : Integrable (fun z => r z * Real.log (r z)) ρ :=
    (integrable_const (1 + B ^ 2)).mono' (hrm.mul hrm.log).aestronglyMeasurable (by
      filter_upwards [hrB] with z hz
      rw [Real.norm_eq_abs]
      exact SurfacePaper.abs_mul_log_le hz.1 hz.2)
  rw [show (fun j => partitionKL μ ρ (c j)) = fun j =>
      ∫ x, cellMean ρ (c j) r (c j x) * Real.log (cellMean ρ (c j) r (c j x)) ∂ρ from funext hPK]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL0, hL⟩ := abs_mul_log_sub_le B (η := ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL1 (ε / (2 * (L + 1))) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hmi : Integrable (fun x => cellMean ρ (c j) r (c j x) *
      Real.log (cellMean ρ (c j) r (c j x))) ρ :=
    integrable_comp_cell ρ (c j) (hc j) (fun i => cellMean ρ (c j) r i *
      Real.log (cellMean ρ (c j) r i))
  have hdiff : Integrable (fun x => |cellMean ρ (c j) r (c j x) - r x|) ρ :=
    ((integrable_comp_cell ρ (c j) (hc j) _).sub hri).abs
  have hNj := hN j hj
  have hI0 : 0 ≤ ∫ x, |cellMean ρ (c j) r (c j x) - r x| ∂ρ :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0] at hNj
  rw [Real.dist_eq, ← integral_sub hmi hφi]
  calc |∫ x, (cellMean ρ (c j) r (c j x) * Real.log (cellMean ρ (c j) r (c j x)) -
        r x * Real.log (r x)) ∂ρ|
      ≤ ∫ x, |cellMean ρ (c j) r (c j x) * Real.log (cellMean ρ (c j) r (c j x)) -
        r x * Real.log (r x)| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε / 2 + L * |cellMean ρ (c j) r (c j x) - r x|) ∂ρ := by
        refine integral_mono_ae (hmi.sub hφi).abs ((integrable_const _).add (hdiff.const_mul L)) ?_
        filter_upwards [hrB] with x hx
        exact hL _ _ (hmB j _).1 (hmB j _).2 hx.1 hx.2
    _ = ε / 2 + L * ∫ x, |cellMean ρ (c j) r (c j x) - r x| ∂ρ := by
        rw [integral_add (integrable_const _) (hdiff.const_mul L), integral_const,
          integral_const_mul]
        simp
    _ < ε := by
        have h1 : L * ∫ x, |cellMean ρ (c j) r (c j x) - r x| ∂ρ ≤
            (L + 1) * ∫ x, |cellMean ρ (c j) r (c j x) - r x| ∂ρ := by nlinarith
        have h2 : (L + 1) * ∫ x, |cellMean ρ (c j) r (c j x) - r x| ∂ρ <
            (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hNj (by linarith)
        have h3 : (L + 1) * (ε / (2 * (L + 1))) = ε / 2 := by
          field_simp
        linarith

end TorusEoA

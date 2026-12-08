import TorusEoA.Markov
import SurfacePaper.EntropyVariation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# No common lift: a uniform defect and the entropy lower bound

This file formalizes the lower bound of `lem:entropy` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L289 and L315–345).

* `exists_uniform_defect`: compactness of the space of probability measures (L289). If no
  probability measure is a common lift of `T₁, T₂`, then some bounded continuous test function
  of sup norm at most one sees a defect at least `c > 0`, uniformly in the measure. Instead of
  the paper's bounded-Lipschitz defect `b(F)` we use bounded continuous test functions; only
  positivity matters downstream.
* `abs_integral_comp_sub_le`: a test function bounded by one sees at most the `L¹` distance of
  the density `r = d(T_* μ)/dμ` from `1`.
* `le_two_sqrt_entropy`: combined with `SurfacePaper.integral_abs_sub_one_le`, the defect is at
  most `2 √(∫ r log r dμ)` (the display in the proof of `lem:entropy`, L337–341).
-/

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace TorusEoA

/-- The defect of a test function `φ` for the map `T` against the measure `μ`. -/
noncomputable def testDefect {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (T : X → X) (φ : X →ᵇ ℝ) (μ : Measure X) : ℝ :=
  |∫ z, φ (T z) ∂μ - ∫ z, φ z ∂μ|

/-- The defect of a fixed test function is continuous on probability measures (weak
convergence). -/
lemma continuous_testDefect {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (T : X → X) (hT : Continuous T) (φ : X →ᵇ ℝ) :
    Continuous fun μ : ProbabilityMeasure X => testDefect T φ (μ : Measure X) := by
  have c0 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  have c1 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (φ.compContinuous ⟨T, hT⟩)
  exact continuous_abs.comp (c1.sub c0)

/-- If `T` does not preserve the probability measure `μ`, some bounded continuous test function
of norm at most one has a nonzero defect. -/
lemma exists_testDefect_pos_of_map_ne {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : X → X) (hT : Continuous T) (μ : Measure X) [IsProbabilityMeasure μ]
    (h : μ.map T ≠ μ) : ∃ φ : X →ᵇ ℝ, ‖φ‖ ≤ 1 ∧ 0 < testDefect T φ μ := by
  obtain ⟨f, hf⟩ : ∃ f : X →ᵇ ℝ, ∫ z, f (T z) ∂μ ≠ ∫ z, f z ∂μ := by
    by_contra! H
    apply h
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact H f
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hf0
  refine ⟨‖f‖⁻¹ • f, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · unfold testDefect
    simp only [smul_apply, smul_eq_mul,
      integral_const_mul]
    rw [← mul_sub, abs_mul]
    exact mul_pos (abs_pos.2 (inv_ne_zero hn.ne')) (abs_pos.2 (sub_ne_zero.2 hf))

/-- Compactness: if no probability measure is a common lift, the defect is bounded below
uniformly. -/
theorem exists_uniform_defect {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (T₁ T₂ : X → X) (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (hno : ∀ μ : Measure X, IsProbabilityMeasure μ → ¬ IsCommonLift T₁ T₂ μ) :
    ∃ c > 0, ∀ μ : Measure X, IsProbabilityMeasure μ → ∃ φ : X →ᵇ ℝ, ‖φ‖ ≤ 1 ∧
      (c ≤ |∫ z, φ (T₁ z) ∂μ - ∫ z, φ z ∂μ| ∨ c ≤ |∫ z, φ (T₂ z) ∂μ - ∫ z, φ z ∂μ|) := by
  classical
  let D : (X →ᵇ ℝ) → Measure X → ℝ := fun φ μ => max (testDefect T₁ φ μ) (testDefect T₂ φ μ)
  have hcont : ∀ φ : X →ᵇ ℝ, Continuous fun μ : ProbabilityMeasure X => D φ (μ : Measure X) :=
    fun φ => (continuous_testDefect T₁ h₁ φ).max (continuous_testDefect T₂ h₂ φ)
  have hpos : ∀ ν : ProbabilityMeasure X, ∃ φ : X →ᵇ ℝ, ‖φ‖ ≤ 1 ∧ 0 < D φ (ν : Measure X) := by
    intro ν
    have hnl := hno (ν : Measure X) inferInstance
    unfold IsCommonLift at hnl
    by_cases h1 : (ν : Measure X).map T₁ = ν
    · have h2 : (ν : Measure X).map T₂ ≠ ν := fun h2 => hnl ⟨h1, h2⟩
      obtain ⟨φ, hφ, hφp⟩ := exists_testDefect_pos_of_map_ne T₂ h₂ (ν : Measure X) h2
      exact ⟨φ, hφ, lt_of_lt_of_le hφp (le_max_right _ _)⟩
    · obtain ⟨φ, hφ, hφp⟩ := exists_testDefect_pos_of_map_ne T₁ h₁ (ν : Measure X) h1
      exact ⟨φ, hφ, lt_of_lt_of_le hφp (le_max_left _ _)⟩
  choose φ hφ1 hφpos using hpos
  let U : ProbabilityMeasure X → Set (ProbabilityMeasure X) :=
    fun ν => {μ | D (φ ν) (ν : Measure X) / 2 < D (φ ν) (μ : Measure X)}
  have hUo : ∀ ν, IsOpen (U ν) := fun ν => isOpen_lt continuous_const (hcont (φ ν))
  have hcover : (Set.univ : Set (ProbabilityMeasure X)) ⊆ ⋃ ν, U ν := fun ν _ =>
    Set.mem_iUnion.2 ⟨ν, by
      show D (φ ν) (ν : Measure X) / 2 < D (φ ν) (ν : Measure X)
      linarith [hφpos ν]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ ν ∈ t, c ≤ D (φ ν) (ν : Measure X) / 2 := by
    rw [Filter.eventually_all_finset]
    intro ν _
    exact nhdsWithin_le_nhds (eventually_le_nhds (by linarith [hφpos ν]))
  obtain ⟨c, hc, hcpos⟩ :=
    (hev.and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  refine ⟨c, hcpos, fun μ hμ => ?_⟩
  obtain ⟨ν, hνt, hμν⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (⟨μ, hμ⟩ : ProbabilityMeasure X)))
  refine ⟨φ ν, hφ1 ν, ?_⟩
  have hlt : c < D (φ ν) μ := lt_of_le_of_lt (hc ν hνt) hμν
  exact le_max_iff.1 hlt.le

/-- A test function sees at most the L¹ distance of the density from 1. -/
theorem abs_integral_comp_sub_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (hT : Measurable T) (r : X → ℝ) (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) (C : ℝ) (hrC : ∀ z, r z ≤ C)
    (hdens : μ.map T = μ.withDensity (fun z => ENNReal.ofReal (r z)))
    (φ : X → ℝ) (hφ : Measurable φ) (hφ1 : ∀ z, |φ z| ≤ 1) :
    |∫ z, φ (T z) ∂μ - ∫ z, φ z ∂μ| ≤ ∫ z, |r z - 1| ∂μ := by
  have hint : ∀ {f : X → ℝ}, Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) → Integrable f μ :=
    fun hf B hb => (integrable_const B).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z)
  have hrφ : ∫ z, φ (T z) ∂μ = ∫ z, r z * φ z ∂μ := by
    rw [← integral_map hT.aemeasurable hφ.aestronglyMeasurable, hdens,
      integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
        (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [ENNReal.toReal_ofReal (hr0 z), smul_eq_mul]
  have h1 : Integrable (fun z => r z * φ z) μ := hint (hr.mul hφ) C fun z => by
    rw [abs_mul, abs_of_nonneg (hr0 z)]
    nlinarith [abs_nonneg (φ z), hφ1 z, hr0 z, hrC z]
  have hφi : Integrable φ μ := hint hφ 1 hφ1
  have habs : Integrable (fun z => |r z - 1|) μ :=
    hint (continuous_abs.measurable.comp (hr.sub measurable_const)) (C + 1) fun z => by
      rw [abs_abs, abs_le]
      constructor <;> linarith [hr0 z, hrC z]
  rw [hrφ, ← integral_sub h1 hφi]
  calc |∫ z, (r z * φ z - φ z) ∂μ| ≤ ∫ z, |r z * φ z - φ z| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, |r z - 1| ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _) habs
        (Filter.Eventually.of_forall fun z => ?_)
      have : r z * φ z - φ z = (r z - 1) * φ z := by ring
      simp only
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 z)

/-- Consequence: the defect is controlled by the relative entropy `∫ r log r`. -/
theorem le_two_sqrt_entropy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (hT : Measurable T) (r : X → ℝ) (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) (C : ℝ) (hrC : ∀ z, r z ≤ C)
    (hdens : μ.map T = μ.withDensity (fun z => ENNReal.ofReal (r z)))
    (φ : X → ℝ) (hφ : Measurable φ) (hφ1 : ∀ z, |φ z| ≤ 1) :
    |∫ z, φ (T z) ∂μ - ∫ z, φ z ∂μ| ≤ 2 * Real.sqrt (∫ z, r z * Real.log (r z) ∂μ) := by
  have hone : ∫ z, r z ∂μ = 1 := by
    have h := congrArg (fun ν : Measure X => ∫ _z, (1 : ℝ) ∂ν) hdens
    rw [integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
        (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [ENNReal.toReal_ofReal (hr0 z)]
  exact (abs_integral_comp_sub_le μ T hT r hr hr0 C hrC hdens φ hφ hφ1).trans
    (SurfacePaper.integral_abs_sub_one_le r hr hr0 C hrC hone)

end TorusEoA

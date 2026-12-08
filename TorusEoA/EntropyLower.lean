import TorusEoA.CommonLift
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The lower bound of `lem:entropy` at `p = 1/2`

This file formalizes the left inequality of `(eq:entropy)` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L315–345) at `p = 1/2`:
if no probability measure is a common lift of `T₁, T₂`, then the relative entropy
`𝓗(μ) = ½ KL(T₁_* μ | μ) + ½ KL(T₂_* μ | μ)` of stationary probability measures is bounded below
by a positive constant.

* `map_le_two_smul`: stationarity gives `T_i_* μ ≤ 2 μ`, i.e. `r_h ≤ 1/p_h` (L319).
* `relEntropy_nonneg`: `∫ r log r ≥ ∫ (r - 1) = 0`.
* `exists_walkEntropy_lower_bound`: combines the uniform defect `c₀` of
  `exists_uniform_defect` with `le_two_sqrt_entropy`; the constant is `c₀² / 8`, matching the
  paper's `min(p, 1-p) b(F)² / 4` at `p = 1/2`. As in `TorusEoA.CommonLift`, the defect is taken
  over bounded continuous test functions of sup norm at most one instead of `b(F)`.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace TorusEoA

/-- The density of `T_* μ` with respect to `μ`, as a real function (`r_h`, L319). -/
noncomputable def pushDensity {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) : X → ℝ :=
  fun z => ((μ.map T).rnDeriv μ z).toReal

/-- `KL(T_* μ | μ) = ∫ r log r dμ` (L320). -/
noncomputable def relEntropy {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) : ℝ :=
  ∫ z, pushDensity T μ z * Real.log (pushDensity T μ z) ∂μ

/-- `𝓗(μ) = ½ KL(T₁_* μ | μ) + ½ KL(T₂_* μ | μ)` (L320, p = 1/2). -/
noncomputable def walkEntropy {X : Type*} [MeasurableSpace X] (T₁ T₂ : X → X) (μ : Measure X) : ℝ :=
  (relEntropy T₁ μ + relEntropy T₂ μ) / 2

/-- For a stationary measure, `μ = (T₁_* μ + T₂_* μ)/2`, so each pushforward is at most
`2 μ`; in particular its density is at most `2` (`r_h ≤ 1/p_h`, L319). -/
theorem map_le_two_smul {X : Type*} [MeasurableSpace X] (T₁ T₂ : X → X) (μ : Measure X)
    (hμ : IsStationary T₁ T₂ μ) :
    μ.map T₁ ≤ 2 • μ ∧ μ.map T₂ ≤ 2 • μ := by
  have h2 : 2 • μ = μ.map T₁ + μ.map T₂ := by
    unfold IsStationary markovDual at hμ
    conv_lhs => rw [← hμ]
    rw [two_nsmul, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  rw [h2]
  exact ⟨Measure.le_add_right le_rfl, Measure.le_add_left le_rfl⟩

/-- If `T_* μ ≤ 2 μ`, the density of `T_* μ` agrees a.e. with a measurable function with values
in `[0, 2]` everywhere. -/
lemma exists_bounded_density {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X)
    [IsFiniteMeasure μ] (h : μ.map T ≤ 2 • μ) :
    ∃ r : X → ℝ, Measurable r ∧ (∀ z, 0 ≤ r z) ∧ (∀ z, r z ≤ 2) ∧
      μ.map T = μ.withDensity (fun z => ENNReal.ofReal (r z)) ∧
      r =ᵐ[μ] pushDensity T μ := by
  have hac : μ.map T ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    refine le_antisymm ?_ zero_le
    calc (μ.map T) s ≤ (2 • μ) s := h s
      _ = 0 := by simp [hs]
  have hle : ∀ᵐ z ∂μ, (μ.map T).rnDeriv μ z ≤ 2 :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ) (Measure.measurable_rnDeriv _ _)
      (g := fun _ => (2 : ENNReal)) fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]
        calc (μ.map T) s ≤ (2 • μ) s := h s
          _ = 2 * μ s := by simp [two_mul]
  have hfin := Measure.rnDeriv_lt_top (μ.map T) μ
  have hmin : ∀ᵐ z ∂μ, min (pushDensity T μ z) 2 = pushDensity T μ z := by
    filter_upwards [hle] with z h1
    refine min_eq_left ?_
    have := ENNReal.toReal_mono (by norm_num) h1
    simpa [pushDensity] using this
  refine ⟨fun z => min (pushDensity T μ z) 2, ?_, ?_, ?_, ?_, hmin⟩
  · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  · intro z
    exact le_min ENNReal.toReal_nonneg (by norm_num)
  · intro z
    exact min_le_right _ _
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (μ.map T) μ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hmin, hfin] with z h1 h2
    simp only [pushDensity] at h1 ⊢
    rw [h1, ENNReal.ofReal_toReal h2.ne]

/-- A bounded density of a probability measure integrates to one. -/
lemma integral_density_eq_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (r : X → ℝ) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z)
    (hdens : μ.map T = μ.withDensity (fun z => ENNReal.ofReal (r z))) :
    ∫ z, r z ∂μ = 1 := by
  have h := congrArg (fun ν : Measure X => ∫ _z, (1 : ℝ) ∂ν) hdens
  rw [integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hr0 z)]

/-- The relative entropy may be computed with any a.e. version of the density. -/
lemma relEntropy_eq_of_ae {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X)
    (r : X → ℝ) (hae : r =ᵐ[μ] pushDensity T μ) :
    relEntropy T μ = ∫ z, r z * Real.log (r z) ∂μ := by
  unfold relEntropy
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz]

theorem relEntropy_nonneg {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : μ.map T ≤ 2 • μ) : 0 ≤ relEntropy T μ := by
  obtain ⟨r, hr, hr0, hr2, hdens, hae⟩ := exists_bounded_density T μ h
  have hone := integral_density_eq_one μ T r hr hr0 hdens
  rw [relEntropy_eq_of_ae T μ r hae]
  have hint : ∀ {f : X → ℝ}, Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) → Integrable f μ :=
    fun hf B hb => (integrable_const B).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z)
  have hri : Integrable r μ := hint hr 2 fun z => by
    rw [abs_of_nonneg (hr0 z)]
    exact hr2 z
  have hi1 : Integrable (fun z => r z - 1) μ := hint (hr.sub measurable_const) 3 fun z => by
    rw [abs_le]
    constructor <;> linarith [hr0 z, hr2 z]
  have hi2 : Integrable (fun z => r z * Real.log (r z)) μ :=
    hint (hr.mul hr.log) (1 + 2 ^ 2) fun z => SurfacePaper.abs_mul_log_le (hr0 z) (hr2 z)
  calc (0 : ℝ) = ∫ z, (r z - 1) ∂μ := by
        rw [integral_sub hri (integrable_const 1), hone]
        simp
    _ ≤ ∫ z, r z * Real.log (r z) ∂μ :=
        integral_mono hi1 hi2 fun z => SurfacePaper.sub_one_le_mul_log (hr0 z)

/-- **Lower bound of `lem:entropy`.** If no probability measure is a common lift, the entropy
of stationary measures is bounded below. -/
theorem exists_walkEntropy_lower_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T₁ T₂ : X → X) (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (hno : ∀ μ : Measure X, IsProbabilityMeasure μ → ¬ IsCommonLift T₁ T₂ μ) :
    ∃ c > 0, ∀ μ : Measure X, IsProbabilityMeasure μ → IsStationary T₁ T₂ μ →
      c ≤ walkEntropy T₁ T₂ μ := by
  obtain ⟨c₀, hc₀, hdef⟩ := exists_uniform_defect T₁ T₂ h₁ h₂ hno
  refine ⟨c₀ ^ 2 / 8, by positivity, fun μ hμ hst => ?_⟩
  obtain ⟨hle₁, hle₂⟩ := map_le_two_smul T₁ T₂ μ hst
  have hK₁ := relEntropy_nonneg T₁ μ hle₁
  have hK₂ := relEntropy_nonneg T₂ μ hle₂
  have key : ∀ T : X → X, Continuous T → μ.map T ≤ 2 • μ → ∀ φ : X →ᵇ ℝ, ‖φ‖ ≤ 1 →
      c₀ ≤ |∫ z, φ (T z) ∂μ - ∫ z, φ z ∂μ| → c₀ ^ 2 / 4 ≤ relEntropy T μ := by
    intro T hT hle φ hφ hc
    obtain ⟨r, hr, hr0, hr2, hdens, hae⟩ := exists_bounded_density T μ hle
    have hb := le_two_sqrt_entropy μ T hT.measurable r hr hr0 2 hr2 hdens φ
      φ.continuous.measurable fun z => by
        have := φ.norm_coe_le_norm z
        rw [Real.norm_eq_abs] at this
        linarith
    rw [relEntropy_eq_of_ae T μ r hae]
    have h3 : c₀ / 2 ≤ Real.sqrt (∫ z, r z * Real.log (r z) ∂μ) := by linarith
    have h4 := (Real.le_sqrt' (by positivity)).1 h3
    nlinarith [h4]
  obtain ⟨φ, hφ, hor⟩ := hdef μ hμ
  unfold walkEntropy
  rcases hor with h | h
  · have := key T₁ h₁ hle₁ φ hφ h
    linarith
  · have := key T₂ h₂ hle₂ φ hφ h
    linarith

end TorusEoA

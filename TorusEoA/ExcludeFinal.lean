import TorusEoA.Returns
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TorusEoA.Differentiation
import TorusEoA.SL2Invariance
import TorusEoA.Disintegration

/-!
# Final steps of `prop:exclude`

Torus paper, L1176–1311.
* `ae_tendsto_mean_osc_all`: the last sentence of the proof of `lem:diff` (L1236). Differentiation
  is applied to a countable uniformly dense family of continuous tests on directions and then
  passed to every continuous test.
* `false_of_integral_invariant_exp`: the final contradiction (`false_of_invariant_exp`, stated
  for matrices and pushforward measures), restated for continuous linear maps and integrals of
  continuous tests.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

/-! ### Differentiation for every continuous test -/

lemma abs_integral_le_norm_dir (μ : Measure Dir) [IsProbabilityMeasure μ] (ψ : C(Dir, ℝ)) :
    |∫ d, ψ d ∂μ| ≤ ‖ψ‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun d => ψ d)
    (Eventually.of_forall fun d => ψ.norm_coe_le_norm d)
  simpa [Real.norm_eq_abs] using h

lemma integrable_dir (μ : Measure Dir) [IsProbabilityMeasure μ] (ψ : C(Dir, ℝ)) :
    Integrable (fun d => ψ d) μ :=
  Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
    (Eventually.of_forall fun d => ψ.norm_coe_le_norm d)

lemma abs_integral_sub_le_dist (μ : Measure Dir) [IsProbabilityMeasure μ] (ψ φ : C(Dir, ℝ)) :
    |∫ d, ψ d ∂μ - ∫ d, φ d ∂μ| ≤ dist ψ φ := by
  rw [dist_eq_norm, ← integral_sub (integrable_dir μ ψ) (integrable_dir μ φ)]
  simpa using abs_integral_le_norm_dir μ (ψ - φ)

lemma integrable_kernel_dir (ν : Measure Torus) [IsProbabilityMeasure ν]
    (η : ProbabilityTheory.Kernel Torus Dir) [ProbabilityTheory.IsMarkovKernel η]
    (ψ : C(Dir, ℝ)) : Integrable (fun y => ∫ d, ψ d ∂(η y)) ν :=
  Integrable.of_bound (ψ.continuous.stronglyMeasurable.integral_kernel (κ := η)).aestronglyMeasurable
    ‖ψ‖ (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using abs_integral_le_norm_dir (η y) ψ)

/-- The elementary estimate closing the approximation argument. -/
lemma abs_inv_mul_lt_of_le (m I Ik δ ε : ℝ) (hm : 0 ≤ m) (hI : 0 ≤ I)
    (hint : I ≤ Ik + m * (2 * δ)) (h1 : |m⁻¹ * Ik| < ε / 2) (hδ : 2 * δ < ε / 2)
    (hδ0 : 0 ≤ δ) : |m⁻¹ * I| < ε := by
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 hm
  have hmm : m⁻¹ * m ≤ 1 := by
    rcases eq_or_ne m 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  rw [abs_of_nonneg (mul_nonneg hmi hI)]
  have hIk := (abs_lt.1 h1).2
  calc m⁻¹ * I ≤ m⁻¹ * (Ik + m * (2 * δ)) := mul_le_mul_of_nonneg_left hint hmi
    _ = m⁻¹ * Ik + (m⁻¹ * m) * (2 * δ) := by ring
    _ ≤ m⁻¹ * Ik + 1 * (2 * δ) := by gcongr
    _ < ε := by linarith

/-- Differentiation for every continuous test at once (end of the proof of `lem:diff`). For
almost every `x`, along any radii with bounded growth, the mean oscillation of `y ↦ η_y(ψ)`
tends to zero for every continuous `ψ` on directions. -/
theorem ae_tendsto_mean_osc_all (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (η : ProbabilityTheory.Kernel Torus Dir)
    [ProbabilityTheory.IsMarkovKernel η] :
    ∀ᵐ x ∂ν, ∀ R : ℕ → ℝ, (∀ r, 0 < R r) → Filter.Tendsto R Filter.atTop (nhds 0) →
      (∀ r, 0 < ν (Metric.closedBall x (32 * R r)) ∧
        ν (Metric.closedBall x (32 * R r)) ≤ 32 ^ 12 * ν (Metric.closedBall x (R r))) →
      ∀ ψ : Dir → ℝ, Continuous ψ →
        Filter.Tendsto (fun r => (ν (Metric.closedBall x (4 * R r))).toReal⁻¹ *
          ∫ y in Metric.closedBall x (4 * R r), |∫ d, ψ d ∂(η y) - ∫ d, ψ d ∂(η x)| ∂ν)
          Filter.atTop (nhds 0) := by
  obtain ⟨ψs, hψs⟩ := TopologicalSpace.exists_dense_seq C(Dir, ℝ)
  have hae : ∀ᵐ x ∂ν, ∀ k : ℕ, ∀ R : ℕ → ℝ, (∀ r, 0 < R r) → Tendsto R atTop (𝓝 0) →
      (∀ r, 0 < ν (Metric.closedBall x (32 * R r)) ∧
        ν (Metric.closedBall x (32 * R r)) ≤ 32 ^ 12 * ν (Metric.closedBall x (R r))) →
      Tendsto (fun r => (ν (Metric.closedBall x (4 * R r))).toReal⁻¹ *
        ∫ y in Metric.closedBall x (4 * R r),
          |∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x)| ∂ν) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    exact ae_tendsto_mean_osc ν (32 ^ 12) (by norm_num) (fun y => ∫ d, ψs k d ∂(η y))
      (integrable_kernel_dir ν η (ψs k))
  filter_upwards [hae] with x hx R hRpos hR0 hgrow ψ hψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := hψs.exists_dist_lt (⟨ψ, hψ⟩ : C(Dir, ℝ)) (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hx k R hRpos hR0 hgrow) (ε / 2) (by positivity)
  refine ⟨N, fun r hr => ?_⟩
  have h1 := hN r hr
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have hpt : ∀ y, |∫ d, ψ d ∂(η y) - ∫ d, ψ d ∂(η x)| ≤
      |∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x)| + 2 * dist (⟨ψ, hψ⟩ : C(Dir, ℝ)) (ψs k) := by
    intro y
    have hy := abs_le.1 (abs_integral_sub_le_dist (η y) ⟨ψ, hψ⟩ (ψs k))
    have hx' := abs_le.1 (abs_integral_sub_le_dist (η x) ⟨ψ, hψ⟩ (ψs k))
    simp only [ContinuousMap.coe_mk] at hy hx'
    have e1 := le_abs_self (∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x))
    have e2 := neg_abs_le (∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x))
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hx'.1, hx'.2]
  have hgi : Integrable (fun y => |∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x)|) ν :=
    ((integrable_kernel_dir ν η (ψs k)).sub (integrable_const _)).abs
  have hint : ∫ y in Metric.closedBall x (4 * R r), |∫ d, ψ d ∂(η y) - ∫ d, ψ d ∂(η x)| ∂ν ≤
      ∫ y in Metric.closedBall x (4 * R r), (|∫ d, ψs k d ∂(η y) - ∫ d, ψs k d ∂(η x)| +
        2 * dist (⟨ψ, hψ⟩ : C(Dir, ℝ)) (ψs k)) ∂ν :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
      ((hgi.add (integrable_const _)).integrableOn) (Eventually.of_forall hpt)
  rw [integral_add hgi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
    measureReal_def] at hint
  exact abs_inv_mul_lt_of_le _ _ _ _ _ ENNReal.toReal_nonneg
    (integral_nonneg fun y => abs_nonneg _) hint h1 (by linarith) dist_nonneg

/-! ### The final contradiction for continuous linear maps -/

/-- The matrix of a continuous linear map of `R2`, as a ring homomorphism. -/
noncomputable def clmToMatrix : (R2 →L[ℝ] R2) →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := Fin 2)).toRingHom.comp
    ContinuousLinearMap.toLinearMapRingHom

lemma clmToMatrix_apply (N : R2 →L[ℝ] R2) :
    clmToMatrix N = LinearMap.toMatrix' (N : R2 →ₗ[ℝ] R2) := rfl

lemma continuous_clmToMatrix : Continuous clmToMatrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [clmToMatrix_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact (continuous_apply i).comp (continuous_id.clm_apply continuous_const)

lemma clmToMatrix_exp (X : R2 →L[ℝ] R2) :
    clmToMatrix (NormedSpace.exp X) = NormedSpace.exp (clmToMatrix X) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).map clmToMatrix
    continuous_clmToMatrix
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)) (clmToMatrix X)]
  refine (HasSum.tsum_eq ?_).symm
  convert h using 1
  funext n
  simp only [Function.comp_apply, map_inv_natCast_smul clmToMatrix ℝ ℝ, map_pow]

lemma clmToMatrix_smul (c : ℝ) (N : R2 →L[ℝ] R2) : clmToMatrix (c • N) = c • clmToMatrix N := by
  simp [clmToMatrix_apply]

lemma clmDir_eq_dirAct (N : R2 →L[ℝ] R2) : clmDir N = dirAct (clmToMatrix N) := by
  funext d
  have h : Matrix.mulVec (clmToMatrix N) (d : R2) = N d := by
    rw [clmToMatrix_apply, LinearMap.toMatrix'_mulVec]; rfl
  simp only [clmDir, dirAct, h]

/-- `clmToMatrix` as a linear map. -/
noncomputable def clmToMatrixₗ : (R2 →L[ℝ] R2) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun N := clmToMatrix N
  map_add' := map_add clmToMatrix
  map_smul' c N := clmToMatrix_smul c N

lemma injective_clmToMatrix : Function.Injective clmToMatrix := fun _ _ h =>
  ContinuousLinearMap.coe_injective (LinearMap.toMatrix'.injective h)

/-- **The final contradiction for linear maps.** No probability on directions satisfies
`η(φ) = η(φ ∘ exp(sAᵢ))` for every continuous `φ`, every `0 < s ≤ 1/4` and a basis `Aᵢ` of the
trace-zero maps. -/
theorem false_of_integral_invariant_exp (η : MeasureTheory.Measure Dir)
    [MeasureTheory.IsProbabilityMeasure η] (A : Fin 3 → (R2 →L[ℝ] R2))
    (htr : ∀ i, LinearMap.trace ℝ R2 (A i : R2 →ₗ[ℝ] R2) = 0) (hA : LinearIndependent ℝ A)
    (hinv : ∀ i (s : ℝ), 0 < s → s ≤ 1 / 4 → ∀ φ : Dir → ℝ, Continuous φ →
      ∫ d, φ d ∂η = ∫ d, φ (clmDir (NormedSpace.exp (s • A i)) d) ∂η) : False := by
  refine false_of_invariant_exp η (fun i => clmToMatrix (A i)) (fun i => ?_) ?_
    (fun i s hs hs' => ?_)
  · have h := htr i
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
      LinearMap.toMatrix_eq_toMatrix'] at h
    exact h
  · have hker : LinearMap.ker clmToMatrixₗ = ⊥ :=
      LinearMap.ker_eq_bot.2 injective_clmToMatrix
    exact hA.map' clmToMatrixₗ hker
  · have hM : NormedSpace.exp (s • clmToMatrix (A i)) =
        clmToMatrix (NormedSpace.exp (s • A i)) := by
      rw [clmToMatrix_exp, clmToMatrix_smul]
    have hmeas : Measurable (dirAct (NormedSpace.exp (s • clmToMatrix (A i)))) :=
      measurable_dirAct _ fun v hv => mulVec_exp_ne_zero (clmToMatrix (A i)) s hv
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable, hM,
      ← clmDir_eq_dirAct]
    exact (hinv i s hs hs' f f.continuous).symm

end TorusEoA

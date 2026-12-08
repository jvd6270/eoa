import TorusEoA.Bundle
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# No probability on directions is invariant under `SL₂(ℝ)` one-parameter groups

End of the proof of `prop:exclude` (torus paper, L1296–1311). Instead of the inverse function
theorem we linearize: for a test function `φ` on directions that is homogeneous of degree `0`,
invariance under `exp (s A)` for `0 < s ≤ 1/4` gives `∫ Dφ(d)(A d) dη = 0`, which is linear in
`A`. Since the `A i` span `sl₂`, it holds for `diag(1,-1)` and for the swap matrix, and for two
suitable `φ` these two integrands add up to `1`.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace TorusEoA

/-- The action of a matrix on directions (identity where the image would vanish). -/
noncomputable def dirAct (M : Matrix (Fin 2) (Fin 2) ℝ) (d : Dir) : Dir :=
  if h : M.mulVec (d : R2) = 0 then d else toDir (M.mulVec d) h

/-- The quadratic form `x² + y²`. -/
def qf (w : R2) : ℝ := w 0 * w 0 + w 1 * w 1

/-- Test functions `x²/(x²+y²)` (`j = 0`) and `xy/(x²+y²)` (`j = 1`). -/
noncomputable def tf (j : Fin 2) (w : R2) : ℝ := w 0 * w j / qf w

/-- Numerator of the derivative of `tf j` at `w` in the direction `A w`. -/
noncomputable def numG (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (w : R2) : ℝ :=
  ((A *ᵥ w) 0 * w j + w 0 * (A *ᵥ w) j) * qf w -
    w 0 * w j * (((A *ᵥ w) 0 * w 0 + w 0 * (A *ᵥ w) 0) + ((A *ᵥ w) 1 * w 1 + w 1 * (A *ᵥ w) 1))

/-- The derivative of `tf j` at `w` in the direction `A w`. -/
noncomputable def Gf (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (w : R2) : ℝ :=
  numG j A w / qf w ^ 2

lemma continuous_qf : Continuous qf := by unfold qf; fun_prop

lemma continuous_numG (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (numG j A) := by
  have h : ∀ i, Continuous fun w : R2 => (A *ᵥ w) i := fun i =>
    (continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)
  unfold numG qf
  fun_prop

lemma qf_pos {w : R2} (hw : w ≠ 0) : 0 < qf w := by
  unfold qf
  by_contra h
  push Not at h
  have h0 : w 0 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
  have h1 : w 1 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
  exact hw (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))

lemma tf_smul (j : Fin 2) {c : ℝ} (hc : c ≠ 0) (w : R2) : tf j (c • w) = tf j w := by
  unfold tf qf
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show c * w 0 * (c * w 0) + c * w 1 * (c * w 1) = c ^ 2 * (w 0 * w 0 + w 1 * w 1) by ring,
    show c * w 0 * (c * w j) = c ^ 2 * (w 0 * w j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

lemma Gf_smul (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} (hc : c ≠ 0) (w : R2) :
    Gf j A (c • w) = Gf j A w := by
  unfold Gf numG qf
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 4 hc)]
  congr 1 <;> ring

lemma abs_tf_le (j : Fin 2) (w : R2) : |tf j w| ≤ 1 := by
  unfold tf
  have hq : 0 ≤ qf w := by unfold qf; nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
  rw [abs_div, abs_of_nonneg hq]
  rcases hq.eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  rw [div_le_one h]
  unfold qf
  have key : ∀ k : Fin 2, |w 0 * w k| ≤ w 0 * w 0 + w 1 * w 1 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 + w 1),
        mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
  exact key j

lemma measurable_tf (j : Fin 2) : Measurable (tf j) := by
  unfold tf qf; fun_prop

lemma measurable_Gf (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (Gf j A) :=
  (continuous_numG j A).measurable.div (continuous_qf.measurable.pow_const 2)

lemma continuous_Gf_dir (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun d : Dir => Gf j A d :=
  Continuous.div ((continuous_numG j A).comp continuous_subtype_val)
    ((continuous_qf.comp continuous_subtype_val).pow 2) fun d =>
      pow_ne_zero 2 (qf_pos (Dir.ne_zero d)).ne'

instance : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

lemma Gf_bound (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ K, ∀ w : R2, w ≠ 0 → |Gf j A w| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Dir)).exists_bound_of_continuousOn
    (continuous_Gf_dir j A).continuousOn
  refine ⟨K, fun w hw => ?_⟩
  have hn : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hw)
  rw [← Gf_smul j A hn w]
  simpa using hK (toDir w hw) (Set.mem_univ _)

lemma integrable_Gf (η : Measure Dir) [IsFiniteMeasure η] (j : Fin 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Integrable (fun d : Dir => Gf j A d) η := by
  obtain ⟨K, hK⟩ := Gf_bound j A
  exact Integrable.of_bound ((measurable_Gf j A).comp measurable_subtype_coe).aestronglyMeasurable
    K (Eventually.of_forall fun d => by
      simpa [Real.norm_eq_abs] using hK d (Dir.ne_zero d))

lemma mulVec_exp_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) {v : R2} (hv : v ≠ 0) :
    NormedSpace.exp (s • A) *ᵥ v ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ := Matrix.isUnit_exp (s • A)
  apply hv
  have : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((u : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [← this, hu, h, Matrix.mulVec_zero]

lemma measurable_dirAct (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ v : R2, v ≠ 0 → M *ᵥ v ≠ 0) :
    Measurable (dirAct M) := by
  have hc : Continuous fun d : Dir => M *ᵥ (d : R2) :=
    continuous_const.matrix_mulVec continuous_subtype_val
  have h : dirAct M = fun d => ⟨‖M *ᵥ (d : R2)‖⁻¹ • (M *ᵥ (d : R2)),
      (toDir _ (hM _ (Dir.ne_zero d))).2⟩ := by
    funext d
    simp only [dirAct, hM _ (Dir.ne_zero d), ↓reduceDIte]
    rfl
  rw [h]
  exact ((hc.norm.inv₀ fun d => norm_ne_zero_iff.mpr (hM _ (Dir.ne_zero d))).smul
    hc).subtype_mk _ |>.measurable

section Deriv

open scoped Matrix.Norms.Operator

lemma hasDerivAt_tf_exp (j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) {v : R2} (hv : v ≠ 0)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => tf j (NormedSpace.exp (t • A) *ᵥ v))
      (Gf j A (NormedSpace.exp (s • A) *ᵥ v)) s := by
  have hM := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] R2 :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have hw : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) s := by
    have := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s hM
    rw [Matrix.mulVec_mulVec]
    exact this
  have hc : ∀ i, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A) *ᵥ v) i)
      ((A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) i) s := fun i => (hasDerivAt_pi.1 hw) i
  have hq := qf_pos (mulVec_exp_ne_zero A s hv)
  exact ((hc 0).mul (hc j)).div (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))) hq.ne'

end Deriv

/-- Infinitesimal invariance: invariance under `exp (s A)`, `0 < s ≤ 1/4`, forces
`∫ Dφ(d)(A d) dη = 0` for the test functions `φ = tf j`. -/
lemma integral_Gf_eq_zero (η : Measure Dir) [IsProbabilityMeasure η] (j : Fin 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hinv : ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → η.map (dirAct (NormedSpace.exp (s • A))) = η) :
    ∫ d, Gf j A d ∂η = 0 := by
  have hmtf : Measurable fun d : Dir => tf j d := (measurable_tf j).comp measurable_subtype_coe
  have hint : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      Integrable (fun d : Dir => tf j (M *ᵥ (d : R2))) η := by
    intro M
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun d => ?_)
    · exact ((measurable_tf j).comp
        ((continuous_const.matrix_mulVec continuous_subtype_val).measurable)).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using abs_tf_le j _
  have hint1 : Integrable (fun d : Dir => tf j d) η := by simpa using hint 1
  have hEq : ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      ∫ d, tf j (NormedSpace.exp (s • A) *ᵥ (d : R2)) ∂η = ∫ d, tf j d ∂η := by
    intro s hs hs'
    have hmeas : AEMeasurable (dirAct (NormedSpace.exp (s • A))) η :=
      (measurable_dirAct _ fun v hv => mulVec_exp_ne_zero A s hv).aemeasurable
    conv_rhs => rw [← hinv s hs hs']
    rw [integral_map hmeas hmtf.aestronglyMeasurable]
    congr 1
    funext d
    have hne := mulVec_exp_ne_zero A s (Dir.ne_zero d)
    simp only [dirAct, hne, ↓reduceDIte, coe_toDir]
    rw [tf_smul j (inv_ne_zero (norm_ne_zero_iff.mpr hne))]
  obtain ⟨K, hK⟩ := Gf_bound j A
  have hlip : ∀ d : Dir, ∀ s : ℝ, 0 ≤ s →
      |tf j (NormedSpace.exp (s • A) *ᵥ (d : R2)) - tf j d| ≤ K * s := by
    intro d s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => tf j (NormedSpace.exp (t • A) *ᵥ (d : R2)))
      (a := 0) (b := s) (C := K)
      (fun t _ => (hasDerivAt_tf_exp j A (Dir.ne_zero d) t).hasDerivWithinAt)
      (fun t _ => hK _ (mulVec_exp_ne_zero A t (Dir.ne_zero d))) s (Set.right_mem_Icc.2 hs)
    simpa [NormedSpace.exp_zero] using this
  set F : ℝ → Dir → ℝ := fun s d => s⁻¹ * (tf j (NormedSpace.exp (s • A) *ᵥ (d : R2)) - tf j d)
    with hF
  have hlim : Tendsto (fun s => ∫ d, F s d ∂η) (𝓝[>] 0) (𝓝 (∫ d, Gf j A d ∂η)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const K) ?_
    · exact Eventually.of_forall fun s =>
        ((hint _).sub hint1).aestronglyMeasurable.const_mul s⁻¹
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine Eventually.of_forall fun d => ?_
      rw [hF, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
      linarith [hlip d s hs.le]
    · refine Eventually.of_forall fun d => ?_
      have := (hasDerivAt_tf_exp j A (Dir.ne_zero d) 0).tendsto_slope_zero_right
      simpa [hF, NormedSpace.exp_zero] using this
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ d, F s d ∂η = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
    rw [hF]
    simp only
    rw [integral_const_mul, integral_sub (hint _) hint1, hEq s hs.1 hs.2.le, sub_self, mul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun s hs => hs.symm))

/-- A linearly independent triple of trace-zero `2 × 2` matrices spans all trace-zero
matrices. -/
lemma mem_span_of_trace_zero (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (htr : ∀ i, (A i).trace = 0) (hbasis : LinearIndependent ℝ A)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0) :
    X ∈ Submodule.span ℝ (Set.range A) := by
  set T := LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ) with hT
  have hle : Submodule.span ℝ (Set.range A) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [hT] using htr i
  have hrange : LinearMap.range (Matrix.traceLinearMap (Fin 2) ℝ ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Matrix.diagonal ![c, 0], by simp [Matrix.trace]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
  rw [hrange, finrank_top, Module.finrank_matrix] at h1
  simp only [Module.finrank_self, Fintype.card_fin] at h1
  have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range A)) = 3 := by
    rw [finrank_span_eq_card hbasis]; simp
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [← hT] at h1; omega)
  rw [heq]
  simpa [hT] using hX

/-- **End of the proof of `prop:exclude`.** No probability on directions is invariant under
the one-parameter groups `exp(s A_i)`, `0 < s ≤ 1/4`, of a basis `A₁, A₂, A₃` of `sl₂(ℝ)`. -/
theorem false_of_invariant_exp (η : MeasureTheory.Measure Dir)
    [MeasureTheory.IsProbabilityMeasure η]
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (htr : ∀ i, (A i).trace = 0)
    (hbasis : LinearIndependent ℝ A)
    (hinv : ∀ i (s : ℝ), 0 < s → s ≤ 1 / 4 →
      η.map (dirAct (NormedSpace.exp (s • A i))) = η) : False := by
  have hG : ∀ (j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℝ), X.trace = 0 →
      ∫ d, Gf j X d ∂η = 0 := by
    intro j X hX
    have hXs := mem_span_of_trace_zero A htr hbasis X hX
    clear hX
    induction hXs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact integral_Gf_eq_zero η j (A i) (hinv i)
    | zero => simp [Gf, numG]
    | add x y _ _ hx hy =>
      have : (fun d : Dir => Gf j (x + y) d) = fun d : Dir => Gf j x d + Gf j y d := by
        funext d
        simp only [Gf, numG, Matrix.add_mulVec, Pi.add_apply]
        ring
      rw [this, integral_add (integrable_Gf η j x) (integrable_Gf η j y), hx, hy, add_zero]
    | smul c x _ hx =>
      have : (fun d : Dir => Gf j (c • x) d) = fun d : Dir => c * Gf j x d := by
        funext d
        simp only [Gf, numG, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, integral_const_mul, hx, mul_zero]
  have h0 := hG 0 !![1, 0; 0, -1] (by simp [Matrix.trace])
  have h1 := hG 1 !![0, 1; 1, 0] (by simp [Matrix.trace])
  have hsum : ∀ d : Dir, Gf 0 !![1, 0; 0, -1] d + Gf 1 !![0, 1; 1, 0] d = 1 := by
    intro d
    have hq := (qf_pos (Dir.ne_zero d)).ne'
    unfold Gf
    rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hq)]
    simp [numG, qf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have := integral_add (integrable_Gf η 0 !![1, 0; 0, -1]) (integrable_Gf η 1 !![0, 1; 1, 0])
  rw [h0, h1, add_zero] at this
  simp only [hsum, integral_const, smul_eq_mul, mul_one] at this
  simp at this

end TorusEoA

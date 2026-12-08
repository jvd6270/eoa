import TorusEoA.Planar
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine density estimates (`lem:affine`)

Port of the coauthor's `SurfaceHyperbolicity/AffineFactors.lean` and
`SurfaceHyperbolicity/AffineVector.lean` (Lean 4.19) to the present Mathlib.

A single random factor acts near its centre as `u ↦ exp(d E) u + a b` (forward) or
`u ↦ exp(-d E)(u - a b)` (inverse), with `b` uniform in `[-1,1]²` and
`E = [[e₁, e₂], [e₃, -e₁]]`, `e` uniform in `[-1,1]³`.

## Conventions

* The plane is `R2 = Fin 2 → ℝ` with `volume` (Lebesgue measure). Mathlib's norm on `R2` is
  the sup norm, so `‖w‖` below is the sup norm; it is within a factor `√2` of `euclNorm w`.
* The coefficient `e ∈ [-1,1]³` is an element of `Params = R2 × ℝ`: `e.1 0 = e₁`,
  `e.1 1 = e₂`, `e.2 = e₃`.
* The four-dimensional space of (endpoint, vector) is `R2 × R2` with `volume`
  (the product measure).
* Laws are `MeasureTheory.Measure`s: `translationLaw` (uniform on `[-1,1]²`) and
  `matrixLaw` (uniform on `[-1,1]³`). The joint coefficient law is
  `matrixLaw.prod translationLaw`, i.e. the pair is ordered `(e, b)`.

## Main results

* `point_density_forward`, `point_density_inverse`, `affEndpoint_law_le`: item (1) of
  `lem:affine`, for any frozen `M` with `|det M| = 1` (constant `1/4`).
* `point_density_exp_forward`, `point_density_exp_inverse`: the same for `M = exp(±d E(e))`;
  `abs_det_exp_traceless` gives `|det exp(E(e))| = 1`.
* `affine_vector_density_forward`, `affine_vector_density_inverse`: item (2) of `lem:affine`
  for the forward and the inverse factor (sup norm); `*_euclid` versions use `euclNorm`.
* `law_after_suffix`, `endpoint_after_suffix`, `preserving_fiber_volume`: a fixed
  conservative suffix preserves the bounds.
-/

noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology NNReal ENNReal Matrix

namespace TorusEoA

/-! ### The translation coordinates (ported from `AffineFactors.lean`) -/

/-- The coefficient square `[-1,1]²`. -/
def coefSquare : Set R2 := Icc (fun _ => -1) (fun _ => 1)

/-- The uniform law of the translation coefficient `b` on `[-1,1]²`. -/
def translationLaw : Measure R2 := (4 : ℝ≥0∞)⁻¹ • volume.restrict coefSquare

theorem coefSquare_volume : volume coefSquare = 4 := by
  norm_num [coefSquare, Real.volume_Icc_pi, Fin.prod_univ_two]

instance : IsProbabilityMeasure translationLaw := ⟨by
  simp only [translationLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    coefSquare_volume]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The endpoint of one use of the factor with frozen matrix `M`:
`M u + a b` (forward) or `M (u - a b)` (inverse). -/
def affEndpoint (forward : Bool) (M : R2 →ₗ[ℝ] R2) (u : R2) (a : ℝ) (b : R2) : R2 :=
  if forward then M u + a • b else M (u - a • b)

private theorem affine_square_law (z : R2) (A : R2 →ₗ[ℝ] R2) (hA : LinearMap.det A ≠ 0) :
    let f := fun b => z + A b
    translationLaw.map f = ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal |(LinearMap.det A)⁻¹|) •
      volume.restrict (f '' coefSquare) := by
  let f := fun b => z + A b
  have hm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hadd := measurePreserving_add_left (volume : Measure R2) z
  have him : MeasurableEmbedding A :=
    (A.equivOfDetNeZero hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hf : MeasurableEmbedding f := (measurableEmbedding_addLeft z).comp him
  have hmap : (volume : Measure R2).map f = ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume := by
    rw [show f = (z + ·) ∘ A from rfl, ← Measure.map_map hadd.measurable hm,
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hA, Measure.map_smul _ hadd.measurable.aemeasurable,
      hadd.map_eq]
  have hr := hf.restrict_map (volume : Measure R2) (f '' coefSquare)
  rw [Set.preimage_image_eq _ hf.injective, hmap, Measure.restrict_smul] at hr
  change translationLaw.map f = _
  rw [translationLaw, Measure.map_smul _ hf.measurable.aemeasurable, ← hr, smul_smul]

/-- Exact law of the endpoint conditional on the frozen matrix, for both directions. -/
theorem affEndpoint_law (forward : Bool) (M : R2 →ₗ[ℝ] R2) (hM : |LinearMap.det M| = 1)
    (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (affEndpoint forward M u a) =
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) •
        volume.restrict (affEndpoint forward M u a '' coefSquare) := by
  have general (A : R2 →ₗ[ℝ] R2) (h : |LinearMap.det A| = a ^ 2) :
      translationLaw.map (fun b => M u + A b) =
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) •
        volume.restrict ((fun b => M u + A b) '' coefSquare) := by
    have hd : LinearMap.det A ≠ 0 := fun he => by
      rw [he, abs_zero] at h; exact (pow_pos ha 2).ne h
    simpa [abs_inv, h] using affine_square_law (M u) A hd
  cases forward with
  | true =>
    rw [show affEndpoint true M u a = fun b => M u + (a • (LinearMap.id : R2 →ₗ[ℝ] R2)) b from rfl]
    apply general
    simp [LinearMap.det_smul, abs_of_nonneg (sq_nonneg a)]
  | false =>
    have he : affEndpoint false M u a = fun b => M u + ((-a) • M) b := by
      funext b
      simp [affEndpoint, sub_eq_add_neg]
    rw [he]
    apply general
    simp [LinearMap.det_smul, abs_mul, hM, abs_of_nonneg (sq_nonneg a)]

/-- **`lem:affine` (1), point density with `E` frozen.** For any linear map `M` with
`|det M| = 1`, the law of the endpoint `M u + a b` (forward) or `M (u - a b)` (inverse),
with `b` uniform on `[-1,1]²`, is at most `(1/4) a⁻²` times Lebesgue measure. -/
theorem affEndpoint_law_le (forward : Bool) (M : R2 →ₗ[ℝ] R2) (hM : |LinearMap.det M| = 1)
    (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (affEndpoint forward M u a) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) := by
  rw [affEndpoint_law forward M hM u ha]
  intro B
  exact mul_le_mul_right (Measure.restrict_le_self B) _

/-- `lem:affine` (1), forward factor `u ↦ M u + a b`, stated with `C = 1/4`. -/
theorem point_density_forward (M : R2 →ₗ[ℝ] R2) (hM : |LinearMap.det M| = 1)
    (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (fun b => M u + a • b) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) :=
  affEndpoint_law_le true M hM u ha

/-- `lem:affine` (3), point part: inverse factor `u ↦ M (u - a b)`, stated with `C = 1/4`. -/
theorem point_density_inverse (M : R2 →ₗ[ℝ] R2) (hM : |LinearMap.det M| = 1)
    (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (fun b => M (u - a • b)) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) :=
  affEndpoint_law_le false M hM u ha

/-! ### The matrix-vector map (ported from `AffineVector.lean`) -/

/-- Coefficients `e = ((e₁, e₂), e₃)` of a traceless matrix. -/
abbrev Params := R2 × ℝ

/-- Continuous linear endomorphisms of the plane. -/
abbrev PlaneOp := R2 →L[ℝ] R2

private def opOf (a b c : ℝ) : PlaneOp :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; c, -a])

private def pFirst : Params →L[ℝ] R2 := ContinuousLinearMap.fst ℝ _ _
private def pLast : Params →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
private def pCoord (i : Fin 2) : R2 →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The traceless matrix `E(e) = [[e₁, e₂], [e₃, -e₁]]`, linear in `e = ((e₁, e₂), e₃)`. -/
def traceless : Params →L[ℝ] PlaneOp :=
  ((pCoord 0).comp pFirst).smulRight (opOf 1 0 0) +
  ((pCoord 1).comp pFirst).smulRight (opOf 0 1 0) + pLast.smulRight (opOf 0 0 1)

theorem traceless_apply (e : Params) (w : R2) :
    traceless e w = ![e.1 0 * w 0 + e.1 1 * w 1, e.2 * w 0 - e.1 0 * w 1] := by
  funext i
  fin_cases i <;> simp [traceless, pFirst, pLast, pCoord, opOf, Matrix.toLin'_apply,
    dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  ring

/-- `w ↦ exp(E(e)) w`. -/
def matrixVector (w : R2) (e : Params) : R2 := NormedSpace.exp (traceless e) w

private def freeCoord (b : Bool) : Params →L[ℝ] ℝ :=
  if b then (pCoord 1).comp pFirst else pLast

private def augmented (b : Bool) (w : R2) (e : Params) : Params :=
  (matrixVector w e, freeCoord b e)

private def partialJacobian (b : Bool) (w : R2) : Params →L[ℝ] Params :=
  (((ContinuousLinearMap.apply ℝ R2 w).comp traceless)).prod (freeCoord b)

private theorem jac_injective (b : Bool) (w : R2)
    (hw : if b then w 0 ≠ 0 else w 1 ≠ 0) : Injective (partialJacobian b w) := by
  change Injective (partialJacobian b w).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro e he
  have hpair : (traceless e w, freeCoord b e) = (0, 0) := he
  have hvec := congrArg Prod.fst hpair
  have hfree := congrArg Prod.snd hpair
  change traceless e w = 0 at hvec
  rw [traceless_apply] at hvec
  have h₀ := congrFun hvec 0
  have h₁ := congrFun hvec 1
  simp at h₀ h₁
  cases b
  · change w 1 ≠ 0 at hw
    change e.2 = 0 at hfree
    have ha : e.1 0 = 0 := by
      rw [hfree, zero_mul, zero_sub, neg_eq_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right hw
    have hb : e.1 1 = 0 := by
      rw [ha, zero_mul, zero_add] at h₀
      exact (mul_eq_zero.mp h₀).resolve_right hw
    exact Prod.ext (funext fun i => by fin_cases i <;> assumption) hfree
  · change w 0 ≠ 0 at hw
    change e.1 1 = 0 at hfree
    have ha : e.1 0 = 0 := by
      rw [hfree, zero_mul, add_zero] at h₀
      exact (mul_eq_zero.mp h₀).resolve_right hw
    have hc : e.2 = 0 := by
      rw [ha, zero_mul, sub_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right hw
    exact Prod.ext (funext fun i => by fin_cases i <;> assumption) hc

private def jointJacobian (b : Bool) (w : R2) : (R2 × Params) →L[ℝ] Params :=
  let dx := ContinuousLinearMap.fst ℝ R2 Params
  let de := ContinuousLinearMap.snd ℝ R2 Params
  (dx + ((ContinuousLinearMap.apply ℝ R2 w).comp (traceless.comp de))).prod
    ((freeCoord b).comp de)

private theorem strict_joint (b : Bool) (w : R2) :
    HasStrictFDerivAt (fun y : R2 × Params => augmented b y.1 y.2) (jointJacobian b w) (w, 0) := by
  let de := ContinuousLinearMap.snd ℝ R2 Params
  let dx := ContinuousLinearMap.fst ℝ R2 Params
  have he : HasStrictFDerivAt (fun y : R2 × Params => NormedSpace.exp (traceless y.2))
      (traceless.comp de) (w, 0) := by
    have h₀ : HasStrictFDerivAt (NormedSpace.exp : PlaneOp → PlaneOp)
        (1 : PlaneOp →L[ℝ] PlaneOp) (traceless.comp de (w, 0)) := by
      simpa [de] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := PlaneOp))
    exact h₀.comp (w, 0) (traceless.comp de).hasStrictFDerivAt
  have h := (he.clm_apply dx.hasStrictFDerivAt).prodMk ((freeCoord b).comp de).hasStrictFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp [jointJacobian, dx, de, NormedSpace.exp_zero]

private theorem jac_vertical (b : Bool) (w : R2) (e : Params) :
    jointJacobian b w (0, e) = partialJacobian b w e := by
  simp [jointJacobian, partialJacobian]

private theorem free_le (b : Bool) (e : Params) : |freeCoord b e| ≤ ‖e‖ := by
  cases b
  · exact norm_snd_le e
  · exact (norm_le_pi_norm e.1 (1 : Fin 2)).trans (norm_fst_le e)

/-- The determinant is nonzero at the chosen direction. Strict joint differentiability bounds
the change-of-variables constant for all nearby directions on a common neighbourhood of `0`
in the coefficients. -/
private theorem direction_neighborhood (w₀ : R2) (hw₀ : w₀ ≠ 0) :
    ∃ U ∈ 𝓝 w₀, ∃ V ∈ 𝓝 (0 : Params), ∃ K : ℝ≥0, ∀ w ∈ U, ∀ B : Set R2,
      (volume : Measure Params) (V ∩ matrixVector w ⁻¹' B) ≤ K * (volume : Measure R2) B := by
  classical
  have : (volume : Measure Params).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  obtain ⟨b, hb⟩ : ∃ b : Bool, if b then w₀ 0 ≠ 0 else w₀ 1 ≠ 0 := by
    by_cases hz : w₀ 0 = 0
    · refine ⟨false, fun h => hw₀ (funext fun i => ?_)⟩
      fin_cases i <;> assumption
    · exact ⟨true, hz⟩
  let A := partialJacobian b w₀
  have ha : A.det ≠ 0 := by
    intro h
    have hk := LinearMap.bot_lt_ker_of_det_eq_zero (f := A.toLinearMap) h
    exact hk.ne' (LinearMap.ker_eq_bot.mpr (jac_injective b w₀ hb))
  have hpos : ENNReal.ofReal |A.det| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr ha)).ne'
  obtain ⟨c, hc, hcA⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 1) (by simp) hpos
  rw [mul_one] at hcA
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det (volume : Measure Params) A hcA).and
    self_mem_nhdsWithin).exists
  obtain ⟨W, hW, happrox⟩ := (strict_joint b w₀).approximates_deriv_on_nhds (Or.inr hδpos)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  let V' := V ∩ Metric.ball 0 1
  refine ⟨U, hU, V', inter_mem hV (Metric.ball_mem_nhds _ zero_lt_one), 2 * c⁻¹, ?_⟩
  intro w hw B
  let s := V' ∩ matrixVector w ⁻¹' B
  have hsl : ApproximatesLinearOn (augmented b w) A s δ := by
    intro x hx y hy
    have hj := happrox (w, x) (hUV ⟨hw, hx.1.1⟩) (w, y) (hUV ⟨hw, hy.1.1⟩)
    simpa only [Prod.mk_sub_mk, sub_self, jac_vertical, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)] using hj
  have him : augmented b w '' s ⊆ B ×ˢ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨e, he, rfl⟩
    have hn : ‖e‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using he.1.2
    exact ⟨he.2, abs_le.mp ((free_le b e).trans hn.le)⟩
  have hc₀ : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  calc
    _ = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * volume s) :=
      (ENNReal.inv_mul_cancel_left hc₀ ENNReal.coe_ne_top).symm
    _ ≤ (c : ℝ≥0∞)⁻¹ * volume (B ×ˢ Icc (-1 : ℝ) 1) := by
      gcongr
      exact (hδ s (augmented b w) hsl).trans (measure_mono him)
    _ = _ := by
      rw [show (volume : Measure Params) (B ×ˢ Icc (-1 : ℝ) 1) =
          volume B * volume (Icc (-1 : ℝ) 1) from Measure.prod_prod _ _, Real.volume_Icc]
      norm_num [ENNReal.coe_inv hc.ne', mul_comm, mul_left_comm, mul_assoc]

/-- Uniform domination of the random vector on a common coefficient ball, for every input
direction of sup norm one. -/
theorem uniform_matrix_vector_volume :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, ∀ w : R2, ‖w‖ = 1 → ∀ B : Set R2,
      (volume : Measure Params) (Metric.ball 0 r ∩ matrixVector w ⁻¹' B) ≤
        K * (volume : Measure R2) B := by
  classical
  let sphere := Metric.sphere (0 : R2) 1
  have hS : IsCompact sphere := isCompact_sphere _ _
  let T := ↥sphere
  have lex (v : T) := direction_neighborhood v.val (fun hz => by
    have hv := v.property
    simp [sphere, hz] at hv)
  choose U hu V hv C hC using lex
  have : CompactSpace T := isCompact_iff_compactSpace.mp hS
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun v : T => (Subtype.val ⁻¹' U v : Set T))
    (fun v => continuous_subtype_val.continuousAt.preimage_mem_nhds (hu v))
  have hnear : (⋂ v ∈ t, V v) ∈ 𝓝 (0 : Params) :=
    (Filter.biInter_mem t.finite_toSet).mpr (fun v _ => hv v)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, ∑ v ∈ t, C v, ?_⟩
  intro w hw B
  let v : T := ⟨w, by simpa [sphere, Metric.mem_sphere] using hw⟩
  have hv' : v ∈ ⋃ i ∈ t, (Subtype.val ⁻¹' U i : Set T) := by rw [ht]; trivial
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp hv'
  calc
    _ ≤ (volume : Measure Params) (V i ∩ matrixVector w ⁻¹' B) := by
      apply measure_mono
      exact fun x hx => ⟨Set.mem_iInter₂.mp (hball hx.1) i hi, hx.2⟩
    _ ≤ (C i : ℝ≥0∞) * volume B := hC i w hwi B
    _ ≤ _ := by
      gcongr
      exact_mod_cast Finset.single_le_sum (fun k _ => zero_le) hi

/-- The coefficient cube `[-1,1]³`. -/
def matrixBox : Set Params := coefSquare ×ˢ Set.Icc (-1 : ℝ) 1

/-- The uniform law of the matrix coefficient `e` on `[-1,1]³`. -/
def matrixLaw : Measure Params := (8 : ℝ≥0∞)⁻¹ • volume.restrict matrixBox

theorem matrixBox_volume : volume matrixBox = 8 := by
  rw [Measure.volume_eq_prod, matrixBox, Measure.prod_prod, coefSquare_volume, Real.volume_Icc]
  norm_num

instance : IsProbabilityMeasure matrixLaw := ⟨by
  simp only [matrixLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    matrixBox_volume]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private theorem matrixBox_norm {e : Params} (he : e ∈ matrixBox) : ‖e‖ ≤ 1 := by
  change e.1 ∈ coefSquare ∧ e.2 ∈ Icc (-1 : ℝ) 1 at he
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun i => abs_le.mpr ⟨he.1.1 i, he.1.2 i⟩, abs_le.mpr he.2⟩

private theorem continuous_exp_op : Continuous (NormedSpace.exp : PlaneOp → PlaneOp) :=
  continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

theorem continuous_matrixVector (w : R2) : Continuous (matrixVector w) :=
  ((ContinuousLinearMap.apply ℝ R2 w).continuous.comp continuous_exp_op).comp
    traceless.continuous

/-- The law of `exp(d E(e)) w` for `e` uniform on `[-1,1]³`, including negative `d` (inverse
factors). The density bound is uniform over all nonzero input vectors. -/
theorem matrix_vector_law :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, ∀ (d : ℝ), d ≠ 0 → |d| < r → ∀ w : R2, w ≠ 0 →
      matrixLaw.map (fun e => matrixVector w (d • e)) ≤
        ((K : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)⁻¹) •
          (volume : Measure R2) := by
  have : (volume : Measure Params).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  obtain ⟨r, hr, K, hK⟩ := uniform_matrix_vector_volume
  refine ⟨r, hr, K, fun d hd hsmall w hw => ?_⟩
  let u := ‖w‖⁻¹ • w
  have hn := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
  have hw' : ‖w‖ • u = w := by simp [u, smul_smul, hn.ne']
  have hrow (e : Params) : matrixVector w e = ‖w‖ • matrixVector u e := by
    rw [← hw'] at ⊢
    change (NormedSpace.exp (traceless e)) (‖w‖ • u) = _
    rw [map_smul, hw']
    rfl
  apply Measure.le_iff.mpr
  intro B hB
  let S := Metric.ball (0 : Params) r ∩ matrixVector u ⁻¹' ((‖w‖ • ·) ⁻¹' B)
  have hm : Measurable (fun e : Params => matrixVector w (d • e)) :=
    (continuous_matrixVector w).measurable.comp (measurable_const_smul d)
  have hsub : (fun e : Params => matrixVector w (d • e)) ⁻¹' B ∩ matrixBox ⊆ (d • ·) ⁻¹' S := by
    intro e he
    have hbn := matrixBox_norm he.2
    have hnorm : ‖d • e‖ < r := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hbn).trans_lt hsmall
    exact ⟨by simpa [Metric.mem_ball] using hnorm, by
      simpa only [Set.mem_preimage, ← hrow] using he.1⟩
  have hl : matrixLaw ≤ volume.restrict matrixBox := by
    intro D
    apply mul_le_of_le_one_left' (a := (volume.restrict matrixBox) D)
    norm_num [ENNReal.inv_le_one]
  apply (Measure.map_mono hl hm B).trans
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  apply (measure_mono hsub).trans
  rw [Measure.addHaar_preimage_smul (volume : Measure Params) hd]
  have hbound := hK u hu ((‖w‖ • ·) ⁻¹' B)
  rw [Measure.addHaar_preimage_smul (volume : Measure R2) hn.ne'] at hbound
  refine (mul_le_mul_right hbound _).trans_eq ?_
  change _ = ((K : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)⁻¹) * volume B
  simp only [Params, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, abs_inv, abs_pow, abs_of_nonneg (norm_nonneg w)]
  ac_rfl

/-- The endpoint may depend on the matrix that transports the vector. A uniform conditional
bound in the translation variable combines with the marginal bound for the matrix-vector map. -/
private theorem joint_domination {T U X Y : Type*} [MeasurableSpace T] [MeasurableSpace U]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure T) (ν : Measure U) [SFinite ν]
    (mx : Measure X) (my : Measure Y) [SFinite mx] [SFinite my]
    (f : T → U → X) (v : T → Y) (hf : Measurable (fun p : T × U => f p.1 p.2))
    (hv : Measurable v)
    {c C : ℝ≥0∞} (hcond : ∀ t, ν.map (f t) ≤ c • mx) (hmarg : μ.map v ≤ C • my) :
    (μ.prod ν).map (fun p => (f p.1 p.2, v p.1)) ≤ (c * C) • mx.prod my := by
  apply Measure.le_iff.mpr
  intro B hB
  let sectionMass := fun y : Y => mx ((fun x => (x, y)) ⁻¹' B)
  have hsec : Measurable sectionMass := measurable_measure_prodMk_right hB
  have hprod : Measurable (fun p : T × U => (f p.1 p.2, v p.1)) :=
    hf.prodMk (hv.comp measurable_fst)
  rw [Measure.map_apply hprod hB, Measure.prod_apply (hprod hB)]
  calc
    _ ≤ ∫⁻ t, c * sectionMass (v t) ∂μ := by
      apply lintegral_mono
      intro t
      let A := (fun x => (x, v t)) ⁻¹' B
      have hA : MeasurableSet A := (measurable_id.prodMk measurable_const) hB
      have hft : Measurable (f t) := hf.comp (measurable_const.prodMk measurable_id)
      change ν (f t ⁻¹' A) ≤ c * mx A
      rw [← Measure.map_apply hft hA]
      exact hcond t A
    _ = c * ∫⁻ y, sectionMass y ∂μ.map v := by
      rw [lintegral_const_mul c (show Measurable (fun t => sectionMass (v t)) from hsec.comp hv),
        lintegral_map hsec hv]
    _ ≤ c * ∫⁻ y, sectionMass y ∂C • my := by
      gcongr
    _ = _ := by
      rw [lintegral_smul_measure, smul_apply, Measure.prod_apply_symm hB]
      exact (mul_assoc ..).symm

/-- Joint (endpoint, vector) bound for a factor whose endpoint map, for each frozen matrix
coefficient `e`, has law bounded by `(1/4) a⁻²` times Lebesgue measure. -/
private theorem affine_vector_density_aux {r : ℝ} {K : ℝ≥0}
    (hK : ∀ (d : ℝ), d ≠ 0 → |d| < r → ∀ w : R2, w ≠ 0 →
      matrixLaw.map (fun e => matrixVector w (d • e)) ≤
        ((K : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)⁻¹) •
          (volume : Measure R2))
    (a d : ℝ) (hd : d ≠ 0) (hsmall : |d| < r) (w : R2) (hw : w ≠ 0)
    (f : Params → R2 → R2) (hf : Measurable (fun p : Params × R2 => f p.1 p.2))
    (hcond : ∀ e, translationLaw.map (f e) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2)) :
    (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
        (f z.1 z.2, matrixVector w (d • z.1))) ≤
      (((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (a ^ 2)⁻¹) *
        ((K : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)⁻¹)) •
        (volume : Measure (R2 × R2)) := by
  rw [Measure.volume_eq_prod]
  exact joint_domination matrixLaw translationLaw volume volume f
    (fun e => matrixVector w (d • e)) hf
    ((continuous_matrixVector w).measurable.comp (measurable_const_smul d)) hcond
    (hK d hd hsmall w hw)

/-! ### `det exp(E) = ±1` for traceless `E` -/

/-- The matrix of a plane operator, as a ring homomorphism. -/
private def toMat : PlaneOp →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.toMatrixAlgEquiv' : (R2 →ₗ[ℝ] R2) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).toRingEquiv.toRingHom.comp
    ContinuousLinearMap.toLinearMapRingHom

private theorem toMat_apply (X : PlaneOp) (i j : Fin 2) : toMat X i j = X (Pi.single j 1) i := by
  simp [toMat, LinearMap.toMatrixAlgEquiv'_apply]

section MatrixNorm
open scoped Matrix.Norms.Operator

private theorem continuous_toMat : Continuous toMat := by
  let L : PlaneOp →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := toMat, map_add' := map_add toMat, map_smul' := fun c X => by
        ext i j; simp [toMat_apply] }
  exact L.continuous_of_finiteDimensional

private theorem toMat_exp (X : PlaneOp) :
    toMat (NormedSpace.exp X) = NormedSpace.exp (toMat X) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) toMat continuous_toMat X
    ((NormedSpace.expSeries_radius_eq_top ℝ PlaneOp).symm ▸ edist_lt_top _ _)
end MatrixNorm

private theorem det_toMat (X : PlaneOp) : (toMat X).det = LinearMap.det (X : R2 →ₗ[ℝ] R2) := by
  rw [← LinearMap.det_toMatrix']
  rfl

private theorem abs_det_exp_traceless_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A 1 1 = -A 0 0) :
    |(NormedSpace.exp A).det| = 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let J' : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hJJ' : J' * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, J', Matrix.mul_apply, Fin.sum_univ_two]
  have hJ : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [J, Matrix.det_fin_two]
  have hJinv : J⁻¹ = J' := Matrix.inv_eq_left_inv hJJ'
  have hconj : J * A * J⁻¹ = -Aᵀ := by
    rw [hJinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, J', Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hA]
  have h1 : (NormedSpace.exp (-Aᵀ)).det = (NormedSpace.exp A).det := by
    rw [← hconj, Matrix.exp_conj _ _ hJ, Matrix.det_conj hJ]
  have h2 : (NormedSpace.exp Aᵀ).det = (NormedSpace.exp A).det := by
    rw [Matrix.exp_transpose, Matrix.det_transpose]
  have h3 : (NormedSpace.exp (-Aᵀ)).det * (NormedSpace.exp Aᵀ).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Aᵀ)),
      neg_add_cancel, NormedSpace.exp_zero, Matrix.det_one]
  rw [h1, h2] at h3
  have h4 : |(NormedSpace.exp A).det| ^ 2 = 1 := by rw [sq_abs, sq, h3]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h4

/-- `|det exp(E(e))| = 1` for every coefficient `e`. -/
theorem abs_det_exp_traceless (e : Params) :
    |LinearMap.det ((NormedSpace.exp (traceless e) : PlaneOp) : R2 →ₗ[ℝ] R2)| = 1 := by
  rw [← det_toMat, toMat_exp]
  apply abs_det_exp_traceless_matrix
  simp [toMat_apply, traceless_apply]

/-! ### The final estimates of `lem:affine` -/

theorem matrixVector_smul (w : R2) (d : ℝ) (e : Params) :
    matrixVector w (d • e) = NormedSpace.exp (d • traceless e) w := by
  rw [matrixVector, traceless.map_smul]

private theorem continuous_exp_apply :
    Continuous (fun p : Params × R2 => NormedSpace.exp (traceless p.1) p.2) :=
  (continuous_exp_op.comp (traceless.continuous.comp continuous_fst)).clm_apply continuous_snd

private theorem smul_measure_mono {α : Type*} [MeasurableSpace α] {c c' : ℝ≥0∞} (h : c ≤ c')
    (μ : Measure α) : c • μ ≤ c' • μ := by
  intro B
  simp only [smul_apply, smul_eq_mul]
  gcongr

private theorem const_le (K : ℝ≥0) (A D W : ℝ≥0∞) :
    ((4 : ℝ≥0∞)⁻¹ * A) * ((K : ℝ≥0∞) * D * W) ≤ ((K + 1 : ℝ≥0) : ℝ≥0∞) * A * D * W := by
  calc ((4 : ℝ≥0∞)⁻¹ * A) * ((K : ℝ≥0∞) * D * W)
        = (4 : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * A * D * W) := by ring
    _ ≤ 1 * (((K + 1 : ℝ≥0) : ℝ≥0∞) * A * D * W) := by
        gcongr
        · exact ENNReal.inv_le_one.mpr (by norm_num)
        · exact_mod_cast le_self_add
    _ = _ := one_mul _

/-- **`lem:affine` (1) for the random factor with `E` frozen**, forward direction:
the law of `exp(d E(e)) u + a b`, `b` uniform on `[-1,1]²`, is `≤ (1/4) a⁻² • volume`. -/
theorem point_density_exp_forward (d : ℝ) (e : Params) (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (fun b => NormedSpace.exp (d • traceless e) u + a • b) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) :=
  affEndpoint_law_le true LinearMap.id (by simp) (NormedSpace.exp (d • traceless e) u) ha

/-- **`lem:affine` (3), point part, with `E` frozen**: the law of `exp(-d E(e)) (u - a b)`,
`b` uniform on `[-1,1]²`, is `≤ (1/4) a⁻² • volume`. -/
theorem point_density_exp_inverse (d : ℝ) (e : Params) (u : R2) {a : ℝ} (ha : 0 < a) :
    translationLaw.map (fun b => NormedSpace.exp ((-d) • traceless e) (u - a • b)) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) := by
  have hdet : |LinearMap.det ((NormedSpace.exp ((-d) • traceless e) : PlaneOp) : R2 →ₗ[ℝ] R2)| = 1 := by
    rw [← traceless.map_smul]; exact abs_det_exp_traceless _
  exact affEndpoint_law_le false _ hdet u ha

/-- **`lem:affine` (2), point-and-vector density, forward factor.** There are `C > 0` and
`d₀ > 0` such that for `0 < |d| ≤ d₀`, `a > 0`, any `u` and any `w ≠ 0`, the joint law of
`(exp(d E(e)) u + a b, exp(d E(e)) w)` with `(e, b)` uniform on `[-1,1]³ × [-1,1]²` is at most
`C a⁻² |d|⁻³ ‖w‖⁻²` times Lebesgue measure on `R2 × R2` (`‖w‖` the sup norm). -/
theorem affine_vector_density_forward :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ u w : R2, w ≠ 0 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp (d • traceless z.1) u + a • z.2,
            NormedSpace.exp (d • traceless z.1) w)) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹ *
          ENNReal.ofReal (‖w‖ ^ 2)⁻¹) • (volume : Measure (R2 × R2)) := by
  obtain ⟨r, hr, K, hK⟩ := matrix_vector_law
  refine ⟨K + 1, by positivity, r / 2, by positivity, fun a d ha hd hd₀ u w hw => ?_⟩
  have hd' : d ≠ 0 := abs_pos.mp hd
  have hsmall : |d| < r := by linarith
  have hf : Measurable (fun p : Params × R2 => NormedSpace.exp (d • traceless p.1) u + a • p.2) :=
    (((continuous_exp_op.comp ((traceless.continuous.comp continuous_fst).const_smul d)).clm_apply
      continuous_const).add (continuous_snd.const_smul a)).measurable
  have h := affine_vector_density_aux hK a d hd' hsmall w hw
    (fun e b => NormedSpace.exp (d • traceless e) u + a • b) hf
    (fun e => point_density_exp_forward d e u ha)
  have hfun : (fun z : Params × R2 => (NormedSpace.exp (d • traceless z.1) u + a • z.2,
      NormedSpace.exp (d • traceless z.1) w)) =
      fun z => (NormedSpace.exp (d • traceless z.1) u + a • z.2, matrixVector w (d • z.1)) := by
    funext z
    rw [matrixVector_smul]
  rw [hfun]
  exact h.trans (smul_measure_mono (const_le K _ _ _) _)

/-- **`lem:affine` (3), point-and-vector density, inverse factor** `u ↦ exp(-d E(e)) (u - a b)`:
the same bound as `affine_vector_density_forward`. -/
theorem affine_vector_density_inverse :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ u w : R2, w ≠ 0 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
            NormedSpace.exp ((-d) • traceless z.1) w)) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹ *
          ENNReal.ofReal (‖w‖ ^ 2)⁻¹) • (volume : Measure (R2 × R2)) := by
  obtain ⟨r, hr, K, hK⟩ := matrix_vector_law
  refine ⟨K + 1, by positivity, r / 2, by positivity, fun a d ha hd hd₀ u w hw => ?_⟩
  have hd' : -d ≠ 0 := neg_ne_zero.mpr (abs_pos.mp hd)
  have hsmall : |-d| < r := by rw [abs_neg]; linarith
  have hf : Measurable
      (fun p : Params × R2 => NormedSpace.exp ((-d) • traceless p.1) (u - a • p.2)) :=
    ((continuous_exp_op.comp ((traceless.continuous.comp continuous_fst).const_smul (-d))).clm_apply
      (continuous_const.sub (continuous_snd.const_smul a))).measurable
  have h := affine_vector_density_aux hK a (-d) hd' hsmall w hw
    (fun e b => NormedSpace.exp ((-d) • traceless e) (u - a • b)) hf
    (fun e => point_density_exp_inverse d e u ha)
  have hfun : (fun z : Params × R2 => (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
      NormedSpace.exp ((-d) • traceless z.1) w)) =
      fun z => (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
        matrixVector w ((-d) • z.1)) := by
    funext z
    rw [matrixVector_smul]
  rw [hfun, ← abs_neg d]
  exact h.trans (smul_measure_mono (const_le K _ _ _) _)

/-! ### Euclidean form of the vector bound

The paper's `‖w‖` is the Euclidean length `euclNorm w` (flat metric). Since
`euclNorm w ≤ √2 ‖w‖`, the sup-norm bounds above give the same bounds with `euclNorm`,
at the cost of a factor `2` in the constant. -/

private theorem ofReal_inv_normSq_le (w : R2) (hw : w ≠ 0) :
    ENNReal.ofReal (‖w‖ ^ 2)⁻¹ ≤ 2 * ENNReal.ofReal (euclNorm w ^ 2)⁻¹ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have he0 : 0 < euclNorm w := hn.trans_le (norm_le_euclNorm w)
  have he : euclNorm w ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    have h := euclNorm_le_sqrt_two_mul_norm w
    calc euclNorm w ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by gcongr
      _ = 2 * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hreal : (‖w‖ ^ 2)⁻¹ ≤ 2 * (euclNorm w ^ 2)⁻¹ := by
    calc (‖w‖ ^ 2)⁻¹ = 2 * (2 * ‖w‖ ^ 2)⁻¹ := by field_simp
      _ ≤ 2 * (euclNorm w ^ 2)⁻¹ := by gcongr
  calc ENNReal.ofReal (‖w‖ ^ 2)⁻¹ ≤ ENNReal.ofReal (2 * (euclNorm w ^ 2)⁻¹) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ENNReal.ofReal (euclNorm w ^ 2)⁻¹ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private theorem const_euclid {C : ℝ≥0} (A D : ℝ≥0∞) (w : R2) (hw : w ≠ 0) :
    (C : ℝ≥0∞) * A * D * ENNReal.ofReal (‖w‖ ^ 2)⁻¹ ≤
      ((2 * C : ℝ≥0) : ℝ≥0∞) * A * D * ENNReal.ofReal (euclNorm w ^ 2)⁻¹ := by
  calc (C : ℝ≥0∞) * A * D * ENNReal.ofReal (‖w‖ ^ 2)⁻¹
        ≤ (C : ℝ≥0∞) * A * D * (2 * ENNReal.ofReal (euclNorm w ^ 2)⁻¹) := by
          gcongr; exact ofReal_inv_normSq_le w hw
    _ = _ := by push_cast; ring

/-- `affine_vector_density_forward` with the Euclidean length `euclNorm w` of the input
vector, as in the paper. -/
theorem affine_vector_density_forward_euclid :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ u w : R2, w ≠ 0 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp (d • traceless z.1) u + a • z.2,
            NormedSpace.exp (d • traceless z.1) w)) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹ *
          ENNReal.ofReal (euclNorm w ^ 2)⁻¹) • (volume : Measure (R2 × R2)) := by
  obtain ⟨C, hC, d₀, hd₀, H⟩ := affine_vector_density_forward
  refine ⟨2 * C, by positivity, d₀, hd₀, fun a d ha hd hdd u w hw => ?_⟩
  exact (H a d ha hd hdd u w hw).trans (smul_measure_mono (const_euclid _ _ w hw) _)

/-- `affine_vector_density_inverse` with the Euclidean length `euclNorm w` of the input
vector, as in the paper. -/
theorem affine_vector_density_inverse_euclid :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ u w : R2, w ≠ 0 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
            NormedSpace.exp ((-d) • traceless z.1) w)) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹ *
          ENNReal.ofReal (euclNorm w ^ 2)⁻¹) • (volume : Measure (R2 × R2)) := by
  obtain ⟨C, hC, d₀, hd₀, H⟩ := affine_vector_density_inverse
  refine ⟨2 * C, by positivity, d₀, hd₀, fun a d ha hd hdd u w hw => ?_⟩
  exact (H a d ha hd hdd u w hw).trans (smul_measure_mono (const_euclid _ _ w hw) _)

/-! ### Fixed suffixes and the pivot chart (ported from `AffineFactors.lean`) -/

/-- A restriction of a law with density `≤ c` against `μ`, pushed forward by a map
carrying `μ` to `ν`, has density `≤ c` against `ν`. This is how a fixed conservative suffix
preserves the bounds of `lem:affine`. -/
theorem law_after_suffix {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {law : Measure X} {c : ℝ≥0∞} (h : law ≤ c • μ)
    (V : X → Y) (hV : MeasurePreserving V μ ν) (D : Set X) :
    (law.restrict D).map V ≤ c • ν :=
  (Measure.map_mono (Measure.restrict_le_self.trans h) hV.measurable).trans_eq (by
    rw [Measure.map_smul _ hV.measurable.aemeasurable, hV.map_eq])

/-- Port of `endpoint_after_suffix`: the point bound survives restriction and a fixed
area-preserving suffix. -/
theorem endpoint_after_suffix {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (V : R2 → Y)
    (hV : MeasurePreserving V volume ν) (forward : Bool) (M : R2 →ₗ[ℝ] R2)
    (hM : |LinearMap.det M| = 1) (u : R2) {a : ℝ} (ha : 0 < a) (D : Set R2) :
    ((translationLaw.map (affEndpoint forward M u a)).restrict D).map V ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • ν :=
  law_after_suffix (affEndpoint_law_le forward M hM u ha) V hV D

/-- Port of `preserving_fiber_volume`: a volume-preserving base map together with
volume-preserving fibre maps (varying measurably with the base point) preserves the product
volume. -/
theorem preserving_fiber_volume {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} (fiberVol : Measure W) [SFinite fiberVol]
    {f : X → Y} (hf : MeasurePreserving f μ ν) (D : X → W → W)
    (hD : Measurable (fun z : X × W => D z.1 z.2))
    (hd : ∀ x, MeasurePreserving (D x) fiberVol fiberVol) :
    MeasurePreserving (fun z : X × W => (f z.1, D z.1 z.2)) (μ.prod fiberVol) (ν.prod fiberVol) := by
  have hm : Measurable (fun z : X × W => (f z.1, D z.1 z.2)) :=
    (hf.measurable.comp measurable_fst).prodMk hD
  refine ⟨hm, Measure.ext (fun B hB => ?_)⟩
  rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), Measure.prod_apply hB]
  apply Eq.trans _ (hf.lintegral_comp (measurable_measure_prodMk_left hB))
  apply lintegral_congr
  intro x
  change fiberVol (D x ⁻¹' (Prod.mk (f x) ⁻¹' B)) = fiberVol (Prod.mk (f x) ⁻¹' B)
  exact (hd x).measure_preimage (s := Prod.mk (f x) ⁻¹' B)
    (((measurable_const.prodMk measurable_id) hB).nullMeasurableSet)

/-- The Haar density in a determinant-one pivot chart: `d(column) d(free entry) / |pivot|`. -/
def pivotMeasure (i : Fin 2) : Measure (R2 × ℝ) :=
  ((volume : Measure R2).prod (volume : Measure ℝ)).withDensity
    (fun z => ENNReal.ofReal |z.1 i|⁻¹)

/-- Port of `pivot_column_density`: on a chart piece with pivot at least `c` in absolute value
and free entry in `[-R, R]`, the column marginal of the pivot-chart Haar measure is at most
`2R/c` times planar Lebesgue measure. -/
theorem pivot_column_density (i : Fin 2) (D : Set (R2 × ℝ)) (hD : MeasurableSet D)
    {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (hpiv : ∀ z ∈ D, c ≤ |z.1 i| ∧ |z.2| ≤ R) :
    ((pivotMeasure i).restrict D).map Prod.fst ≤
      ENNReal.ofReal (2 * R / c) • (volume : Measure R2) := by
  let m₀ := (volume : Measure R2).prod (volume : Measure ℝ)
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
    pivotMeasure, withDensity_apply _ ((measurable_fst hB).inter hD)]
  have hbox : (Prod.fst ⁻¹' B ∩ D) ⊆ B ×ˢ Set.Icc (-R) R :=
    fun z hz => ⟨hz.1, abs_le.mp (hpiv z hz.2).2⟩
  calc
    _ ≤ ∫⁻ _ in Prod.fst ⁻¹' B ∩ D, ENNReal.ofReal c⁻¹ ∂m₀ := by
      apply setLIntegral_mono measurable_const
      intro z hz
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc (hpiv z hz.2).1)
    _ = ENNReal.ofReal c⁻¹ * m₀ (Prod.fst ⁻¹' B ∩ D) := by simp
    _ ≤ ENNReal.ofReal c⁻¹ * m₀ (B ×ˢ Set.Icc (-R) R) := by gcongr
    _ = _ := by
      rw [show m₀ (B ×ˢ Set.Icc (-R) R) = _ from Measure.prod_prod _ _, Real.volume_Icc,
        show R - -R = 2 * R by ring, smul_apply, smul_eq_mul, div_eq_mul_inv,
        ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * R)]
      ac_rfl

end TorusEoA

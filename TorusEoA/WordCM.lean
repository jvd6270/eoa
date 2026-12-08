import TorusEoA.BundleEquiv
import TorusEoA.EntropyAdd

/-!
# Words as conservative maps

Conservative maps compose, and the lifted map of a composite is the composite of the lifted
maps. So the lifted word map `Ŵ = wordComp f̂ ĝ w` on the direction bundle is the lifted map
of the conservative map `F.wordCM w`, and `Ŵ⁻¹` is the lifted map of `(F.wordCM w).inv`. The
counting step of `lem:entropy` (L364–375) uses this description of `Ŵ⁻¹`.
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativeMap

/-- The identity as a conservative map. -/
def id : ConservativeMap where
  toFun := _root_.id
  invFun := _root_.id
  contDiff_toFun := contDiff_id
  contDiff_invFun := contDiff_id
  left_inv _ := rfl
  right_inv _ := rfl
  A := 1
  B := 1
  toFun_add_lat x n := by simp
  invFun_add_lat y n := by simp
  abs_det x := by
    simp [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- `g ∘ f` as a conservative map. -/
def comp (g f : ConservativeMap) : ConservativeMap where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  contDiff_toFun := g.contDiff_toFun.comp f.contDiff_toFun
  contDiff_invFun := f.contDiff_invFun.comp g.contDiff_invFun
  left_inv x := by simp [g.left_inv, f.left_inv]
  right_inv y := by simp [g.right_inv, f.right_inv]
  A := g.A * f.A
  B := f.B * g.B
  toFun_add_lat x n := by
    simp only [Function.comp_apply, f.toFun_add_lat, g.toFun_add_lat, Matrix.mulVec_mulVec]
  invFun_add_lat y n := by
    simp only [Function.comp_apply, g.invFun_add_lat, f.invFun_add_lat, Matrix.mulVec_mulVec]
  abs_det x := by
    have hg : DifferentiableAt ℝ g.toFun (f.toFun x) :=
      (g.contDiff_toFun.differentiable (by norm_num)) _
    have hf : DifferentiableAt ℝ f.toFun x := (f.contDiff_toFun.differentiable (by norm_num)) _
    rw [fderiv_comp x hg hf]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have h1 := g.abs_det (f.toFun x)
    have h2 := f.abs_det x
    simp only [ContinuousLinearMap.det] at h1 h2
    rw [h1, h2, one_mul]

lemma bundleMap_comp (g f : ConservativeMap) :
    (g.comp f).bundleMap = g.bundleMap ∘ f.bundleMap := by
  funext z
  obtain ⟨q, d⟩ := z
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hDf : fderiv ℝ f.toFun x d ≠ 0 :=
      apply_ne_zero_of_abs_det _ (f.abs_det x) (Dir.ne_zero d)
    have hg : DifferentiableAt ℝ g.toFun (f.toFun x) :=
      (g.contDiff_toFun.differentiable (by norm_num)) _
    have hf : DifferentiableAt ℝ f.toFun x := (f.contDiff_toFun.differentiable (by norm_num)) _
    have hDgf : fderiv ℝ g.toFun (f.toFun x) (fderiv ℝ f.toFun x d) ≠ 0 :=
      apply_ne_zero_of_abs_det _ (g.abs_det _) hDf
    have hpos : 0 < ‖fderiv ℝ f.toFun x d‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hDf)
    refine Prod.ext rfl (Subtype.ext ?_)
    show ‖fderiv ℝ (g.toFun ∘ f.toFun) x d‖⁻¹ • fderiv ℝ (g.toFun ∘ f.toFun) x d =
      ‖fderiv ℝ g.toFun (f.toFun x) (‖fderiv ℝ f.toFun x d‖⁻¹ • fderiv ℝ f.toFun x d)‖⁻¹ •
        fderiv ℝ g.toFun (f.toFun x) (‖fderiv ℝ f.toFun x d‖⁻¹ • fderiv ℝ f.toFun x d)
    rw [fderiv_comp x hg hf, ContinuousLinearMap.comp_apply, map_smul, norm_smul, norm_inv,
      norm_norm, smul_smul]
    congr 1
    have h1 : ‖fderiv ℝ f.toFun x d‖ ≠ 0 := norm_ne_zero_iff.mpr hDf
    have h2 : ‖fderiv ℝ g.toFun (f.toFun x) (fderiv ℝ f.toFun x d)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr hDgf
    field_simp

lemma bundleMap_id : ConservativeMap.id.bundleMap = _root_.id := by
  funext z
  obtain ⟨q, d⟩ := z
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    refine Prod.ext rfl (Subtype.ext ?_)
    show ‖fderiv ℝ _root_.id x d‖⁻¹ • fderiv ℝ _root_.id x d = d
    have hd1 : ‖(d : R2)‖ = 1 := by simp
    rw [fderiv_id, ContinuousLinearMap.id_apply, hd1, inv_one, one_smul]

end ConservativeMap

namespace ConservativePair

variable (F : ConservativePair)

/-- The word map as a conservative map (first letter applied first). -/
def wordCM : List Bool → ConservativeMap
  | [] => ConservativeMap.id
  | b :: w => (wordCM w).comp (F.sel b)

/-- The lifted map of `F.wordCM w` is the lifted word map `Ŵ`. -/
theorem bundleMap_wordCM (w : List Bool) :
    (F.wordCM w).bundleMap = wordComp F.1.bundleMap F.2.bundleMap w := by
  induction w with
  | nil => exact ConservativeMap.bundleMap_id
  | cons b w ih =>
    rw [wordCM, ConservativeMap.bundleMap_comp, ih, wordComp]
    cases b <;> rfl

/-- `Ŵ⁻¹` is the lifted map of the inverse of the word. -/
theorem wordComp_inv (w : List Bool) (z : Bundle) :
    wordComp F.1.bundleMap F.2.bundleMap w ((F.wordCM w).inv.bundleMap z) = z := by
  rw [← bundleMap_wordCM]
  exact (F.wordCM w).bundleMap_inv_bundleMap z

theorem inv_wordComp (w : List Bool) (z : Bundle) :
    (F.wordCM w).inv.bundleMap (wordComp F.1.bundleMap F.2.bundleMap w z) = z := by
  rw [← bundleMap_wordCM]
  exact (F.wordCM w).inv_bundleMap_bundleMap z

end ConservativePair

end TorusEoA

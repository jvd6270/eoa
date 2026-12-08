import TorusEoA.Bundle

/-!
# The lifted generators are measurable bijections of the bundle

The inverse of a conservative map is conservative. Its lifted map inverts `ĥ` on the
direction bundle, so `ĥ` is a homeomorphism and in particular a measurable equivalence. This
is the invertibility used for the density formula `r_h(z) r_W(ĥ⁻¹ z)` in `eq:add` (L344).
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativeMap

variable (h : ConservativeMap)

lemma fderiv_inv_comp (x : R2) :
    (fderiv ℝ h.invFun (h.toFun x)).comp (fderiv ℝ h.toFun x) = ContinuousLinearMap.id ℝ R2 := by
  have hcomp : h.invFun ∘ h.toFun = id := funext h.left_inv
  have hd1 : DifferentiableAt ℝ h.invFun (h.toFun x) :=
    (h.contDiff_invFun.differentiable (by norm_num)) _
  have hd2 : DifferentiableAt ℝ h.toFun x := (h.contDiff_toFun.differentiable (by norm_num)) _
  rw [← fderiv_comp x hd1 hd2, hcomp, fderiv_id]

lemma abs_det_fderiv_inv (y : R2) : |(fderiv ℝ h.invFun y).det| = 1 := by
  have hy := h.right_inv y
  set x := h.invFun y
  have key := congrArg ContinuousLinearMap.det (h.fderiv_inv_comp x)
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at key
  have hdet := h.abs_det x
  simp only [ContinuousLinearMap.det] at hdet ⊢
  rw [hy] at key
  have h2 := congrArg (fun t : ℝ => |t|) key
  simp only [abs_mul, abs_one, hdet, mul_one] at h2
  exact h2

/-- The inverse of a conservative map. -/
def inv : ConservativeMap where
  toFun := h.invFun
  invFun := h.toFun
  contDiff_toFun := h.contDiff_invFun
  contDiff_invFun := h.contDiff_toFun
  left_inv := h.right_inv
  right_inv := h.left_inv
  A := h.B
  B := h.A
  toFun_add_lat := h.invFun_add_lat
  invFun_add_lat := h.toFun_add_lat
  abs_det := h.abs_det_fderiv_inv

lemma inv_bundleMap_bundleMap (z : Bundle) : h.inv.bundleMap (h.bundleMap z) = z := by
  obtain ⟨q, d⟩ := z
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hD : fderiv ℝ h.toFun x d ≠ 0 :=
      apply_ne_zero_of_abs_det _ (h.abs_det x) (Dir.ne_zero d)
    have hn : 0 < ‖fderiv ℝ h.toFun x d‖ := norm_pos_iff.mpr hD
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show tproj (h.invFun (h.toFun x)) = tproj x
      rw [h.left_inv]
    · show ‖fderiv ℝ h.invFun (h.toFun x) (‖fderiv ℝ h.toFun x d‖⁻¹ • fderiv ℝ h.toFun x d)‖⁻¹ •
          fderiv ℝ h.invFun (h.toFun x) (‖fderiv ℝ h.toFun x d‖⁻¹ • fderiv ℝ h.toFun x d) = d
      have hid : fderiv ℝ h.invFun (h.toFun x) (fderiv ℝ h.toFun x d) = d := by
        have := congrArg (fun L : R2 →L[ℝ] R2 => L d) (h.fderiv_inv_comp x)
        simpa using this
      have hd1 : ‖(d : R2)‖ = 1 := by simp
      rw [map_smul, hid, norm_smul, norm_inv, norm_norm, hd1, mul_one, inv_inv, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul]

lemma inv_inv' : h.inv.inv = h := rfl

lemma bundleMap_inv_bundleMap (z : Bundle) : h.bundleMap (h.inv.bundleMap z) = z :=
  h.inv.inv_bundleMap_bundleMap z

/-- `ĥ` as a measurable equivalence of the direction bundle. -/
noncomputable def bundleEquiv : Bundle ≃ᵐ Bundle where
  toFun := h.bundleMap
  invFun := h.inv.bundleMap
  left_inv := h.inv_bundleMap_bundleMap
  right_inv := h.bundleMap_inv_bundleMap
  measurable_toFun := h.continuous_bundleMap.measurable
  measurable_invFun := h.inv.continuous_bundleMap.measurable

@[simp] lemma coe_bundleEquiv : (h.bundleEquiv : Bundle → Bundle) = h.bundleMap := rfl

end ConservativeMap

end TorusEoA

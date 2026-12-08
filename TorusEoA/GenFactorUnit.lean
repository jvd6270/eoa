import TorusEoA.GenFactorBound
import TorusEoA.UnitFamily

/-!
# Generating-function factors, part 6: the instance `genFamily : UnitFamily`

The unit-scale factor built from generating functions (`GenFactor.lean` to
`GenFactorBound.lean`), with no flows and no ODEs, satisfies the interface `UnitFamily`. The
constant of the affine core is `c = 1/(10 dG)`, so `c |d| ≤ 1/10` means `|d| ≤ dG`.
-/

open Set

namespace TorusEoA

namespace GenFactor

theorem continuous_clampParam_gen : Continuous clampParam :=
  continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

theorem abs_le_dG_of {d : ℝ} (hd : 1 / (10 * dG) * |d| ≤ 1 / 10) : |d| ≤ dG := by
  have h := dG_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hd
  linarith

end GenFactor

open GenFactor in
/-- **The unit-scale factor from generating functions** (no flow assumptions). -/
noncomputable def genFamily : UnitFamily where
  K := genK
  Kinv := genKinv
  smooth := contDiff_genK
  smooth_inv := contDiff_genKinv
  left_inv := genKinv_genK
  right_inv := genK_genKinv
  eq_self := fun d θ _ hv => genK_eq_self d θ hv
  zero := genK_zero
  det := det_fderiv_genK
  c := 1 / (10 * dG)
  c_nonneg := by have := dG_pos; positivity
  core := fun d _ hθ hd _ hv => genK_core d hθ (abs_le_dG_of hd) hv
  bound := fun k => by
    obtain ⟨A, hA, H⟩ := genK_bound k
    exact ⟨A, dG, hA, dG_pos, H⟩
  continuous := fun d => continuous_genK_param continuous_clampParam_gen d
  continuous_inv := fun d => continuous_genKinv_param continuous_clampParam_gen d

end TorusEoA

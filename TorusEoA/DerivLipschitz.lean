import TorusEoA.Bundle

/-!
# Derivatives of conservative maps are Lipschitz on the torus

For a `C²` conservative map `h`, the derivative `y ↦ D_y h` is Lipschitz for the torus distance.
The counting step of `lem:entropy` uses this as "`(z, ℓ') ↦ D_z W⁻¹ ℓ'` is Lipschitz in `z`
with some constant `C_l` … by `C²` regularity" (L369–370).
-/

open MeasureTheory

namespace TorusEoA

/-- Every point of the torus at distance `r` from `tproj x` has a representative at distance
exactly `r` from `x`. -/
lemma exists_rep_dist_eq (x x' : R2) :
    ∃ n : Fin 2 → ℤ, dist x (x' + lat n) = dist (tproj x) (tproj x') := by
  have hne : (lattice : Set R2).Nonempty := ⟨0, lattice.zero_mem⟩
  obtain ⟨z, hz, hdist⟩ :=
    IsClosed.exists_infDist_eq_dist lattice_isClosed hne (x - x')
  obtain ⟨n, rfl⟩ := (mem_lattice_iff z).1 hz
  refine ⟨n, ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk, hdist,
    dist_eq_norm]
  congr 1
  abel

namespace ConservativeMap

variable (h : ConservativeMap)

lemma fderiv_fderiv_add_lat (x : R2) (n : Fin 2 → ℤ) :
    fderiv ℝ (fderiv ℝ h.toFun) (x + lat n) = fderiv ℝ (fderiv ℝ h.toFun) x := by
  have hper : (fun y => fderiv ℝ h.toFun (y + lat n)) = fderiv ℝ h.toFun :=
    funext fun y => h.toLift.fderiv_add_lat y n
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ h.toFun) (x := x) (lat n)
  rw [hper] at this
  exact this.symm

lemma continuous_fderiv_fderiv : Continuous (fderiv ℝ (fderiv ℝ h.toFun)) := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ h.toFun) :=
    h.contDiff_toFun.fderiv_right (m := 1) (by norm_num)
  exact h2.continuous_fderiv (by norm_num)

lemma exists_bound_fderiv_fderiv : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ h.toFun) x‖ ≤ κ := by
  obtain ⟨κ, hκ⟩ := (isCompact_Icc (a := (0 : R2)) (b := 1)).exists_bound_of_continuousOn
    (Continuous.norm (E := R2 →L[ℝ] R2 →L[ℝ] R2) h.continuous_fderiv_fderiv).continuousOn
  refine ⟨max κ 0, le_max_right _ _, fun x => ?_⟩
  have hmem := sub_floorVec_mem x
  have hx : x = (x - lat (floorVec x)) + lat (floorVec x) := by abel
  rw [hx, h.fderiv_fderiv_add_lat]
  have := hκ _ hmem
  simp only [norm_norm] at this
  exact this.trans (le_max_left _ _)

/-- **`D h` is Lipschitz on the torus.** -/
theorem exists_lipschitz_derT : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ y y' : Torus,
    ‖h.derT y - h.derT y'‖ ≤ κ * dist y y' := by
  obtain ⟨κ, hκ0, hκ⟩ := h.exists_bound_fderiv_fderiv
  refine ⟨κ, hκ0, fun y y' => ?_⟩
  induction y using QuotientAddGroup.induction_on with
  | H x =>
  induction y' using QuotientAddGroup.induction_on with
  | H x' =>
    obtain ⟨n, hn⟩ := exists_rep_dist_eq x x'
    have hdiff : Differentiable ℝ (fderiv ℝ h.toFun) :=
      (h.contDiff_toFun.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hmv := (convex_univ : Convex ℝ (Set.univ : Set R2)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ h.toFun) (fun z _ => hdiff z) (fun z _ => hκ z) (Set.mem_univ (x' + lat n))
      (Set.mem_univ x)
    show ‖fderiv ℝ h.toFun x - fderiv ℝ h.toFun x'‖ ≤ κ * dist (tproj x) (tproj x')
    have hp : fderiv ℝ h.toFun (x' + lat n) = fderiv ℝ h.toFun x' := h.toLift.fderiv_add_lat x' n
    rw [← hn, ← hp, dist_eq_norm]
    exact hmv
end ConservativeMap

end TorusEoA

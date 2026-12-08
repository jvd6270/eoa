import TorusEoA.KingmanFinal
import TorusEoA.FactorSmooth

/-!
# The flow-based unit-scale family, and the flow-based target theorems

The unit-scale factor `K̂ = Khat hE4` of `Factor.lean` is built from Hamiltonian flows, using the
flow theorems E4 (`FlowStatement`, `Flow.lean`) and E4∞ (`FlowSmoothStatement`,
`FlowSmooth.lean`). It is an instance of the interface `UnitFamily` (`UnitFamily.lean`):

* `flowFamily hE4 hS : UnitFamily`, from `Khat_core` (with `c := hamC`), `Khat_eq_self`,
  `Khat_zero`, `det_fderiv_Khat`, `contDiff_infty_Khat`, `contDiff_infty_KhatInv`,
  `norm_iteratedFDeriv_Khat_sub_le`, `norm_iteratedFDeriv_KhatInv_sub_le` (with
  `d₀ := 1/(hamCk k + 1)` and `A := khatCk hS k · hamCk k`), `continuous_Khat_param` and
  `continuous_KhatInv_param`.
* `target_C2 hE4 hS : TargetStatement` and `target_Cr hE4 hS : TargetStatementAllClasses`: the
  target theorems of `KingmanFinal.lean` (`target_C2_of`, `target_Cr_of`) at `flowFamily hE4 hS`.

This file also keeps the flow-specific auxiliary bounds and continuity lemmas for `K̂` and `K̂⁻¹`
(formerly in `FactorBounds.lean`).
-/

open Set Filter Topology
open scoped ContDiff

namespace TorusEoA

/-! ### Unit-scale bounds for the inverse `K̂⁻¹` -/

section UnitInverse

variable {hE4 : FlowStatement}

theorem hamFlow_bounds (w : Fin 5 → ℝ) (hw : hamC * ‖w‖ ≤ 1) {t : ℝ} (ht : |t| = 1) (x : R2) :
    ‖fderiv ℝ (hamFlow hE4 w t) x - ContinuousLinearMap.id ℝ R2‖ ≤ 3 * (hamC * ‖w‖) ∧
      ‖fderiv ℝ (hamFlow hE4 w t) x‖ ≤ 4 ∧
      ‖fderiv ℝ (fderiv ℝ (hamFlow hE4 w t)) x‖ ≤ 9 * (hamC * ‖w‖) := by
  set M := hamC * ‖w‖ with hM
  have hM0 : 0 ≤ M := mul_nonneg hamC_nonneg (norm_nonneg w)
  obtain ⟨h1, h2⟩ := (hamFlow_spec (hE4 := hE4) w).2.2.2 M M (norm_fderiv_hamX_le w)
    (norm_fderiv_fderiv_hamX_le w) t x
  simp only [ht, one_mul, mul_one] at h1 h2
  have he1 : Real.exp M ≤ 3 := (Real.exp_le_exp.2 hw).trans Real.exp_one_lt_three.le
  have he2 : Real.exp (2 * M) ≤ 9 := by
    rw [show 2 * M = M + M by ring, Real.exp_add]
    nlinarith [Real.exp_pos M]
  have hA : ‖fderiv ℝ (hamFlow hE4 w t) x - ContinuousLinearMap.id ℝ R2‖ ≤ 3 * M := by
    refine h1.trans ?_; nlinarith
  refine ⟨hA, ?_, h2.trans (by nlinarith)⟩
  calc ‖fderiv ℝ (hamFlow hE4 w t) x‖
      = ‖(fderiv ℝ (hamFlow hE4 w t) x - ContinuousLinearMap.id ℝ R2) +
          ContinuousLinearMap.id ℝ R2‖ := by rw [sub_add_cancel]
    _ ≤ 3 * M + 1 := (norm_add_le _ _).trans (add_le_add hA ContinuousLinearMap.norm_id_le)
    _ ≤ 4 := by linarith

theorem norm_KhatInv_sub_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1)
    (v : R2) : ‖KhatInv hE4 d θ v - v‖ ≤ 2 * (hamC * |d|) := by
  have h := norm_Khat_sub_le (hE4 := hE4) d hθ (KhatInv hE4 d θ v)
  rw [Khat_KhatInv, norm_sub_rev] at h
  exact h

theorem norm_fderiv_KhatInv_sub_id_le (d : ℝ) {θ : FactorParam}
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : hamC * |d| ≤ 1) (v : R2) :
    ‖fderiv ℝ (KhatInv hE4 d θ) v - ContinuousLinearMap.id ℝ R2‖ ≤ 15 * (hamC * |d|) := by
  have hwE : hamC * ‖d • ePart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_ePart_le d hθ) hamC_nonneg
  have hwB : hamC * ‖d • bPart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_bPart_le d hθ) hamC_nonneg
  have ht : |(-1 : ℝ)| = 1 := by norm_num
  obtain ⟨hB1, hB2, -⟩ := hamFlow_bounds (hE4 := hE4) (d • bPart θ) (hwB.trans hd) ht v
  obtain ⟨hE1, hE2, -⟩ := hamFlow_bounds (hE4 := hE4) (d • ePart θ) (hwE.trans hd) ht
    (hamFlow hE4 (d • bPart θ) (-1) v)
  have hdB := (contDiff_hamFlow (hE4 := hE4) (d • bPart θ) (-1)).differentiable (by norm_num) v
  have hdE := (contDiff_hamFlow (hE4 := hE4) (d • ePart θ) (-1)).differentiable (by norm_num)
    (hamFlow hE4 (d • bPart θ) (-1) v)
  rw [KhatInv, fderiv_comp v hdE hdB]
  set P := fderiv ℝ (hamFlow hE4 (d • ePart θ) (-1)) (hamFlow hE4 (d • bPart θ) (-1) v)
  set Q := fderiv ℝ (hamFlow hE4 (d • bPart θ) (-1)) v
  have : P.comp Q - ContinuousLinearMap.id ℝ R2 =
      (P - ContinuousLinearMap.id ℝ R2).comp Q + (Q - ContinuousLinearMap.id ℝ R2) := by
    ext x i; simp
  rw [this]
  have hM0 : 0 ≤ hamC * |d| := mul_nonneg hamC_nonneg (abs_nonneg d)
  calc _ ≤ ‖P - ContinuousLinearMap.id ℝ R2‖ * ‖Q‖ + ‖Q - ContinuousLinearMap.id ℝ R2‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl)
    _ ≤ 3 * (hamC * |d|) * 4 + 3 * (hamC * |d|) := by
        gcongr
        · exact hE1.trans (by linarith)
        · exact hB1.trans (by linarith)
    _ = 15 * (hamC * |d|) := by ring

theorem norm_fderiv_fderiv_KhatInv_le (d : ℝ) {θ : FactorParam}
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : hamC * |d| ≤ 1) (v : R2) :
    ‖fderiv ℝ (fderiv ℝ (KhatInv hE4 d θ)) v‖ ≤ 180 * (hamC * |d|) := by
  have hwE : hamC * ‖d • ePart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_ePart_le d hθ) hamC_nonneg
  have hwB : hamC * ‖d • bPart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_bPart_le d hθ) hamC_nonneg
  have ht : |(-1 : ℝ)| = 1 := by norm_num
  have hE := fun x => hamFlow_bounds (hE4 := hE4) (d • ePart θ) (hwE.trans hd) ht x
  have hB := fun x => hamFlow_bounds (hE4 := hE4) (d • bPart θ) (hwB.trans hd) ht x
  have h := norm_fderiv_fderiv_comp_le_of_bound
    (contDiff_hamFlow (hE4 := hE4) (d • ePart θ) (-1))
    (contDiff_hamFlow (hE4 := hE4) (d • bPart θ) (-1)) (Au := 4) (Av := 4)
    (Bu := 9 * (hamC * |d|)) (Bv := 9 * (hamC * |d|)) (fun y => (hE y).2.1)
    (fun x => (hB x).2.1) (fun y => (hE y).2.2.trans (by linarith))
    (fun x => (hB x).2.2.trans (by linarith)) v
  rw [KhatInv]
  linarith

end UnitInverse

/-! ### Continuity of the unit-scale factor in its parameter -/

section Continuity

variable {hE4 : FlowStatement}

theorem continuous_hamFlow (t : ℝ) : Continuous fun q : (Fin 5 → ℝ) × R2 => hamFlow hE4 q.1 t q.2 := by
  refine IsFlow.continuous_param (X := hamX) (φ := fun w => hamFlow hE4 w)
    exists_lipschitzWith_hamX (fun w => isFlow_hamFlow w) (fun p₀ ε hε => ?_) t
  have hC : 0 < hamC + 1 := by linarith [hamC_nonneg]
  filter_upwards [Metric.ball_mem_nhds p₀ (div_pos hε hC)] with p hp w
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hp
  refine (norm_hamX_sub_le p₀ p w).trans ?_
  calc hamC * ‖p₀ - p‖ ≤ (hamC + 1) * (ε / (hamC + 1)) :=
        mul_le_mul (by linarith) hp.le (norm_nonneg _) hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

theorem continuous_hamFlow_comp {X : Type*} [TopologicalSpace X] {f : X → Fin 5 → ℝ}
    {g : X → R2} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    Continuous fun x => hamFlow hE4 (f x) t (g x) :=
  (continuous_hamFlow (hE4 := hE4) t).comp (hf.prodMk hg)

theorem continuous_Khat_param (d : ℝ) :
    Continuous fun q : FactorParam × R2 => Khat hE4 d (clampParam q.1) q.2 := by
  have hE : Continuous fun q : FactorParam × R2 => d • ePart (clampParam q.1) :=
    ((continuous_ePart.comp continuous_clampParam).const_smul d).comp continuous_fst
  have hB : Continuous fun q : FactorParam × R2 => d • bPart (clampParam q.1) :=
    ((continuous_bPart.comp continuous_clampParam).const_smul d).comp continuous_fst
  show Continuous fun q : FactorParam × R2 =>
    hamFlow hE4 (d • bPart (clampParam q.1)) 1 (hamFlow hE4 (d • ePart (clampParam q.1)) 1 q.2)
  exact continuous_hamFlow_comp hB (continuous_hamFlow_comp hE continuous_snd 1) 1

theorem continuous_KhatInv_param (d : ℝ) :
    Continuous fun q : FactorParam × R2 => KhatInv hE4 d (clampParam q.1) q.2 := by
  have hE : Continuous fun q : FactorParam × R2 => d • ePart (clampParam q.1) :=
    ((continuous_ePart.comp continuous_clampParam).const_smul d).comp continuous_fst
  have hB : Continuous fun q : FactorParam × R2 => d • bPart (clampParam q.1) :=
    ((continuous_bPart.comp continuous_clampParam).const_smul d).comp continuous_fst
  show Continuous fun q : FactorParam × R2 =>
    hamFlow hE4 (d • ePart (clampParam q.1)) (-1) (hamFlow hE4 (d • bPart (clampParam q.1)) (-1) q.2)
  exact continuous_hamFlow_comp hE (continuous_hamFlow_comp hB continuous_snd (-1)) (-1)

end Continuity

/-! ### The flow-based unit-scale family -/

/-- **The flow-based unit-scale family**: `K̂ = Khat hE4`, from the flow theorems E4 and E4∞. -/
noncomputable def flowFamily (hE4 : FlowStatement) (hS : FlowSmoothStatement) : UnitFamily where
  K := Khat hE4
  Kinv := KhatInv hE4
  smooth d θ := contDiff_infty_Khat hS d θ
  smooth_inv d θ := contDiff_infty_KhatInv hS d θ
  left_inv d θ v := KhatInv_Khat d θ v
  right_inv d θ v := Khat_KhatInv d θ v
  eq_self d θ _ hv := Khat_eq_self d θ hv
  zero d v := Khat_zero d v
  det d θ v := det_fderiv_Khat d θ v
  c := hamC
  c_nonneg := hamC_nonneg
  core d _ hθ hd _ hv := Khat_core d hθ hd hv
  bound k := by
    have hH := hamCk_nonneg k
    refine ⟨khatCk hS k * hamCk k, 1 / (hamCk k + 1), mul_nonneg (khatCk_nonneg hS k) hH,
      by positivity, fun d θ hθ hd j hj x => ?_⟩
    have hd' : hamCk k * |d| ≤ 1 := by
      have h2 : hamCk k * |d| ≤ hamCk k * (1 / (hamCk k + 1)) := mul_le_mul_of_nonneg_left hd hH
      have h3 : hamCk k * (1 / (hamCk k + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]; linarith
      exact h2.trans h3
    exact ⟨(norm_iteratedFDeriv_Khat_sub_le hS d hθ hd' hj x).trans_eq (by ring),
      (norm_iteratedFDeriv_KhatInv_sub_le hS d hθ hd' hj x).trans_eq (by ring)⟩
  continuous d := continuous_Khat_param d
  continuous_inv d := continuous_KhatInv_param d

/-! ### The flow-based target theorems -/

/-- **The `C²` target theorem**, assuming the flow theorems E4 and E4∞ (through `flowFamily`). -/
theorem target_C2 (hE4 : FlowStatement) (hS : FlowSmoothStatement) : TargetStatement :=
  target_C2_of (flowFamily hE4 hS)

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`**, assuming E4 and E4∞. -/
theorem target_Cr (hE4 : FlowStatement) (hE4s : FlowSmoothStatement) :
    TargetStatementAllClasses :=
  target_Cr_of (flowFamily hE4 hE4s)

end TorusEoA

import TorusEoA.GenFactorSmall

/-!
# Generating-function factors, part 4: the factor `K = Ψ ∘ Φ⁻¹` and its properties

## Main definitions

* `genK d θ = Ψ ∘ Φ⁻¹` and `genKinv d θ = Φ ∘ Ψ⁻¹`, where `Φ = nearFwd gΦ (d, θ)` and
  `Ψ = nearFwd gΨ (d, θ)`.

## Main results

* `contDiff_genK`, `contDiff_genKinv`, `genKinv_genK`, `genK_genKinv`.
* `genK_eq_self`, `genK_zero`.
* `det_fderiv_genK`: `det DK = 1` (`det DΦ = det DΨ = 1 + ∂²(ρq)/∂x∂Y`).
* `genK_core`: for `θ` in the cube, `|d| ≤ dG` and `‖v‖ ≤ 2`, `K v = exp(d E) v + d b`.
* `continuous_genK_param`, `continuous_genKinv_param`: joint continuity.
-/

open Set Filter Topology
open scoped ContDiff NNReal

set_option linter.unusedSectionVars false

namespace TorusEoA

namespace GenFactor

/-- **The unit-scale factor** `K = Ψ ∘ Φ⁻¹`. -/
noncomputable def genK (d : ℝ) (θ : FactorParam) (v : R2) : R2 :=
  nearFwd gΨ (d, θ) (nearInv gΦ (d, θ) v)

/-- Its inverse `K⁻¹ = Φ ∘ Ψ⁻¹`. -/
noncomputable def genKinv (d : ℝ) (θ : FactorParam) (v : R2) : R2 :=
  nearFwd gΦ (d, θ) (nearInv gΨ (d, θ) v)

theorem contDiff_genK (d : ℝ) (θ : FactorParam) : ContDiff ℝ ∞ (genK d θ) :=
  (nearId_Ψ.contDiff_fwd _).comp (nearId_Φ.contDiff_inv_slice _)

theorem contDiff_genKinv (d : ℝ) (θ : FactorParam) : ContDiff ℝ ∞ (genKinv d θ) :=
  (nearId_Φ.contDiff_fwd _).comp (nearId_Ψ.contDiff_inv_slice _)

theorem genKinv_genK (d : ℝ) (θ : FactorParam) (v : R2) : genKinv d θ (genK d θ v) = v := by
  simp only [genK, genKinv, nearId_Ψ.inv_fwd, nearId_Φ.fwd_inv]

theorem genK_genKinv (d : ℝ) (θ : FactorParam) (v : R2) : genK d θ (genKinv d θ v) = v := by
  simp only [genK, genKinv, nearId_Φ.inv_fwd, nearId_Ψ.fwd_inv]

/-! ### The identity outside the disk and at the zero parameter -/

theorem genK_eq_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    genK d θ v = v := by
  have h1 : nearInv gΦ (d, θ) v = v :=
    (nearId_Φ.inv_eq_iff _ _ _).2 (by simp [nearFwd, gΦ_eq, (gPhi_eq_zero_of hv).1])
  rw [genK, h1]
  simp [nearFwd, gΨ_eq, (gPsi_eq_zero_of hv).1]

theorem genKinv_eq_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    genKinv d θ v = v := by
  have h1 : nearInv gΨ (d, θ) v = v :=
    (nearId_Ψ.inv_eq_iff _ _ _).2 (by simp [nearFwd, gΨ_eq, (gPsi_eq_zero_of hv).1])
  rw [genKinv, h1]
  simp [nearFwd, gΦ_eq, (gPhi_eq_zero_of hv).1]

theorem traceless_toEB_zero : traceless (toEB 0).1 = 0 :=
  ContinuousLinearMap.ext fun w => by
    funext i
    fin_cases i <;> simp [traceless_apply, toEB, FactorParam.e]

theorem gPhi_eq_zero_of_expOp {p : ℝ × FactorParam} (hA : expOp p = 1) (hc : cvec p = 0)
    (v : R2) : gPhi p v = 0 := by
  simp [gPhi, Gfun_eq_zero hA hc]

theorem gPsi_eq_zero_of_expOp {p : ℝ × FactorParam} (hA : expOp p = 1) (hc : cvec p = 0)
    (v : R2) : gPsi p v = 0 := by
  simp [gPsi, Gfun_eq_zero hA hc]

theorem expOp_satP_zero (d : ℝ) : expOp (satP (d, 0)) = 1 := by
  rw [expOp, satP_snd_zero, traceless_toEB_zero, smul_zero, NormedSpace.exp_zero]

theorem cvec_satP_zero (d : ℝ) : cvec (satP (d, 0)) = 0 := by
  rw [cvec, satP_snd_zero]
  have : (0 : FactorParam).b = 0 := funext fun k => by simp [FactorParam.b]
  rw [this, smul_zero]

theorem genK_zero (d : ℝ) (v : R2) : genK d 0 v = v := by
  have hΦ : ∀ w, gΦ (d, 0) w = 0 := fun w =>
    gPhi_eq_zero_of_expOp (expOp_satP_zero d) (cvec_satP_zero d) w
  have hΨ : ∀ w, gΨ (d, 0) w = 0 := fun w =>
    gPsi_eq_zero_of_expOp (expOp_satP_zero d) (cvec_satP_zero d) w
  have h1 : nearInv gΦ (d, 0) v = v := (nearId_Φ.inv_eq_iff _ _ _).2 (by simp [nearFwd, hΦ])
  rw [genK, h1]
  simp [nearFwd, hΨ]

/-! ### Area preservation -/

theorem fderiv_nearFwd {P : Type*} (g : P → R2 → R2) (p : P) (w : R2)
    (hg : DifferentiableAt ℝ (g p) w) :
    fderiv ℝ (nearFwd g p) w = ContinuousLinearMap.id ℝ R2 + fderiv ℝ (g p) w := by
  have h : HasFDerivAt (nearFwd g p) (ContinuousLinearMap.id ℝ R2 + fderiv ℝ (g p) w) w :=
    (hasFDerivAt_id w).add hg.hasFDerivAt
  exact h.fderiv

theorem det_comp_R2 (A B : R2 →L[ℝ] R2) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : R2 →ₗ[ℝ] R2) B

theorem contDiff_Gfun_slice (p : ℝ × FactorParam) : ContDiff ℝ ∞ (Gfun p) := by
  unfold Gfun
  exact contDiff_cutoff.mul (by unfold qfun quad; fun_prop)

theorem hasFDerivAt_gPhi (p : ℝ × FactorParam) (w : R2) :
    HasFDerivAt (gPhi p) (L0.comp (fderiv ℝ (fderiv ℝ (Gfun p)) w)) w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (Gfun p)) w :=
    ((contDiff_Gfun_slice p).fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  exact L0.hasFDerivAt.comp w hd.hasFDerivAt

theorem hasFDerivAt_gPsi (p : ℝ × FactorParam) (w : R2) :
    HasFDerivAt (gPsi p) (L1.comp (fderiv ℝ (fderiv ℝ (Gfun p)) w)) w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (Gfun p)) w :=
    ((contDiff_Gfun_slice p).fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  exact L1.hasFDerivAt.comp w hd.hasFDerivAt

theorem det_fderiv_fwdΦ (p : ℝ × FactorParam) (w : R2) :
    (fderiv ℝ (nearFwd gΦ p) w).det =
      1 + fderiv ℝ (fderiv ℝ (Gfun (satP p))) w e1 e0 := by
  rw [fderiv_nearFwd gΦ p w (by rw [gΦ_eq]; exact (hasFDerivAt_gPhi (satP p) w).differentiableAt),
    gΦ_eq,
    (hasFDerivAt_gPhi (satP p) w).fderiv, det_R2]
  simp

theorem det_fderiv_fwdΨ (p : ℝ × FactorParam) (w : R2) :
    (fderiv ℝ (nearFwd gΨ p) w).det =
      1 + fderiv ℝ (fderiv ℝ (Gfun (satP p))) w e0 e1 := by
  rw [fderiv_nearFwd gΨ p w (by rw [gΨ_eq]; exact (hasFDerivAt_gPsi (satP p) w).differentiableAt),
    gΨ_eq,
    (hasFDerivAt_gPsi (satP p) w).fderiv, det_R2]
  simp

theorem det_fderiv_fwdΨ_eq (p : ℝ × FactorParam) (w : R2) :
    (fderiv ℝ (nearFwd gΨ p) w).det = (fderiv ℝ (nearFwd gΦ p) w).det := by
  rw [det_fderiv_fwdΦ, det_fderiv_fwdΨ,
    ((contDiff_Gfun_slice (satP p)).contDiffAt (x := w)).isSymmSndFDerivAt (by simp) e0 e1]

/-- **Area preservation.** -/
theorem det_fderiv_genK (d : ℝ) (θ : FactorParam) (v : R2) :
    (fderiv ℝ (genK d θ) v).det = 1 := by
  set p : ℝ × FactorParam := (d, θ)
  have hK : genK d θ = nearFwd gΨ p ∘ nearInv gΦ p := rfl
  rw [hK, fderiv_comp v ((nearId_Ψ.contDiff_fwd p).differentiable (by simp) _)
    ((nearId_Φ.contDiff_inv_slice p).differentiable (by simp) v)]
  rw [det_comp_R2]
  have h := nearId_Φ.det_fderiv_fwd_mul_det_fderiv_inv p v
  rw [← det_fderiv_fwdΨ_eq] at h
  exact h

/-! ### The affine core -/

theorem det_planeToMat (X : PlaneOp) : (planeToMat X).det = X.det := by
  rw [det_R2, Matrix.det_fin_two]
  simp only [planeToMat_apply]
  rfl

theorem det_expOp (p : ℝ × FactorParam) : αc p * δc p - βc p * γc p = 1 := by
  have hR := det_R2 (expOp p)
  simp only [αc, βc, γc, δc]
  rw [← hR]
  have habs : |(expOp p).det| = 1 := by
    have := abs_det_exp_traceless (p.1 • (toEB p.2).1)
    rw [map_smul] at this
    exact this
  have hnn : 0 ≤ (expOp p).det := by
    rw [← det_planeToMat, expOp, planeToMat_exp]
    generalize planeToMat (p.1 • traceless (toEB p.2).1) = M
    have hM : M = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M := by
      rw [← add_smul]; norm_num
    rw [hM, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.det_mul]
    exact mul_self_nonneg _
  rw [abs_of_nonneg hnn] at habs
  exact habs

theorem Gfun_eventuallyEq_qfun (p : ℝ × FactorParam) {w : R2} (hw : ‖w‖ ≤ 11 / 5) :
    Gfun p =ᶠ[𝓝 w] qfun p := by
  have ho : IsOpen {u : R2 | sqNorm u < 10} := isOpen_lt continuous_sqNorm continuous_const
  filter_upwards [ho.mem_nhds (sqNorm_lt_of_norm_le hw)] with u hu
  simp [Gfun, cutoff_eq_one (le_of_lt hu)]

/-- **The affine core.** -/
theorem genK_core (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ dG)
    {v : R2} (hv : ‖v‖ ≤ 2) :
    genK d θ v = NormedSpace.exp (d • traceless (toEB θ).1) v + d • θ.b := by
  set p : ℝ × FactorParam := (d, θ) with hp
  have hs : satP p = p := satP_of_small hd hθ
  have hspec := satP_spec p
  rw [hs] at hspec
  set w := nearInv gΦ p v with hw_def
  have hw : w + gPhi p w = v := by
    have := nearId_Φ.fwd_inv p v
    rw [nearFwd, gΦ_eq, hs] at this
    exact this
  have hwn : ‖w‖ ≤ 11 / 5 := by
    have h1 := (hspec.2 w).1
    have h2 : w = v - gPhi p w := by rw [← hw]; abel
    rw [h2]
    linarith [norm_sub_le v (gPhi p w)]
  have hD : fderiv ℝ (Gfun p) w = fderiv ℝ (qfun p) w := (Gfun_eventuallyEq_qfun p hwn).fderiv_eq
  have hq : qfun p = quad (qa p) (qb p) (qc p) (qd p) (qe p) := rfl
  have hΦw : gPhi p w = (qa p * w 1 + 2 * qb p * w 0 + qc p) • e1 := by
    rw [gPhi, L0_apply, hD, hq, fderiv_quad_e0]
  have hΨw : gPsi p w = (qa p * w 0 + 2 * qd p * w 1 + qe p) • e0 := by
    rw [gPsi, L1_apply, hD, hq, fderiv_quad_e1]
  have hK : genK d θ v = w + gPsi p w := by
    rw [genK, ← hp, nearFwd, gΨ_eq, hs]
  have hA : NormedSpace.exp (d • traceless (toEB θ).1) = expOp p := rfl
  have hc : d • θ.b = cvec p := rfl
  rw [hK, hA, hc, planeOp_apply, hΨw, ← hw, hΦw]
  have hdet := det_expOp p
  have hr : rinv (δc p) * δc p = 1 := by
    rw [rinv_eq hspec.1, inv_mul_cancel₀ (by linarith [hspec.1])]
  funext i
  fin_cases i
  · simp [qa, qd, qe, qb, qc, αc, βc, γc, δc] at hdet hr ⊢
    linear_combination (-(rinv (expOp p e1 1)) * w 0) * hdet + (expOp p e0 0 * w 0) * hr
  · simp [qa, qd, qe, qb, qc, αc, βc, γc, δc] at hdet hr ⊢
    linear_combination (-(w 1 - expOp p e0 1 * w 0 - cvec p 1)) * hr

/-! ### Joint continuity -/

theorem continuous_genK_param {f : FactorParam → FactorParam} (hf : Continuous f) (d : ℝ) :
    Continuous fun q : FactorParam × R2 => genK d (f q.1) q.2 := by
  have hp : Continuous fun q : FactorParam × R2 => ((d, f q.1) : ℝ × FactorParam) :=
    continuous_const.prodMk (hf.comp continuous_fst)
  have h2 : Continuous fun q : FactorParam × R2 => nearInv gΦ (d, f q.1) q.2 :=
    nearId_Φ.continuous_inv_comp hp continuous_snd
  have h3 : Continuous fun q : FactorParam × R2 =>
      nearFwd gΨ (d, f q.1) (nearInv gΦ (d, f q.1) q.2) :=
    nearId_Ψ.continuous_fwd_comp hp h2
  unfold genK
  exact h3

theorem continuous_genKinv_param {f : FactorParam → FactorParam} (hf : Continuous f) (d : ℝ) :
    Continuous fun q : FactorParam × R2 => genKinv d (f q.1) q.2 := by
  have hp : Continuous fun q : FactorParam × R2 => ((d, f q.1) : ℝ × FactorParam) :=
    continuous_const.prodMk (hf.comp continuous_fst)
  have h2 : Continuous fun q : FactorParam × R2 => nearInv gΨ (d, f q.1) q.2 :=
    nearId_Ψ.continuous_inv_comp hp continuous_snd
  have h3 : Continuous fun q : FactorParam × R2 =>
      nearFwd gΦ (d, f q.1) (nearInv gΨ (d, f q.1) q.2) :=
    nearId_Φ.continuous_fwd_comp hp h2
  unfold genKinv
  exact h3

end GenFactor

end TorusEoA

import TorusEoA.Hamiltonian
import TorusEoA.Flow
import TorusEoA.SecondDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The unit-scale factor `K̂_θ = φ^b_1 ∘ φ^E_1`

`T6_DESIGN.md`, §1 (layer 1 of the construction) and §4, round R2, helper A. Given the flow
assumption E4 (`hE4 : FlowStatement`), the Hamiltonian fields of `Hamiltonian.lean` have flows.
This file builds the unit-scale factor and proves its properties. `FactorTorus.lean` rescales and
periodizes it.

## Main definitions

* `clampParam θ`: `θ` clamped coordinatewise to `[−1, 1]`.
* `hamFlow hE4 w`: the E4 flow of the field `hamX w`.
* `Khat hE4 d θ = φ^b_1 ∘ φ^E_1` and `KhatInv hE4 d θ = φ^E_{−1} ∘ φ^b_{−1}`, where `φ^E` and
  `φ^b` are the flows of `fieldE d θ` and `fieldB d θ`.

## Main results

* `contDiff_Khat`, `contDiff_KhatInv`, `KhatInv_Khat`, `Khat_KhatInv`, `det_fderiv_Khat`:
  `K̂` is a `C²` diffeomorphism with Jacobian determinant `1`.
* `Khat_eq_self`, `KhatInv_eq_self`: both maps are the identity where `‖v‖ ≥ 3.9`.
  `norm_Khat_lt`, `norm_KhatInv_lt`: both maps preserve the open sup-ball of radius `3.9`.
* `Khat_zero`: `K̂` with parameter `0` is the identity.
* `norm_Khat_sub_le`: for `θ` in the cube, `‖K̂ v − v‖ ≤ 2 hamC |d|`.
* `Khat_core`: **the affine formula.** For `θ` in the cube, `hamC |d| ≤ 1/10` and `‖v‖ ≤ 2`,
  `K̂ v = exp(d E(e)) v + d b`.
* `norm_fderiv_Khat_sub_id_le`, `norm_fderiv_Khat_le`, `norm_fderiv_fderiv_Khat_le`: for `θ` in
  the cube and `hamC |d| ≤ 1`, `‖DK̂ − I‖ ≤ 15 hamC |d|`, `‖DK̂‖ ≤ 16` and `‖D²K̂‖ ≤ 180 hamC |d|`.
-/

open Set
open scoped ContDiff

namespace TorusEoA

/-! ### Clamping -/

/-- Clamp a parameter coordinatewise to `[−1, 1]`. -/
noncomputable def clampParam (θ : FactorParam) : FactorParam := fun k => max (-1) (min 1 (θ k))

theorem clampParam_mem (θ : FactorParam) : ∀ k, clampParam θ k ∈ Icc (-1 : ℝ) 1 := fun k =>
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampParam_of_mem {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) :
    clampParam θ = θ := by
  funext k
  simp only [clampParam]
  rw [min_eq_right (hθ k).2, max_eq_right (hθ k).1]

theorem clampParam_zero : clampParam 0 = 0 :=
  clampParam_of_mem fun _ => ⟨by norm_num, by norm_num⟩

/-- Clamping is `1`-Lipschitz. -/
theorem norm_clampParam_sub_le (θ θ' : FactorParam) :
    ‖clampParam θ - clampParam θ'‖ ≤ ‖θ - θ'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    refine le_trans ?_ (norm_le_pi_norm (θ - θ') k)
    simp only [clampParam, Pi.sub_apply, Real.norm_eq_abs]
    have h1 := abs_max_sub_max_le_max (-1 : ℝ) (min 1 (θ k)) (-1) (min 1 (θ' k))
    have h2 := abs_min_sub_min_le_max (1 : ℝ) (θ k) 1 (θ' k)
    simp only [sub_self, abs_zero] at h1 h2
    rw [max_eq_right (abs_nonneg (min 1 (θ k) - min 1 (θ' k)))] at h1
    rw [max_eq_right (abs_nonneg (θ k - θ' k))] at h2
    exact h1.trans h2

/-! ### The flows of the Hamiltonian fields -/

section Flows

variable (hE4 : FlowStatement)

/-- The E4 flow of the Hamiltonian field `hamX w`. -/
noncomputable def hamFlow (w : Fin 5 → ℝ) : ℝ → R2 → R2 :=
  Classical.choose (hE4.exists_isFlow (contDiff_two_hamX w) (hasCompactSupport_hamX w)
    (trace_fderiv_hamX w))

variable {hE4}

theorem hamFlow_spec (w : Fin 5 → ℝ) :
    IsFlow (hamX w) (hamFlow hE4 w) ∧ (∀ t, ContDiff ℝ 2 (hamFlow hE4 w t)) ∧
      (∀ t x, (fderiv ℝ (hamFlow hE4 w t) x).det = 1) ∧
      ∀ M₁ M₂ : ℝ, (∀ x, ‖fderiv ℝ (hamX w) x‖ ≤ M₁) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ (hamX w)) x‖ ≤ M₂) →
        ∀ t x, ‖fderiv ℝ (hamFlow hE4 w t) x - ContinuousLinearMap.id ℝ R2‖ ≤
            |t| * M₁ * Real.exp (|t| * M₁) ∧
          ‖fderiv ℝ (fderiv ℝ (hamFlow hE4 w t)) x‖ ≤ |t| * M₂ * Real.exp (2 * |t| * M₁) :=
  Classical.choose_spec (hE4.exists_isFlow (contDiff_two_hamX w) (hasCompactSupport_hamX w)
    (trace_fderiv_hamX w))

theorem isFlow_hamFlow (w : Fin 5 → ℝ) : IsFlow (hamX w) (hamFlow hE4 w) := (hamFlow_spec w).1

theorem contDiff_hamFlow (w : Fin 5 → ℝ) (t : ℝ) : ContDiff ℝ 2 (hamFlow hE4 w t) :=
  (hamFlow_spec w).2.1 t

theorem det_fderiv_hamFlow (w : Fin 5 → ℝ) (t : ℝ) (x : R2) :
    (fderiv ℝ (hamFlow hE4 w t) x).det = 1 :=
  (hamFlow_spec w).2.2.1 t x

theorem exists_lipschitzWith_hamX (w : Fin 5 → ℝ) : ∃ K, LipschitzWith K (hamX w) :=
  exists_lipschitzWith_of_contDiff (contDiff_two_hamX w) (hasCompactSupport_hamX w)

theorem hamFlow_neg_apply (w : Fin 5 → ℝ) (t : ℝ) (x : R2) :
    hamFlow hE4 w (-t) (hamFlow hE4 w t x) = x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_hamX w
  exact (isFlow_hamFlow w).neg_apply_apply hK t x

theorem hamFlow_apply_neg (w : Fin 5 → ℝ) (t : ℝ) (x : R2) :
    hamFlow hE4 w t (hamFlow hE4 w (-t) x) = x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_hamX w
  exact (isFlow_hamFlow w).apply_neg_apply hK t x

theorem hamFlow_eq_self (w : Fin 5 → ℝ) (t : ℝ) {x : R2} (hx : 39 / 10 ≤ ‖x‖) :
    hamFlow hE4 w t x = x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_hamX w
  exact (isFlow_hamFlow w).apply_of_eq_zero hK (hamX_eq_zero_of_le_norm w hx) t

theorem hamFlow_zero (t : ℝ) (x : R2) : hamFlow hE4 0 t x = x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_hamX (0 : Fin 5 → ℝ)
  exact (isFlow_hamFlow 0).apply_of_eq_zero hK (by rw [hamX_zero]; rfl) t

theorem norm_hamFlow_sub_le (w : Fin 5 → ℝ) (t : ℝ) (x : R2) :
    ‖hamFlow hE4 w t x - x‖ ≤ hamC * ‖w‖ * |t| :=
  (isFlow_hamFlow w).norm_apply_sub_le (norm_hamX_le w) t x

/-- E4's derivative bounds at time `1`, with `M = hamC ‖w‖ ≤ 1`. -/
theorem hamFlow_one_bounds (w : Fin 5 → ℝ) (hw : hamC * ‖w‖ ≤ 1) (x : R2) :
    ‖fderiv ℝ (hamFlow hE4 w 1) x - ContinuousLinearMap.id ℝ R2‖ ≤ 3 * (hamC * ‖w‖) ∧
      ‖fderiv ℝ (hamFlow hE4 w 1) x‖ ≤ 4 ∧
      ‖fderiv ℝ (fderiv ℝ (hamFlow hE4 w 1)) x‖ ≤ 9 * (hamC * ‖w‖) := by
  set M := hamC * ‖w‖ with hM
  have hM0 : 0 ≤ M := mul_nonneg hamC_nonneg (norm_nonneg w)
  obtain ⟨h1, h2⟩ := (hamFlow_spec (hE4 := hE4) w).2.2.2 M M (norm_fderiv_hamX_le w)
    (norm_fderiv_fderiv_hamX_le w) 1 x
  simp only [abs_one, one_mul, mul_one] at h1 h2
  have he1 : Real.exp M ≤ 3 :=
    (Real.exp_le_exp.2 hw).trans (Real.exp_one_lt_three.le)
  have he2 : Real.exp (2 * M) ≤ 9 := by
    rw [show 2 * M = M + M by ring, Real.exp_add]
    nlinarith [Real.exp_pos M]
  have hA : ‖fderiv ℝ (hamFlow hE4 w 1) x - ContinuousLinearMap.id ℝ R2‖ ≤ 3 * M := by
    refine h1.trans ?_; nlinarith
  refine ⟨hA, ?_, h2.trans (by nlinarith)⟩
  calc ‖fderiv ℝ (hamFlow hE4 w 1) x‖
      = ‖(fderiv ℝ (hamFlow hE4 w 1) x - ContinuousLinearMap.id ℝ R2) +
          ContinuousLinearMap.id ℝ R2‖ := by rw [sub_add_cancel]
    _ ≤ 3 * M + 1 := (norm_add_le _ _).trans (add_le_add hA ContinuousLinearMap.norm_id_le)
    _ ≤ 4 := by linarith

end Flows

/-! ### The unit-scale factor -/

section Khat

variable (hE4 : FlowStatement)

/-- The unit-scale factor `K̂ = φ^b_1 ∘ φ^E_1`, for amplitude `d` and parameter `θ`. -/
noncomputable def Khat (d : ℝ) (θ : FactorParam) : R2 → R2 :=
  hamFlow hE4 (d • bPart θ) 1 ∘ hamFlow hE4 (d • ePart θ) 1

/-- Its inverse `φ^E_{−1} ∘ φ^b_{−1}`. -/
noncomputable def KhatInv (d : ℝ) (θ : FactorParam) : R2 → R2 :=
  hamFlow hE4 (d • ePart θ) (-1) ∘ hamFlow hE4 (d • bPart θ) (-1)

variable {hE4}

theorem contDiff_Khat (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (Khat hE4 d θ) :=
  (contDiff_hamFlow _ 1).comp (contDiff_hamFlow _ 1)

theorem contDiff_KhatInv (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (KhatInv hE4 d θ) :=
  (contDiff_hamFlow _ (-1)).comp (contDiff_hamFlow _ (-1))

theorem KhatInv_Khat (d : ℝ) (θ : FactorParam) (v : R2) :
    KhatInv hE4 d θ (Khat hE4 d θ v) = v := by
  simp only [Khat, KhatInv, Function.comp_apply, hamFlow_neg_apply]

theorem Khat_KhatInv (d : ℝ) (θ : FactorParam) (v : R2) :
    Khat hE4 d θ (KhatInv hE4 d θ v) = v := by
  simp only [Khat, KhatInv, Function.comp_apply, hamFlow_apply_neg]

theorem det_fderiv_Khat (d : ℝ) (θ : FactorParam) (v : R2) :
    (fderiv ℝ (Khat hE4 d θ) v).det = 1 := by
  have hdE := (contDiff_hamFlow (hE4 := hE4) (d • ePart θ) 1).differentiable (by norm_num) v
  have hdB := (contDiff_hamFlow (hE4 := hE4) (d • bPart θ) 1).differentiable (by norm_num)
    (hamFlow hE4 (d • ePart θ) 1 v)
  rw [Khat, fderiv_comp v hdB hdE]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have h1 := det_fderiv_hamFlow (hE4 := hE4) (d • bPart θ) 1 (hamFlow hE4 (d • ePart θ) 1 v)
  have h2 := det_fderiv_hamFlow (hE4 := hE4) (d • ePart θ) 1 v
  rw [ContinuousLinearMap.det] at h1 h2
  rw [h1, h2, one_mul]

theorem Khat_eq_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    Khat hE4 d θ v = v := by
  simp only [Khat, Function.comp_apply, hamFlow_eq_self _ _ hv]

theorem KhatInv_eq_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    KhatInv hE4 d θ v = v := by
  simp only [KhatInv, Function.comp_apply, hamFlow_eq_self _ _ hv]

/-- `K̂` preserves the open sup-ball of radius `3.9`. -/
theorem norm_Khat_lt (d : ℝ) (θ : FactorParam) {v : R2} (hv : ‖v‖ < 39 / 10) :
    ‖Khat hE4 d θ v‖ < 39 / 10 := by
  by_contra h
  have h' := KhatInv_eq_self (hE4 := hE4) d θ (not_lt.1 h)
  rw [KhatInv_Khat] at h'
  rw [h'] at hv
  exact h hv

theorem norm_KhatInv_lt (d : ℝ) (θ : FactorParam) {v : R2} (hv : ‖v‖ < 39 / 10) :
    ‖KhatInv hE4 d θ v‖ < 39 / 10 := by
  by_contra h
  have h' := Khat_eq_self (hE4 := hE4) d θ (not_lt.1 h)
  rw [Khat_KhatInv] at h'
  rw [h'] at hv
  exact h hv

theorem Khat_zero (d : ℝ) (v : R2) : Khat hE4 d 0 v = v := by
  simp only [Khat, Function.comp_apply, bPart_zero, ePart_zero, smul_zero, hamFlow_zero]

theorem KhatInv_zero (d : ℝ) (v : R2) : KhatInv hE4 d 0 v = v := by
  simp only [KhatInv, Function.comp_apply, bPart_zero, ePart_zero, smul_zero, hamFlow_zero]

theorem norm_smul_ePart_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) :
    ‖d • ePart θ‖ ≤ |d| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg d) ((norm_ePart_le θ).trans (norm_le_one_of_mem_cube hθ))

theorem norm_smul_bPart_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) :
    ‖d • bPart θ‖ ≤ |d| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg d) ((norm_bPart_le θ).trans (norm_le_one_of_mem_cube hθ))

theorem norm_hamFlow_sub_le_of_cube {w : Fin 5 → ℝ} {d : ℝ} (hw : ‖w‖ ≤ |d|) {t : ℝ}
    (ht : |t| ≤ 1) (x : R2) : ‖hamFlow hE4 w t x - x‖ ≤ hamC * |d| := by
  refine (norm_hamFlow_sub_le w t x).trans ?_
  calc hamC * ‖w‖ * |t| ≤ hamC * |d| * 1 := by
        gcongr
        · exact mul_nonneg hamC_nonneg (abs_nonneg d)
        · exact hamC_nonneg
    _ = hamC * |d| := mul_one _

/-- **Displacement**: for `θ` in the cube, `K̂` moves points by at most `2 hamC |d|`. -/
theorem norm_Khat_sub_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (v : R2) :
    ‖Khat hE4 d θ v - v‖ ≤ 2 * (hamC * |d|) := by
  have h1 := norm_hamFlow_sub_le_of_cube (hE4 := hE4) (norm_smul_ePart_le d hθ)
    (t := 1) (by norm_num) v
  have h2 := norm_hamFlow_sub_le_of_cube (hE4 := hE4) (norm_smul_bPart_le d hθ)
    (t := 1) (by norm_num) (hamFlow hE4 (d • ePart θ) 1 v)
  simp only [Khat, Function.comp_apply]
  calc _ = ‖(hamFlow hE4 (d • bPart θ) 1 (hamFlow hE4 (d • ePart θ) 1 v) -
          hamFlow hE4 (d • ePart θ) 1 v) + (hamFlow hE4 (d • ePart θ) 1 v - v)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The linear flow `t ↦ exp(tA)` of `v ↦ A v`. -/
theorem isFlow_exp (A : R2 →L[ℝ] R2) :
    IsFlow (fun w => A w) (fun t w => NormedSpace.exp (t • A) w) where
  zero x := by simp
  deriv t x := by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t x)
    simpa using h

/-- The translation flow `t ↦ w + t b` of the constant field `b`. -/
theorem isFlow_translate (b : R2) : IsFlow (fun _ => b) (fun t w => w + t • b) where
  zero x := by simp
  deriv t x := by simpa using ((hasDerivAt_id t).smul_const b).const_add x

/-- **The affine formula on the core** (eq:K at unit scale). -/
theorem Khat_core (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1)
    (hd : hamC * |d| ≤ 1 / 10) {v : R2} (hv : ‖v‖ ≤ 2) :
    Khat hE4 d θ v = NormedSpace.exp (d • traceless (toEB θ).1) v + d • θ.b := by
  set A : R2 →L[ℝ] R2 := d • traceless (toEB θ).1
  set φE := hamFlow hE4 (d • ePart θ)
  set φB := hamFlow hE4 (d • bPart θ)
  have hτ : ∀ τ ∈ uIcc (0 : ℝ) 1, |τ| ≤ 1 := fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    rw [abs_of_nonneg hτ.1]; exact hτ.2
  -- the matrix flow
  have hE : ∀ τ ∈ uIcc (0 : ℝ) 1, ‖φE τ v‖ ≤ 21 / 10 := fun τ hτ' => by
    have := norm_hamFlow_sub_le_of_cube (hE4 := hE4) (norm_smul_ePart_le d hθ) (hτ τ hτ') v
    have h3 := norm_le_insert' (φE τ v) v
    linarith
  have h1 : φE 1 v = NormedSpace.exp ((1 : ℝ) • A) v := by
    refine ((isFlow_exp A).apply_eq_of_solution_uIcc A.lipschitzWith (γ := fun τ => φE τ v)
      (fun τ hτ' => ?_) ((isFlow_hamFlow _).zero v)).symm
    have hd' := (isFlow_hamFlow (hE4 := hE4) (d • ePart θ)).deriv τ v
    have hcore := fieldE_core d θ (sqNorm_lt_of_norm_le ((hE τ hτ').trans (by norm_num)))
    exact hcore ▸ hd'
  -- the translation flow
  have hB : ∀ τ ∈ uIcc (0 : ℝ) 1, ‖φB τ (φE 1 v)‖ ≤ 11 / 5 := fun τ hτ' => by
    have := norm_hamFlow_sub_le_of_cube (hE4 := hE4) (norm_smul_bPart_le d hθ) (hτ τ hτ')
      (φE 1 v)
    have h3 := norm_le_insert' (φB τ (φE 1 v)) (φE 1 v)
    have h4 := hE 1 (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
    linarith
  have h2 : φB 1 (φE 1 v) = φE 1 v + (1 : ℝ) • (d • θ.b) := by
    refine ((isFlow_translate (d • θ.b)).apply_eq_of_solution_uIcc (LipschitzWith.const _)
      (γ := fun τ => φB τ (φE 1 v)) (fun τ hτ' => ?_) ((isFlow_hamFlow _).zero _)).symm
    have hd' := (isFlow_hamFlow (hE4 := hE4) (d • bPart θ)).deriv τ (φE 1 v)
    have hcore := fieldB_core d θ (sqNorm_lt_of_norm_le (hB τ hτ'))
    exact hcore ▸ hd'
  show φB 1 (φE 1 v) = _
  rw [h2, h1, one_smul, one_smul]

/-- `C¹` closeness to the identity: `‖DK̂ − I‖ ≤ 15 hamC |d|` for `θ` in the cube and
`hamC |d| ≤ 1`. -/
theorem norm_fderiv_Khat_sub_id_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1)
    (hd : hamC * |d| ≤ 1) (v : R2) :
    ‖fderiv ℝ (Khat hE4 d θ) v - ContinuousLinearMap.id ℝ R2‖ ≤ 15 * (hamC * |d|) := by
  have hwE : hamC * ‖d • ePart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_ePart_le d hθ) hamC_nonneg
  have hwB : hamC * ‖d • bPart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_bPart_le d hθ) hamC_nonneg
  obtain ⟨hE1, hE2, -⟩ := hamFlow_one_bounds (hE4 := hE4) (d • ePart θ) (hwE.trans hd) v
  obtain ⟨hB1, hB2, -⟩ := hamFlow_one_bounds (hE4 := hE4) (d • bPart θ) (hwB.trans hd)
    (hamFlow hE4 (d • ePart θ) 1 v)
  have hdE := (contDiff_hamFlow (hE4 := hE4) (d • ePart θ) 1).differentiable (by norm_num) v
  have hdB := (contDiff_hamFlow (hE4 := hE4) (d • bPart θ) 1).differentiable (by norm_num)
    (hamFlow hE4 (d • ePart θ) 1 v)
  rw [Khat, fderiv_comp v hdB hdE]
  set P := fderiv ℝ (hamFlow hE4 (d • bPart θ) 1) (hamFlow hE4 (d • ePart θ) 1 v)
  set Q := fderiv ℝ (hamFlow hE4 (d • ePart θ) 1) v
  have : P.comp Q - ContinuousLinearMap.id ℝ R2 =
      (P - ContinuousLinearMap.id ℝ R2).comp Q + (Q - ContinuousLinearMap.id ℝ R2) := by
    ext x i; simp
  rw [this]
  have hM0 : 0 ≤ hamC * |d| := mul_nonneg hamC_nonneg (abs_nonneg d)
  calc _ ≤ ‖P - ContinuousLinearMap.id ℝ R2‖ * ‖Q‖ + ‖Q - ContinuousLinearMap.id ℝ R2‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl)
    _ ≤ 3 * (hamC * |d|) * 4 + 3 * (hamC * |d|) := by
        gcongr
        · exact hB1.trans (by linarith)
        · exact hE1.trans (by linarith)
    _ = 15 * (hamC * |d|) := by ring

/-- `‖DK̂‖ ≤ 16` for `θ` in the cube and `hamC |d| ≤ 1`. -/
theorem norm_fderiv_Khat_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1)
    (hd : hamC * |d| ≤ 1) (v : R2) : ‖fderiv ℝ (Khat hE4 d θ) v‖ ≤ 16 := by
  calc ‖fderiv ℝ (Khat hE4 d θ) v‖
      = ‖(fderiv ℝ (Khat hE4 d θ) v - ContinuousLinearMap.id ℝ R2) +
          ContinuousLinearMap.id ℝ R2‖ := by rw [sub_add_cancel]
    _ ≤ 15 * (hamC * |d|) + 1 := (norm_add_le _ _).trans
        (add_le_add (norm_fderiv_Khat_sub_id_le d hθ hd v) ContinuousLinearMap.norm_id_le)
    _ ≤ 16 := by linarith

/-- `C²` bound: `‖D²K̂‖ ≤ 180 hamC |d|` for `θ` in the cube and `hamC |d| ≤ 1`. -/
theorem norm_fderiv_fderiv_Khat_le (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1)
    (hd : hamC * |d| ≤ 1) (v : R2) :
    ‖fderiv ℝ (fderiv ℝ (Khat hE4 d θ)) v‖ ≤ 180 * (hamC * |d|) := by
  have hwE : hamC * ‖d • ePart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_ePart_le d hθ) hamC_nonneg
  have hwB : hamC * ‖d • bPart θ‖ ≤ hamC * |d| :=
    mul_le_mul_of_nonneg_left (norm_smul_bPart_le d hθ) hamC_nonneg
  have hE := fun x => hamFlow_one_bounds (hE4 := hE4) (d • ePart θ) (hwE.trans hd) x
  have hB := fun x => hamFlow_one_bounds (hE4 := hE4) (d • bPart θ) (hwB.trans hd) x
  have h := norm_fderiv_fderiv_comp_le_of_bound (contDiff_hamFlow (hE4 := hE4) (d • bPart θ) 1)
    (contDiff_hamFlow (hE4 := hE4) (d • ePart θ) 1) (Au := 4) (Av := 4)
    (Bu := 9 * (hamC * |d|)) (Bv := 9 * (hamC * |d|)) (fun y => (hB y).2.1)
    (fun x => (hE x).2.1) (fun y => (hB y).2.2.trans (by linarith))
    (fun x => (hE x).2.2.trans (by linarith)) v
  rw [Khat]
  linarith

end Khat

end TorusEoA

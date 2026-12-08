import TorusEoA.Factor
import TorusEoA.FlowSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The unit-scale factor is `C^∞`, with `C^k` bounds linear in the amplitude

Under the strengthened flow assumption E4′ (`hS : FlowSmoothStatement`, `FlowSmooth.lean`),
the unit-scale factor `K̂ = Khat hE4 d θ` of `Factor.lean` (built from the E4 flows `hamFlow hE4`)
is `C^∞`, and its `C^k` distance to the identity is linear in the amplitude `d`. No new flow is
introduced: by uniqueness of flows (`FlowSmoothStatement.of_isFlow`), the E4 flows of the
Hamiltonian fields are the E4′ flows, so all results of `Factor.lean` and `FactorTorus.lean`
apply unchanged.

## Main results

* `iteratedFDeriv_hamX`, `norm_iteratedFDeriv_hamX_le`: `D^i(hamX w) = ∑ⱼ wⱼ D^i(hamY j)`, so
  `‖D^i(hamX w)‖ ≤ hamCk k ‖w‖` for `i ≤ k`, with one constant `hamCk k` (compact support and
  smoothness of the five basic fields).
* `contDiff_infty_hamFlow`, `contDiff_infty_Khat`, `contDiff_infty_KhatInv`: smoothness.
* `norm_iteratedFDeriv_hamFlow_sub_le`: `‖D^i(φ_t − id)‖ ≤ max (C k) 1 · hamCk k ‖w‖` for
  `i ≤ k`, `|t| ≤ 1`, `hamCk k ‖w‖ ≤ 1`.
* `norm_iteratedFDeriv_comp_sub_id_le`: the `C^n` distance of `F ∘ G` to the identity, from those
  of `F` and `G` (Faà di Bruno, `norm_iteratedFDeriv_comp_le`).
* `exists_norm_iteratedFDeriv_Khat_sub_le` (and `…_KhatInv_…`): for each `k` there is `C` with
  `‖D^j(K̂ − id)‖ ≤ C · hamCk k · |d|` for `j ≤ k`, `θ` in the cube and `hamCk k · |d| ≤ 1`.
-/

open Set
open scoped ContDiff Nat

namespace TorusEoA

/-! ### `C^k` bounds on the Hamiltonian fields -/

theorem exists_iteratedFDeriv_hamY_bound (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : Fin 5) (i : ℕ), i ≤ k → ∀ v, ‖iteratedFDeriv ℝ i (hamY j) v‖ ≤ B := by
  have h : ∀ (i : ℕ) (j : Fin 5), ∃ B, ∀ v, ‖iteratedFDeriv ℝ i (hamY j) v‖ ≤ B := fun i j =>
    ((contDiff_hamY j).continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
      |>.bounded_above_of_compact_support ((hasCompactSupport_hamY j).iteratedFDeriv i)
  choose B hB using h
  refine ⟨∑ i ∈ Finset.range (k + 1), ∑ j, max (B i j) 0,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun j i hi v => (hB i j v).trans ?_⟩
  calc B i j ≤ max (B i j) 0 := le_max_left _ _
    _ ≤ ∑ j', max (B i j') 0 :=
        Finset.single_le_sum (f := fun j' => max (B i j') 0) (fun _ _ => le_max_right _ _)
          (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', max (B i' j') 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The iterated derivatives of `hamX w` are linear in `w`. -/
theorem iteratedFDeriv_hamX (w : Fin 5 → ℝ) (i : ℕ) (v : R2) :
    iteratedFDeriv ℝ i (hamX w) v = ∑ j, w j • iteratedFDeriv ℝ i (hamY j) v := by
  have hc : ∀ j, ContDiff ℝ i (hamY j) := fun j => contDiff_infty.1 (contDiff_hamY j) i
  unfold hamX
  rw [iteratedFDeriv_fun_sum_apply fun j _ => ((hc j).const_smul (w j)).contDiffAt]
  exact Finset.sum_congr rfl fun j _ => iteratedFDeriv_const_smul_apply' (hc j).contDiffAt

theorem exists_iteratedFDeriv_hamX_bound (k : ℕ) :
    ∃ H, 0 ≤ H ∧ ∀ (w : Fin 5 → ℝ) (i : ℕ), i ≤ k → ∀ v,
      ‖iteratedFDeriv ℝ i (hamX w) v‖ ≤ H * ‖w‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_iteratedFDeriv_hamY_bound k
  refine ⟨∑ _j : Fin 5, B, Finset.sum_nonneg fun _ _ => hB0, fun w i hi v => ?_⟩
  rw [iteratedFDeriv_hamX]
  exact norm_wsum_le w _ fun j => hB j i hi v

/-- The constant of the `C^k` bounds of the Hamiltonian fields. -/
noncomputable def hamCk (k : ℕ) : ℝ := Classical.choose (exists_iteratedFDeriv_hamX_bound k)

theorem hamCk_nonneg (k : ℕ) : 0 ≤ hamCk k :=
  (Classical.choose_spec (exists_iteratedFDeriv_hamX_bound k)).1

/-- **`C^k` bound on the Hamiltonian fields**: `‖D^i(hamX w)‖ ≤ hamCk k ‖w‖` for `i ≤ k`. -/
theorem norm_iteratedFDeriv_hamX_le (w : Fin 5 → ℝ) {i k : ℕ} (hi : i ≤ k) (v : R2) :
    ‖iteratedFDeriv ℝ i (hamX w) v‖ ≤ hamCk k * ‖w‖ :=
  (Classical.choose_spec (exists_iteratedFDeriv_hamX_bound k)).2 w i hi v

/-! ### Derivatives of the identity and of compositions -/

theorem norm_iteratedFDeriv_fun_id_le_one {i : ℕ} (hi : 1 ≤ i) (x : R2) :
    ‖iteratedFDeriv ℝ i (fun y : R2 => y) x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hid : (fderiv ℝ fun y : R2 => y) = fun _ => ContinuousLinearMap.id ℝ R2 := by
    funext y; simp
  rw [← norm_iteratedFDeriv_fderiv, hid]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- **`C^n` distance of a composition to the identity.** If the derivatives of orders `≤ n` of
`F − id` and `G − id` are bounded by `L a` and `L b`, with `0 ≤ L` and `b ≤ 1`, then
`‖D^n(F ∘ G − id)‖ ≤ n! (L a) (1 + L)^n + L b`. -/
theorem norm_iteratedFDeriv_comp_sub_id_le {F G : R2 → R2} {n : ℕ} (hF : ContDiff ℝ n F)
    (hG : ContDiff ℝ n G) {L a b : ℝ} (hL : 0 ≤ L) (hb : b ≤ 1)
    (hFa : ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i (fun y => F y - y) y‖ ≤ L * a)
    (hGb : ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i (fun y => G y - y) y‖ ≤ L * b) (x : R2) :
    ‖iteratedFDeriv ℝ n (fun y => F (G y) - y) x‖ ≤ n ! * (L * a) * (1 + L) ^ n + L * b := by
  have hF' : ContDiff ℝ n (fun y => F y - y) := hF.sub contDiff_id
  have hG' : ContDiff ℝ n (fun y => G y - y) := hG.sub contDiff_id
  have he : (fun y => F (G y) - y) = (fun y => F y - y) ∘ G + (fun y => G y - y) := by
    funext y; simp
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i G x‖ ≤ (1 + L) ^ i := by
    intro i hi1 hin
    have hGi : ContDiff ℝ i (fun y => G y - y) := hG'.of_le (by exact_mod_cast hin)
    have hG2 : G = (fun y => G y - y) + fun y => y := by funext y; simp
    calc ‖iteratedFDeriv ℝ i G x‖
        = ‖iteratedFDeriv ℝ i (fun y => G y - y) x + iteratedFDeriv ℝ i (fun y => y) x‖ := by
          conv_lhs => rw [hG2]
          rw [iteratedFDeriv_add_apply (f := fun y => G y - y) (g := fun y : R2 => y)
            hGi.contDiffAt contDiff_id.contDiffAt]
      _ ≤ L * b + 1 := (norm_add_le _ _).trans
          (add_le_add (hGb i hin x) (norm_iteratedFDeriv_fun_id_le_one hi1 x))
      _ ≤ 1 + L := by nlinarith
      _ ≤ (1 + L) ^ i := le_self_pow₀ (by linarith) (by omega)
  rw [he, iteratedFDeriv_add_apply (hF'.comp hG).contDiffAt hG'.contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hGb n le_rfl x))
  exact norm_iteratedFDeriv_comp_le hF' hG le_rfl x (fun i hi => hFa i hi (G x)) hD

/-! ### The flows of the Hamiltonian fields under E4′ -/

section Flows

variable {hE4 : FlowStatement} (hS : FlowSmoothStatement)
include hS

/-- The E4 flows of the Hamiltonian fields are `C^∞`. -/
theorem contDiff_infty_hamFlow (w : Fin 5 → ℝ) (t : ℝ) : ContDiff ℝ ∞ (hamFlow hE4 w t) :=
  (FlowSmoothStatement.of_isFlow (hS := hS) (contDiff_hamX w) (hasCompactSupport_hamX w)
    (trace_fderiv_hamX w) (isFlow_hamFlow w)).1 t

/-- **`C^k` bound on the flows**: `‖D^i(φ_t − id)‖ ≤ max (C k) 1 · hamCk k ‖w‖` for `i ≤ k`,
`|t| ≤ 1` and `hamCk k ‖w‖ ≤ 1` (the case `i = 0` is the displacement bound). -/
theorem norm_iteratedFDeriv_hamFlow_sub_le {k : ℕ} (w : Fin 5 → ℝ) (hw : hamCk k * ‖w‖ ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) {i : ℕ} (hi : i ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ i (fun y => hamFlow hE4 w t y - y) x‖ ≤
      max (hS.const k) 1 * (hamCk k * ‖w‖) := by
  have hM0 : 0 ≤ hamCk k * ‖w‖ := mul_nonneg (hamCk_nonneg k) (norm_nonneg w)
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [norm_iteratedFDeriv_zero]
    have h0 : ∀ v, ‖hamX w v‖ ≤ hamCk k * ‖w‖ := fun v => by
      simpa [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_hamX_le w (Nat.zero_le k) v
    calc ‖hamFlow hE4 w t x - x‖ ≤ hamCk k * ‖w‖ * |t| :=
          (isFlow_hamFlow w).norm_apply_sub_le h0 t x
      _ ≤ 1 * (hamCk k * ‖w‖) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
  · have hb := (FlowSmoothStatement.of_isFlow (hS := hS) (contDiff_hamX w)
      (hasCompactSupport_hamX w) (trace_fderiv_hamX w) (isFlow_hamFlow (hE4 := hE4) w)).2 k
      (hamCk k * ‖w‖) hw (fun j hj v => norm_iteratedFDeriv_hamX_le w hj v) t ht i hi1 hi x
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)

/-- The same bound, for a coefficient `w` with `‖w‖ ≤ |d|` and `hamCk k |d| ≤ 1`. -/
theorem norm_iteratedFDeriv_hamFlow_sub_le' {k : ℕ} {w : Fin 5 → ℝ} {d : ℝ} (hwd : ‖w‖ ≤ |d|)
    (hd : hamCk k * |d| ≤ 1) {t : ℝ} (ht : |t| ≤ 1) (i : ℕ) (hi : i ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ i (fun y => hamFlow hE4 w t y - y) x‖ ≤
      max (hS.const k) 1 * (hamCk k * |d|) := by
  have h := mul_le_mul_of_nonneg_left hwd (hamCk_nonneg k)
  refine (norm_iteratedFDeriv_hamFlow_sub_le hS w (h.trans hd) ht hi x).trans ?_
  exact mul_le_mul_of_nonneg_left h ((le_max_right _ _).trans' zero_le_one)

end Flows

/-! ### The unit-scale factor -/

section Khat

variable {hE4 : FlowStatement} (hS : FlowSmoothStatement)
include hS

/-- **`K̂` is `C^∞`.** -/
theorem contDiff_infty_Khat (d : ℝ) (θ : FactorParam) : ContDiff ℝ ∞ (Khat hE4 d θ) :=
  (contDiff_infty_hamFlow hS _ 1).comp (contDiff_infty_hamFlow hS _ 1)

/-- **`K̂⁻¹` is `C^∞`.** -/
theorem contDiff_infty_KhatInv (d : ℝ) (θ : FactorParam) : ContDiff ℝ ∞ (KhatInv hE4 d θ) :=
  (contDiff_infty_hamFlow hS _ (-1)).comp (contDiff_infty_hamFlow hS _ (-1))

/-- The constant of `exists_norm_iteratedFDeriv_Khat_sub_le`. -/
noncomputable def khatCk (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (j ! * max (hS.const k) 1 * (1 + max (hS.const k) 1) ^ j + max (hS.const k) 1)

theorem khatCk_nonneg (k : ℕ) : 0 ≤ khatCk hS k := by
  have hL : 0 ≤ max (hS.const k) 1 := (le_max_right _ _).trans' zero_le_one
  exact Finset.sum_nonneg fun j _ => by positivity

/-- Composition of two flows at times `t₁`, `t₂` with `|tᵢ| ≤ 1`. -/
theorem norm_iteratedFDeriv_hamFlow_comp_sub_le {k : ℕ} {w₁ w₂ : Fin 5 → ℝ} {d : ℝ}
    (h₁ : ‖w₁‖ ≤ |d|) (h₂ : ‖w₂‖ ≤ |d|) (hd : hamCk k * |d| ≤ 1) {t₁ t₂ : ℝ}
    (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => hamFlow hE4 w₁ t₁ (hamFlow hE4 w₂ t₂ y) - y) x‖ ≤
      khatCk hS k * (hamCk k * |d|) := by
  set L := max (hS.const k) 1
  set a := hamCk k * |d|
  have hL : 0 ≤ L := (le_max_right _ _).trans' zero_le_one
  have ha : 0 ≤ a := mul_nonneg (hamCk_nonneg k) (abs_nonneg d)
  have h := norm_iteratedFDeriv_comp_sub_id_le (n := j)
    ((contDiff_infty_hamFlow (hE4 := hE4) hS w₁ t₁).of_le (by exact_mod_cast le_top))
    ((contDiff_infty_hamFlow (hE4 := hE4) hS w₂ t₂).of_le (by exact_mod_cast le_top)) hL hd
    (fun i hi y => norm_iteratedFDeriv_hamFlow_sub_le' hS h₁ hd ht₁ i (hi.trans hj) y)
    (fun i hi y => norm_iteratedFDeriv_hamFlow_sub_le' hS h₂ hd ht₂ i (hi.trans hj) y) x
  refine h.trans ?_
  have hterm : (j ! * (L * a) * (1 + L) ^ j + L * a) = (j ! * L * (1 + L) ^ j + L) * a := by ring
  rw [hterm]
  refine mul_le_mul_of_nonneg_right ?_ ha
  exact Finset.single_le_sum (f := fun j => (j ! * L * (1 + L) ^ j + L))
    (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- **`C^k` closeness of `K̂` to the identity, linear in the amplitude**: for `θ` in the cube,
`hamCk k |d| ≤ 1` and `j ≤ k`, `‖D^j(K̂ − id)‖ ≤ khatCk k · hamCk k · |d|`. -/
theorem norm_iteratedFDeriv_Khat_sub_le {k : ℕ} (d : ℝ) {θ : FactorParam}
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : hamCk k * |d| ≤ 1) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => Khat hE4 d θ y - y) x‖ ≤ khatCk hS k * (hamCk k * |d|) :=
  norm_iteratedFDeriv_hamFlow_comp_sub_le hS (norm_smul_bPart_le d hθ) (norm_smul_ePart_le d hθ)
    hd (by norm_num) (by norm_num) hj x

/-- The same for `K̂⁻¹`. -/
theorem norm_iteratedFDeriv_KhatInv_sub_le {k : ℕ} (d : ℝ) {θ : FactorParam}
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : hamCk k * |d| ≤ 1) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => KhatInv hE4 d θ y - y) x‖ ≤ khatCk hS k * (hamCk k * |d|) :=
  norm_iteratedFDeriv_hamFlow_comp_sub_le hS (norm_smul_ePart_le d hθ) (norm_smul_bPart_le d hθ)
    hd (by norm_num) (by norm_num) hj x

end Khat

end TorusEoA

import TorusEoA.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Control near the vertices of a slow path

Abstract, deterministic form of `lem:local` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L976–1006).

In moving coordinates centred at the reference vertices, a segment of a slow path is a
composite `chainMap φ j = φ (j-1) ∘ ⋯ ∘ φ 0` of maps `φ i : ℝ² → ℝ²` fixing `0`, with
second derivatives `≤ C₂` on a chart ball of radius `ρ₀`. Write `A i = D(φ i)(0)` and
`segProd A i j = A (j-1) ∘ ⋯ ∘ A i`. The paper bounds every product of one-step derivatives
at the reference vertices by `M' = M²`; here this is the hypothesis `‖segProd A i j‖ ≤ M'`
for `i ≤ j ≤ m`.

Under the polynomial smallness condition `4 m C₂ M'³ ‖y‖ ≤ 1` (and `2 M' ‖y‖ ≤ ρ₀`, so the
chart radius is respected) we prove, for every `j ≤ m`,
* `‖chainMap φ j y - segProd A 0 j y‖ ≤ ‖y‖` and `‖chainMap φ j y‖ ≤ 2 M' ‖y‖`;
* `‖D(chainMap φ j)(y) - segProd A 0 j‖ ≤ 1` and `‖D(chainMap φ j)(y)‖ ≤ 2 M'`;
* `‖D²(chainMap φ j)(y)‖ ≤ 8 m C₂ M'³`;
* on the ball of radius `r` obeying the same condition, `chainMap φ j` is `2 M'`-Lipschitz.

The proof is the discrete variation of constants formula: for `z (j+1) = A j · z j + w j`,
`z k - P_{0,k} z 0 = ∑_{j<k} P_{j+1,k} w j`, used in the telescoping form
`lc_drift_bound`. It replaces the paper's conjugated coordinates `v_i`.
-/

namespace TorusEoA

open ContinuousLinearMap

/-! ### Products of linear maps along a segment -/

/-- `segProd A i j = A (j-1) ∘ ⋯ ∘ A i` for `i ≤ j`, and the identity for `j ≤ i`. -/
noncomputable def segProd (A : ℕ → R2 →L[ℝ] R2) (i : ℕ) : ℕ → R2 →L[ℝ] R2
  | 0 => ContinuousLinearMap.id ℝ R2
  | j + 1 => if i ≤ j then (A j).comp (segProd A i j) else ContinuousLinearMap.id ℝ R2

lemma segProd_self (A : ℕ → R2 →L[ℝ] R2) (i : ℕ) :
    segProd A i i = ContinuousLinearMap.id ℝ R2 := by
  cases i with
  | zero => rfl
  | succ k => simp [segProd]

lemma segProd_succ (A : ℕ → R2 →L[ℝ] R2) {i j : ℕ} (h : i ≤ j) :
    segProd A i (j + 1) = (A j).comp (segProd A i j) := by
  simp [segProd, h]

lemma segProd_succ_left (A : ℕ → R2 →L[ℝ] R2) {j k : ℕ} (h : j < k) :
    segProd A j k = (segProd A (j + 1) k).comp (A j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [segProd_succ A h'.le, ih h', segProd_succ A (Nat.succ_le_of_lt h'), comp_assoc]
    · rw [segProd_succ A le_rfl, segProd_self, segProd_self, comp_id, id_comp]

/-! ### Linear actions by post-composition -/

/-- An action of `R2 →L R2` on a normed space `E` by norm-nonincreasing linear maps,
multiplicative and unital. Post-composition on `R2`, `R2 →L R2` and
`R2 →L R2 →L R2` are the instances used below. -/
def IsPostAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : (R2 →L[ℝ] R2) → E →L[ℝ] E) : Prop :=
  (∀ a b, act (a.comp b) = (act a).comp (act b)) ∧
    act (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ E ∧ ∀ a, ‖act a‖ ≤ ‖a‖

lemma isPostAction_self : IsPostAction (E := R2) (fun a => a) :=
  ⟨fun _ _ => rfl, rfl, fun _ => le_rfl⟩

/-- Lifting an action on `E` to post-composition on `X →L E`. -/
lemma IsPostAction.lift {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {act : (R2 →L[ℝ] R2) → E →L[ℝ] E} (h : IsPostAction act) :
    IsPostAction (E := X →L[ℝ] E) (fun a => compL ℝ X E E (act a)) := by
  obtain ⟨hc, hi, hn⟩ := h
  refine ⟨fun a b => ?_, ?_, fun a => ?_⟩
  · ext z : 1
    simp [hc, comp_assoc]
  · ext z : 1
    simp [hi]
  · refine opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [compL_apply]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hn a) (norm_nonneg _))

/-- **Discrete variation of constants**, telescoping form: if `z (j+1) = A j · z j + w j`,
all segment products ending at `k` have norm `≤ M'` and `‖w j‖ ≤ W` for `j < k`, then
`z k` differs from `P_{0,k} · z 0` by at most `k M' W`. -/
lemma lc_drift_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : (R2 →L[ℝ] R2) → E →L[ℝ] E} (hact : IsPostAction act)
    (A : ℕ → R2 →L[ℝ] R2) (z w : ℕ → E) (hz : ∀ j, z (j + 1) = act (A j) (z j) + w j)
    (k : ℕ) (M' W : ℝ) (hw : ∀ j < k, ‖w j‖ ≤ W) (hP : ∀ j ≤ k, ‖segProd A j k‖ ≤ M') :
    ‖z k - act (segProd A 0 k) (z 0)‖ ≤ k * (M' * W) := by
  obtain ⟨hc, hi, hn⟩ := hact
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hP k le_rfl)
  have key : ∀ j ≤ k,
      ‖act (segProd A j k) (z j) - act (segProd A 0 k) (z 0)‖ ≤ j * (M' * W) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjk : j < k := hj
      have h1 : act (segProd A (j + 1) k) (z (j + 1)) =
          act (segProd A j k) (z j) + act (segProd A (j + 1) k) (w j) := by
        rw [hz, map_add, segProd_succ_left A hjk, hc, comp_apply]
      have h2 : ‖act (segProd A (j + 1) k) (w j)‖ ≤ M' * W :=
        calc ‖act (segProd A (j + 1) k) (w j)‖
            ≤ ‖act (segProd A (j + 1) k)‖ * ‖w j‖ := le_opNorm _ _
          _ ≤ M' * W := mul_le_mul ((hn _).trans (hP _ hj)) (hw j hjk) (norm_nonneg _) hM'
      have h3 := ih hjk.le
      rw [h1]
      calc ‖act (segProd A j k) (z j) + act (segProd A (j + 1) k) (w j) -
              act (segProd A 0 k) (z 0)‖
          = ‖(act (segProd A j k) (z j) - act (segProd A 0 k) (z 0)) +
              act (segProd A (j + 1) k) (w j)‖ := by rw [add_sub_right_comm]
        _ ≤ ‖act (segProd A j k) (z j) - act (segProd A 0 k) (z 0)‖ +
              ‖act (segProd A (j + 1) k) (w j)‖ := norm_add_le _ _
        _ ≤ j * (M' * W) + M' * W := add_le_add h3 h2
        _ = ((j + 1 : ℕ) : ℝ) * (M' * W) := by push_cast; ring
  have := key k le_rfl
  rwa [segProd_self, hi, id_apply] at this

/-! ### One-step Taylor estimates -/

lemma lc_fderiv_sub_le {φ : R2 → R2} (hφ : ContDiff ℝ 2 φ) {C₂ ρ₀ : ℝ}
    (hC : ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂) {x : R2} (hx : ‖x‖ ≤ ρ₀) :
    ‖fderiv ℝ φ x - fderiv ℝ φ 0‖ ≤ C₂ * ‖x‖ := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (convex_closedBall (0 : R2) ρ₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z hz => hC z (mem_closedBall_zero_iff.1 hz))
    (Metric.mem_closedBall_self ((norm_nonneg x).trans hx)) (mem_closedBall_zero_iff.2 hx)
  simpa using h

lemma lc_taylor_le {φ : R2 → R2} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = 0) {C₂ ρ₀ : ℝ}
    (hC₂ : 0 ≤ C₂)
    (hC : ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂) {x : R2} (hx : ‖x‖ ≤ ρ₀) :
    ‖φ x - fderiv ℝ φ 0 x‖ ≤ C₂ * ‖x‖ ^ 2 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h := (convex_closedBall (0 : R2) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ φ 0) (C := C₂ * ‖x‖) (fun z _ => hd z)
    (fun z hz => (lc_fderiv_sub_le hφ hC ((mem_closedBall_zero_iff.1 hz).trans hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hC₂))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [sq, ← mul_assoc]
  simpa [hφ0] using h

/-! ### The composite map along a segment -/

/-- `chainMap φ j = φ (j-1) ∘ ⋯ ∘ φ 0`. -/
def chainMap (φ : ℕ → R2 → R2) : ℕ → R2 → R2
  | 0 => fun y => y
  | j + 1 => fun y => φ j (chainMap φ j y)

lemma contDiff_chainMap {φ : ℕ → R2 → R2} (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (j : ℕ) :
    ContDiff ℝ 2 (chainMap φ j) := by
  induction j with
  | zero => exact contDiff_id
  | succ j ih => exact (hφ j).comp ih

lemma fderiv_chainMap_succ {φ : ℕ → R2 → R2} (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (j : ℕ) (y : R2) :
    fderiv ℝ (chainMap φ (j + 1)) y =
      (fderiv ℝ (φ j) (chainMap φ j y)).comp (fderiv ℝ (chainMap φ j) y) := by
  have : chainMap φ (j + 1) = φ j ∘ chainMap φ j := rfl
  rw [this, fderiv_comp y ((hφ j).differentiable (by norm_num) _)
    ((contDiff_chainMap hφ j).differentiable (by norm_num) _)]

lemma one_le_of_segProd_le {A : ℕ → R2 →L[ℝ] R2} {M' : ℝ} (h : ‖segProd A 0 0‖ ≤ M') :
    1 ≤ M' := by
  have : ‖segProd A 0 0‖ = 1 := by rw [segProd_self]; exact norm_id
  linarith

/-- The arithmetic consequence of the smallness condition used at every time `j ≤ m`. -/
lemma lc_small {m j : ℕ} (hj : j ≤ m) {C₂ M' r : ℝ} (hC₂ : 0 ≤ C₂) (hM : 1 ≤ M') (hr : 0 ≤ r)
    (hy : 4 * m * C₂ * M' ^ 3 * r ≤ 1) : 4 * j * C₂ * M' ^ 3 * r ≤ 1 := by
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  refine le_trans ?_ hy
  have : 0 ≤ C₂ * M' ^ 3 * r := by positivity
  nlinarith

section Main

variable {φ : ℕ → R2 → R2} {m : ℕ} {C₂ ρ₀ M' : ℝ}

/-- **`lem:local`, positions.** Along the segment, the true orbit of a point `y` near the
reference vertex stays within `‖y‖` of its linearization `segProd A 0 j y`; in particular
it stays in the ball of radius `2 M' ‖y‖`. -/
theorem localControl_pos (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hC₂ : 0 ≤ C₂)
    (hD2 : ∀ i < m, ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ (φ i)) y‖ ≤ C₂)
    (hP : ∀ i j, i ≤ j → j ≤ m → ‖segProd (fun i => fderiv ℝ (φ i) 0) i j‖ ≤ M')
    {y : R2} (hyρ : 2 * M' * ‖y‖ ≤ ρ₀) (hy : 4 * m * C₂ * M' ^ 3 * ‖y‖ ≤ 1) :
    ∀ j ≤ m, ‖chainMap φ j y - segProd (fun i => fderiv ℝ (φ i) 0) 0 j y‖ ≤ ‖y‖ ∧
      ‖chainMap φ j y‖ ≤ 2 * M' * ‖y‖ := by
  set A : ℕ → R2 →L[ℝ] R2 := fun i => fderiv ℝ (φ i) 0 with hA
  have hM : 1 ≤ M' := one_le_of_segProd_le (hP 0 0 le_rfl (Nat.zero_le _))
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hw : ∀ i < j, ‖φ i (chainMap φ i y) - A i (chainMap φ i y)‖ ≤
      C₂ * (2 * M' * ‖y‖) ^ 2 := by
    intro i hi
    have hx := (ih i hi (by omega)).2
    refine (lc_taylor_le (hφ i) (hφ0 i) hC₂ (hD2 i (by omega)) (hx.trans hyρ)).trans ?_
    gcongr
  have hd := lc_drift_bound isPostAction_self A (fun i => chainMap φ i y)
    (fun i => φ i (chainMap φ i y) - A i (chainMap φ i y))
    (fun i => by simp [chainMap]) j M' _ hw (fun i hi => hP i j hi hj)
  simp only [chainMap] at hd
  have hs := lc_small hj hC₂ hM (norm_nonneg y) hy
  have h1 : ‖chainMap φ j y - segProd A 0 j y‖ ≤ ‖y‖ := by
    refine hd.trans ?_
    have : (j : ℝ) * (M' * (C₂ * (2 * M' * ‖y‖) ^ 2)) =
        (4 * j * C₂ * M' ^ 3 * ‖y‖) * ‖y‖ := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_eq (one_mul _)
  refine ⟨h1, ?_⟩
  have hPy : ‖segProd A 0 j y‖ ≤ M' * ‖y‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hP 0 j (Nat.zero_le _) hj) (norm_nonneg _))
  calc ‖chainMap φ j y‖ = ‖segProd A 0 j y + (chainMap φ j y - segProd A 0 j y)‖ := by
        rw [add_sub_cancel]
    _ ≤ M' * ‖y‖ + ‖y‖ := (norm_add_le _ _).trans (add_le_add hPy h1)
    _ ≤ 2 * M' * ‖y‖ := by nlinarith [norm_nonneg y]

/-- **`lem:local`, first derivatives.** The derivative of the segment map at `y` is within `1`
of the linear product `segProd A 0 j`; in particular it has norm `≤ 2 M'`. -/
theorem localControl_deriv (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hC₂ : 0 ≤ C₂)
    (hD2 : ∀ i < m, ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ (φ i)) y‖ ≤ C₂)
    (hP : ∀ i j, i ≤ j → j ≤ m → ‖segProd (fun i => fderiv ℝ (φ i) 0) i j‖ ≤ M')
    {y : R2} (hyρ : 2 * M' * ‖y‖ ≤ ρ₀) (hy : 4 * m * C₂ * M' ^ 3 * ‖y‖ ≤ 1) :
    ∀ j ≤ m, ‖fderiv ℝ (chainMap φ j) y - segProd (fun i => fderiv ℝ (φ i) 0) 0 j‖ ≤ 1 ∧
      ‖fderiv ℝ (chainMap φ j) y‖ ≤ 2 * M' := by
  set A : ℕ → R2 →L[ℝ] R2 := fun i => fderiv ℝ (φ i) 0 with hA
  have hM : 1 ≤ M' := one_le_of_segProd_le (hP 0 0 le_rfl (Nat.zero_le _))
  have hM0 : 0 ≤ M' := by linarith
  have hpos := localControl_pos hφ hφ0 hC₂ hD2 hP hyρ hy
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hw : ∀ i < j,
      ‖(fderiv ℝ (φ i) (chainMap φ i y) - A i).comp (fderiv ℝ (chainMap φ i) y)‖ ≤
        (C₂ * (2 * M' * ‖y‖)) * (2 * M') := by
    intro i hi
    have hx := (hpos i (by omega)).2
    refine (opNorm_comp_le _ _).trans (mul_le_mul ?_ (ih i hi (by omega)).2 (norm_nonneg _)
      (mul_nonneg hC₂ (by nlinarith [norm_nonneg y])))
    exact (lc_fderiv_sub_le (hφ i) (hD2 i (by omega)) (hx.trans hyρ)).trans (by gcongr)
  have hd := lc_drift_bound (isPostAction_self.lift (X := R2)) A
    (fun i => fderiv ℝ (chainMap φ i) y)
    (fun i => (fderiv ℝ (φ i) (chainMap φ i y) - A i).comp (fderiv ℝ (chainMap φ i) y))
    (fun i => by
      rw [fderiv_chainMap_succ hφ, compL_apply, ← add_comp, add_sub_cancel])
    j M' _ hw (fun i hi => hP i j hi hj)
  have h0 : fderiv ℝ (chainMap φ 0) y = ContinuousLinearMap.id ℝ R2 := fderiv_fun_id
  simp only [h0, compL_apply, comp_id] at hd
  have hs := lc_small hj hC₂ hM (norm_nonneg y) hy
  have h1 : ‖fderiv ℝ (chainMap φ j) y - segProd A 0 j‖ ≤ 1 := by
    refine hd.trans ?_
    have : (j : ℝ) * (M' * (C₂ * (2 * M' * ‖y‖) * (2 * M'))) =
        4 * j * C₂ * M' ^ 3 * ‖y‖ := by ring
    rw [this]
    exact hs
  refine ⟨h1, ?_⟩
  calc ‖fderiv ℝ (chainMap φ j) y‖
      = ‖segProd A 0 j + (fderiv ℝ (chainMap φ j) y - segProd A 0 j)‖ := by
        rw [add_sub_cancel]
    _ ≤ M' + 1 := (norm_add_le _ _).trans (add_le_add (hP 0 j (Nat.zero_le _) hj) h1)
    _ ≤ 2 * M' := by linarith

/-- **`lem:local`, second derivatives.** The Hessian of the segment map at `y` has norm
`≤ 8 m C₂ M'³`. -/
theorem localControl_deriv2 (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hC₂ : 0 ≤ C₂)
    (hD2 : ∀ i < m, ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ (φ i)) y‖ ≤ C₂)
    (hP : ∀ i j, i ≤ j → j ≤ m → ‖segProd (fun i => fderiv ℝ (φ i) 0) i j‖ ≤ M')
    {y : R2} (hyρ : 2 * M' * ‖y‖ ≤ ρ₀) (hy : 4 * m * C₂ * M' ^ 3 * ‖y‖ ≤ 1) :
    ∀ j ≤ m, ‖fderiv ℝ (fderiv ℝ (chainMap φ j)) y‖ ≤ 8 * m * C₂ * M' ^ 3 := by
  set A : ℕ → R2 →L[ℝ] R2 := fun i => fderiv ℝ (φ i) 0 with hA
  have hM : 1 ≤ M' := one_le_of_segProd_le (hP 0 0 le_rfl (Nat.zero_le _))
  have hM0 : 0 ≤ M' := by linarith
  have hpos := localControl_pos hφ hφ0 hC₂ hD2 hP hyρ hy
  have hder := localControl_deriv hφ hφ0 hC₂ hD2 hP hyρ hy
  have hact := isPostAction_self.lift (X := R2)
  set K : ℝ := 8 * m * C₂ * M' ^ 3 with hK_def
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) hC₂) (pow_nonneg hM0 3)
  -- The recursion for the Hessians, applied to a fixed vector `u`.
  have hrec : ∀ i (u : R2), fderiv ℝ (fderiv ℝ (chainMap φ (i + 1))) y u =
      (A i).comp (fderiv ℝ (fderiv ℝ (chainMap φ i)) y u) +
        ((fderiv ℝ (φ i) (chainMap φ i y) - A i).comp (fderiv ℝ (fderiv ℝ (chainMap φ i)) y u) +
          (fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y) (fderiv ℝ (chainMap φ i) y u)).comp
            (fderiv ℝ (chainMap φ i) y)) := by
    intro i u
    have hfun : fderiv ℝ (chainMap φ (i + 1)) = fun z =>
        (fderiv ℝ (φ i) (chainMap φ i z)).comp (fderiv ℝ (chainMap φ i) z) :=
      funext (fderiv_chainMap_succ hφ i)
    have hc : HasFDerivAt (fun z => fderiv ℝ (φ i) (chainMap φ i z))
        ((fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y)).comp (fderiv ℝ (chainMap φ i) y)) y :=
      (((hφ i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
        _).hasFDerivAt.comp y
        ((contDiff_chainMap hφ i).differentiable (by norm_num) y).hasFDerivAt
    have hdd : HasFDerivAt (fderiv ℝ (chainMap φ i))
        (fderiv ℝ (fderiv ℝ (chainMap φ i)) y) y :=
      (((contDiff_chainMap hφ i).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) y).hasFDerivAt
    rw [hfun, (hc.clm_comp hdd).fderiv]
    simp only [add_apply, comp_apply, compL_apply, flip_apply]
    rw [← add_assoc, ← add_comp, add_sub_cancel]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hs := lc_small hj hC₂ hM (norm_nonneg y) hy
  have hX : 4 * j * C₂ * M' ^ 2 * ‖y‖ ≤ 1 := by
    have h0 : 0 ≤ 4 * j * C₂ * M' ^ 2 * ‖y‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₂) (by positivity)) (norm_nonneg _)
    calc _ ≤ (4 * j * C₂ * M' ^ 2 * ‖y‖) * M' := le_mul_of_one_le_right h0 hM
      _ = 4 * j * C₂ * M' ^ 3 * ‖y‖ := by ring
      _ ≤ 1 := hs
  have hj4 : 4 * j * C₂ * M' ^ 3 ≤ K / 2 := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have : 0 ≤ C₂ * M' ^ 3 := mul_nonneg hC₂ (pow_nonneg hM0 3)
    rw [hK_def]
    nlinarith
  refine opNorm_le_bound _ hK fun u => ?_
  have hW : ∀ i < j,
      ‖(fderiv ℝ (φ i) (chainMap φ i y) - A i).comp (fderiv ℝ (fderiv ℝ (chainMap φ i)) y u) +
          (fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y) (fderiv ℝ (chainMap φ i) y u)).comp
            (fderiv ℝ (chainMap φ i) y)‖ ≤
        (C₂ * (2 * M' * ‖y‖) * K + 2 * M' * (C₂ * (2 * M'))) * ‖u‖ := by
    intro i hi
    have hx := (hpos i (by omega)).2
    have hD := (hder i (by omega)).2
    have hH := ih i hi (by omega)
    have hB : ‖fderiv ℝ (φ i) (chainMap φ i y) - A i‖ ≤ C₂ * (2 * M' * ‖y‖) :=
      (lc_fderiv_sub_le (hφ i) (hD2 i (by omega)) (hx.trans hyρ)).trans (by gcongr)
    have hQ : ‖fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y)‖ ≤ C₂ :=
      hD2 i (by omega) _ (hx.trans hyρ)
    have hHu : ‖fderiv ℝ (fderiv ℝ (chainMap φ i)) y u‖ ≤ K * ‖u‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    have hDu : ‖fderiv ℝ (chainMap φ i) y u‖ ≤ 2 * M' * ‖u‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have hQu : ‖fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y) (fderiv ℝ (chainMap φ i) y u)‖ ≤
        C₂ * (2 * M' * ‖u‖) :=
      (le_opNorm _ _).trans (mul_le_mul hQ hDu (norm_nonneg _) hC₂)
    have hBn : 0 ≤ C₂ * (2 * M' * ‖y‖) := mul_nonneg hC₂ (by nlinarith [norm_nonneg y])
    have hun := norm_nonneg u
    calc _ ≤ ‖(fderiv ℝ (φ i) (chainMap φ i y) - A i).comp
              (fderiv ℝ (fderiv ℝ (chainMap φ i)) y u)‖ +
            ‖(fderiv ℝ (fderiv ℝ (φ i)) (chainMap φ i y) (fderiv ℝ (chainMap φ i) y u)).comp
              (fderiv ℝ (chainMap φ i) y)‖ := norm_add_le _ _
      _ ≤ C₂ * (2 * M' * ‖y‖) * (K * ‖u‖) + C₂ * (2 * M' * ‖u‖) * (2 * M') :=
          add_le_add ((opNorm_comp_le _ _).trans (mul_le_mul hB hHu (norm_nonneg _) hBn))
            ((opNorm_comp_le _ _).trans (mul_le_mul hQu hD (norm_nonneg _)
              (mul_nonneg hC₂ (by nlinarith))))
      _ = (C₂ * (2 * M' * ‖y‖) * K + 2 * M' * (C₂ * (2 * M'))) * ‖u‖ := by ring
  have hd := lc_drift_bound hact A (fun i => fderiv ℝ (fderiv ℝ (chainMap φ i)) y u) _
    (fun i => by rw [hrec, compL_apply]) j M' _ hW (fun i hi => hP i j hi hj)
  have h0 : fderiv ℝ (fderiv ℝ (chainMap φ 0)) y = 0 := by
    have : fderiv ℝ (chainMap φ 0) = fun _ => ContinuousLinearMap.id ℝ R2 :=
      funext fun z => fderiv_fun_id
    rw [this, fderiv_const_apply]
  simp only [h0, zero_apply, map_zero, sub_zero] at hd
  refine hd.trans ?_
  calc (j : ℝ) * (M' * ((C₂ * (2 * M' * ‖y‖) * K + 2 * M' * (C₂ * (2 * M'))) * ‖u‖))
      = ((4 * j * C₂ * M' ^ 2 * ‖y‖) / 2 * K + 4 * j * C₂ * M' ^ 3) * ‖u‖ := by ring
    _ ≤ (1 / 2 * K + K / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hK) hj4) (norm_nonneg _)
    _ = K * ‖u‖ := by ring

/-- **`lem:local`, displacements.** On the ball of radius `r` (with `r` satisfying the same
smallness condition as `y` above), the segment map is `2 M'`-Lipschitz at every time `j ≤ m`:
a displacement of the segment's start changes every point along it by at most `2 M'` times
the displacement. -/
theorem localControl_lipschitz (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hC₂ : 0 ≤ C₂)
    (hD2 : ∀ i < m, ∀ y : R2, ‖y‖ ≤ ρ₀ → ‖fderiv ℝ (fderiv ℝ (φ i)) y‖ ≤ C₂)
    (hP : ∀ i j, i ≤ j → j ≤ m → ‖segProd (fun i => fderiv ℝ (φ i) 0) i j‖ ≤ M')
    {r : ℝ} (hrρ : 2 * M' * r ≤ ρ₀) (hr : 4 * m * C₂ * M' ^ 3 * r ≤ 1)
    {y y' : R2} (hy : ‖y‖ ≤ r) (hy' : ‖y'‖ ≤ r) :
    ∀ j ≤ m, ‖chainMap φ j y - chainMap φ j y'‖ ≤ 2 * M' * ‖y - y'‖ := by
  intro j hj
  have hM : 1 ≤ M' := one_le_of_segProd_le (hP 0 0 le_rfl (Nat.zero_le _))
  have hM0 : 0 ≤ M' := by linarith
  have hc : 0 ≤ 4 * m * C₂ * M' ^ 3 :=
    mul_nonneg (mul_nonneg (by positivity) hC₂) (pow_nonneg hM0 3)
  have hbound : ∀ z ∈ Metric.closedBall (0 : R2) r, ‖fderiv ℝ (chainMap φ j) z‖ ≤ 2 * M' := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    exact (localControl_deriv hφ hφ0 hC₂ hD2 hP
      ((mul_le_mul_of_nonneg_left hz' (by linarith)).trans hrρ)
      ((mul_le_mul_of_nonneg_left hz' hc).trans hr) j hj).2
  exact (convex_closedBall (0 : R2) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (contDiff_chainMap hφ j).differentiable (by norm_num) z) hbound
    (mem_closedBall_zero_iff.2 hy') (mem_closedBall_zero_iff.2 hy)

end Main

end TorusEoA

import TorusEoA.SkewProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Trace

/-!
# Flows of compactly supported divergence-free fields (Assumption E4)

`T6_DESIGN.md`, §2. This file states the one external analytic input of milestone T6 and
proves, from Mathlib's ODE uniqueness theorem, the consequences that the design says must
be proved rather than assumed.

* `FlowStatement` (assumption E4): a compactly supported `C²` divergence-free vector field on
  `ℝ²` has a global flow whose time-`t` maps are `C²`, have Jacobian determinant `1`
  (Liouville) and satisfy the Gronwall bounds of the first and second variational equations.
* `ExternalTheorems` bundles E2 (`KingmanStatement`, `SkewProduct.lean`) and E4.
* `IsFlow X φ`: `φ` starts at the identity and solves `ẋ = X x` for all times and points.
  For a globally Lipschitz `X` (for example `C¹` with compact support,
  `ContDiff.lipschitzWith_of_hasCompactSupport`) we prove, with no assumption:
  - `IsFlow.eq_of_solution`, `IsFlow.unique`: uniqueness of flow lines and of the flow;
  - `IsFlow.apply_of_eq_zero`, `IsFlow.apply_of_notMem_support`: `φ t = id` off `support X`;
  - `IsFlow.add_apply`, `IsFlow.neg_apply_apply`, `IsFlow.apply_neg_apply`, `IsFlow.equiv`:
    the group law and `φ (-t) = (φ t)⁻¹`;
  - `IsFlow.apply_mem_support_iff`: invariance of `support X`;
  - `IsFlow.neg`: `t ↦ φ (-t)` is the flow of `-X`;
  - `IsFlow.apply_eq_of_solution_uIcc`: uniqueness on a time interval for solutions that only
    exist there;
  - `IsFlow.apply_eq_exp`, `IsFlow.apply_eq_add_smul`: on a region where `X w = A w`
    (resp. `X w = b`) and which contains the curve `τ ↦ exp(τA) v` (resp. `v + τ b`) for
    `τ` between `0` and `t`, the flow is `exp(tA) v` (resp. `v + t b`);
  - `IsFlow.dist_apply_le`: Gronwall continuity in the initial point and in the field;
  - `IsFlow.continuous_param`: joint continuity of `(p, x) ↦ φ p t x` for a family of
    Lipschitz fields depending uniformly continuously on a parameter `p`;
  - `IsFlow.norm_apply_sub_le`: displacement `‖φ t x - x‖ ≤ C |t|` when `‖X‖ ≤ C`.
* `exists_lipschitzWith_of_contDiff` and `FlowStatement.exists_isFlow` connect E4 to `IsFlow`.
-/

open Set

namespace TorusEoA

/-! ### The assumption -/

/-- **Assumption E4: flows of compactly supported divergence-free fields on `ℝ²`.**

Let `X : ℝ² → ℝ²` be `C²`, compactly supported, with divergence `tr DX = 0`. Then there is a
global flow `φ : ℝ → ℝ² → ℝ²` (`φ 0 = id`, `∂ₜ φ t x = X (φ t x)`) such that each time-`t`
map is `C²`, has Jacobian determinant `1`, and, whenever `‖DX‖ ≤ M₁` and `‖D²X‖ ≤ M₂`
everywhere,
* `‖Dφ_t(x) - I‖ ≤ |t| M₁ e^{|t| M₁}`,
* `‖D²φ_t(x)‖ ≤ |t| M₂ e^{2 |t| M₁}`.

Norms: `ℝ² = Fin 2 → ℝ` carries Mathlib's sup norm, `‖DX‖` and `‖Dφ_t - I‖` are the
corresponding operator norms, and `‖D²X‖`, `‖D²φ_t‖` are operator norms on
`ℝ² →L (ℝ² →L ℝ²)`, i.e. `sup_{‖v‖, ‖w‖ ≤ 1} ‖D²(·)[v][w]‖`.

**Why this is true (and standard).**
* Existence and uniqueness of the global flow: `X` is bounded and globally Lipschitz
  (Picard–Lindelöf; Hartman, *Ordinary Differential Equations*, Ch. II, Thm 1.1 and Ch. V).
* `φ_t ∈ C²`, and `A(t) = Dφ_t(x)`, `B(t) = D²φ_t(x)` are differentiable in `t` and solve the
  first and second variational equations `A' = DX(φ_t x) A`, `A(0) = I`, and
  `B'[v][w] = D²X(φ_t x)[A v][A w] + DX(φ_t x) B[v][w]`, `B(0) = 0` (Peano's differentiability
  theorem: Hartman, Ch. V, Thm 3.1 and Cor. 4.1; Arnold, *Ordinary Differential Equations*, §32).
* `det A(t) = 1`: Liouville's formula `(det A)' = tr(DX(φ_t x)) det A = 0`
  (Hartman, Ch. IV, Cor. 1.1).
* The bounds hold for any norm on `ℝ²` with the induced operator norms, since only
  submultiplicativity is used. For `t ≥ 0` (and `t ≤ 0` by applying this to `-X`):
  `‖A(t)‖ ≤ 1 + ∫₀ᵗ M₁ ‖A‖`, so `‖A(t)‖ ≤ e^{M₁ t}` (Gronwall), hence
  `‖A(t) - I‖ ≤ ∫₀ᵗ M₁ e^{M₁ τ} dτ = e^{M₁ t} - 1 ≤ M₁ t e^{M₁ t}`.
  For fixed `v, w`, `β = B[v][w]` solves `β' = DX β + g` with `‖g‖ ≤ M₂ e^{2 M₁ τ} ‖v‖ ‖w‖`, so
  `‖β(t)‖ ≤ ∫₀ᵗ e^{M₁ (t - τ)} M₂ e^{2 M₁ τ} dτ ‖v‖‖w‖ = M₂ e^{M₁ t} ∫₀ᵗ e^{M₁ τ} dτ ‖v‖‖w‖
  ≤ M₂ t e^{2 M₁ t} ‖v‖‖w‖`.

Uniqueness, the group law, inverses, `φ_t = id` off the support, the identification with
`exp(tA)` where `X` is linear, and continuity in the field are **not** assumed: they are proved
below from Mathlib's ODE uniqueness theorem. -/
def FlowStatement : Prop :=
  ∀ X : R2 → R2, ContDiff ℝ 2 X → HasCompactSupport X →
    (∀ x, LinearMap.trace ℝ R2 (fderiv ℝ X x : R2 →ₗ[ℝ] R2) = 0) →
    ∃ φ : ℝ → R2 → R2,
      (∀ x, φ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun τ => φ τ x) (X (φ t x)) t) ∧
      (∀ t, ContDiff ℝ 2 (φ t)) ∧
      (∀ t x, (fderiv ℝ (φ t) x).det = 1) ∧
      ∀ M₁ M₂ : ℝ, (∀ x, ‖fderiv ℝ X x‖ ≤ M₁) → (∀ x, ‖fderiv ℝ (fderiv ℝ X) x‖ ≤ M₂) →
        ∀ t x, ‖fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ R2‖ ≤ |t| * M₁ * Real.exp (|t| * M₁) ∧
               ‖fderiv ℝ (fderiv ℝ (φ t)) x‖ ≤ |t| * M₂ * Real.exp (2 * |t| * M₁)

/-- The external theorems assumed by the formalization: E2 (Kingman's subadditive ergodic
theorem, `SkewProduct.lean`) and E4 (`FlowStatement`). -/
structure ExternalTheorems : Prop where
  kingman : KingmanStatement
  flow : FlowStatement

/-! ### Flows of Lipschitz fields: consequences of ODE uniqueness -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ` is a global flow of the autonomous field `X`: `φ 0 = id` and every `t ↦ φ t x` solves
`ẋ = X x`. -/
structure IsFlow (X : E → E) (φ : ℝ → E → E) : Prop where
  zero : ∀ x, φ 0 x = x
  deriv : ∀ t x, HasDerivAt (fun τ => φ τ x) (X (φ t x)) t

namespace IsFlow

variable {X : E → E} {φ : ℝ → E → E} {K : NNReal}

/-- Uniqueness of flow lines: a global solution through `x` at time `0` is the flow line
of `x`. -/
theorem eq_of_solution (hX : LipschitzWith K X) (hφ : IsFlow X φ) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) {x : E} (h0 : γ 0 = x) : γ = fun t => φ t x :=
  ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (t₀ := 0)
    (fun _ => hX.lipschitzOnWith) (fun t => ⟨hγ t, trivial⟩)
    (fun t => ⟨hφ.deriv t x, trivial⟩) (by simp [h0, hφ.zero])

/-- A Lipschitz field has at most one flow. -/
theorem unique (hX : LipschitzWith K X) (hφ : IsFlow X φ) {ψ : ℝ → E → E} (hψ : IsFlow X ψ) :
    ψ = φ := by
  funext t x
  exact congrFun (hφ.eq_of_solution hX (hψ.deriv · x) (hψ.zero x)) t

/-- A zero of the field is fixed by the flow. -/
theorem apply_of_eq_zero (hX : LipschitzWith K X) (hφ : IsFlow X φ) {x : E} (hx : X x = 0)
    (t : ℝ) : φ t x = x :=
  (congrFun (hφ.eq_of_solution hX (γ := fun _ => x)
    (fun t => by simpa [hx] using hasDerivAt_const t x) rfl) t).symm

/-- **The flow is the identity off the support of the field.** -/
theorem apply_of_notMem_support (hX : LipschitzWith K X) (hφ : IsFlow X φ) {x : E}
    (hx : x ∉ Function.support X) (t : ℝ) : φ t x = x :=
  hφ.apply_of_eq_zero hX (Function.notMem_support.mp hx) t

/-- The flow is the identity off the closed support of the field. -/
theorem apply_of_notMem_tsupport (hX : LipschitzWith K X) (hφ : IsFlow X φ) {x : E}
    (hx : x ∉ tsupport X) (t : ℝ) : φ t x = x :=
  hφ.apply_of_notMem_support hX (fun h => hx (subset_tsupport X h)) t

/-- **Group law** `φ (s + t) = φ s ∘ φ t`. -/
theorem add_apply (hX : LipschitzWith K X) (hφ : IsFlow X φ) (s t : ℝ) (x : E) :
    φ (s + t) x = φ s (φ t x) :=
  congrFun (hφ.eq_of_solution hX (γ := fun s => φ (s + t) x)
    (fun s => (hφ.deriv (s + t) x).comp_add_const s t) (by simp)) s

/-- `φ (-t)` is a left inverse of `φ t`. -/
theorem neg_apply_apply (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) (x : E) :
    φ (-t) (φ t x) = x := by
  rw [← hφ.add_apply hX, neg_add_cancel, hφ.zero]

/-- `φ (-t)` is a right inverse of `φ t`. -/
theorem apply_neg_apply (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) (x : E) :
    φ t (φ (-t) x) = x := by
  rw [← hφ.add_apply hX, add_neg_cancel, hφ.zero]

/-- The time-`t` map as a bijection, with inverse the time-`(-t)` map. -/
def equiv (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) : E ≃ E where
  toFun := φ t
  invFun := φ (-t)
  left_inv := hφ.neg_apply_apply hX t
  right_inv := hφ.apply_neg_apply hX t

@[simp] theorem equiv_apply (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) (x : E) :
    hφ.equiv hX t x = φ t x := rfl

@[simp] theorem equiv_symm_apply (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) (x : E) :
    (hφ.equiv hX t).symm x = φ (-t) x := rfl

/-- **Invariance of the support**: `φ t x ∈ support X ↔ x ∈ support X`. -/
theorem apply_mem_support_iff (hX : LipschitzWith K X) (hφ : IsFlow X φ) (t : ℝ) (x : E) :
    φ t x ∈ Function.support X ↔ x ∈ Function.support X := by
  constructor
  · intro h hx
    have hfix := hφ.apply_of_eq_zero hX hx t
    rw [hfix] at h
    exact h hx
  · intro h h'
    have hfix := hφ.apply_of_eq_zero hX h' (-t)
    rw [hφ.neg_apply_apply hX] at hfix
    rw [hfix] at h
    exact h h'

/-- Time reversal: `t ↦ φ (-t)` is the flow of `-X`. -/
theorem neg (hφ : IsFlow X φ) : IsFlow (-X) (fun t => φ (-t)) where
  zero x := by simpa using hφ.zero x
  deriv t x := by
    have h := (hφ.deriv (-t) x).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h

/-- **Uniqueness on a time interval.** A curve solving `γ' = X γ` for times between `0` and
`t`, with `γ 0 = x`, agrees with the flow line of `x` at time `t`. -/
theorem apply_eq_of_solution_uIcc (hX : LipschitzWith K X) (hφ : IsFlow X φ) {γ : ℝ → E}
    {t : ℝ} (hγ : ∀ τ ∈ uIcc 0 t, HasDerivAt γ (X (γ τ)) τ) {x : E} (h0 : γ 0 = x) :
    φ t x = γ t := by
  have hcφ : ∀ a b : ℝ, ContinuousOn (fun τ => φ τ x) (Icc a b) := fun a b =>
    HasDerivAt.continuousOn fun τ _ => hφ.deriv τ x
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hγ
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => X) (s := fun _ => univ)
      (fun _ _ => hX.lipschitzOnWith) (hcφ 0 t)
      (fun τ _ => (hφ.deriv τ x).hasDerivWithinAt) (fun _ _ => trivial)
      (HasDerivAt.continuousOn hγ) (fun τ hτ => (hγ τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun _ _ => trivial) (by simp [h0, hφ.zero]) ⟨ht, le_rfl⟩
  · rw [uIcc_of_ge ht] at hγ
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => X) (s := fun _ => univ)
      (fun _ _ => hX.lipschitzOnWith) (hcφ t 0)
      (fun τ _ => (hφ.deriv τ x).hasDerivWithinAt) (fun _ _ => trivial)
      (HasDerivAt.continuousOn hγ) (fun τ hτ => (hγ τ (Ioc_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun _ _ => trivial) (by simp [h0, hφ.zero]) ⟨le_rfl, ht⟩

/-- **Agreement with the matrix exponential where the field is linear.** If `X w = A w` on a
set `U` containing the curve `τ ↦ exp(τA) v` for `τ` between `0` and `t`, then
`φ t v = exp(tA) v`. -/
theorem apply_eq_exp [CompleteSpace E] (hX : LipschitzWith K X) (hφ : IsFlow X φ)
    (A : E →L[ℝ] E) {U : Set E} (hXU : ∀ w ∈ U, X w = A w) {t : ℝ} {v : E}
    (hU : ∀ τ ∈ uIcc 0 t, NormedSpace.exp (τ • A) v ∈ U) :
    φ t v = NormedSpace.exp (t • A) v := by
  refine hφ.apply_eq_of_solution_uIcc hX (γ := fun τ => NormedSpace.exp (τ • A) v)
    (fun τ hτ => ?_) (by simp)
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A τ).clm_apply (hasDerivAt_const τ v)
  rw [hXU _ (hU τ hτ)]
  simpa using h

/-- **Agreement with a translation where the field is constant.** If `X w = b` on a set `U`
containing the segment `τ ↦ v + τ b` for `τ` between `0` and `t`, then `φ t v = v + t b`. -/
theorem apply_eq_add_smul (hX : LipschitzWith K X) (hφ : IsFlow X φ) {b : E} {U : Set E}
    (hXU : ∀ w ∈ U, X w = b) {t : ℝ} {v : E} (hU : ∀ τ ∈ uIcc 0 t, v + τ • b ∈ U) :
    φ t v = v + t • b := by
  refine hφ.apply_eq_of_solution_uIcc hX (γ := fun τ => v + τ • b) (fun τ hτ => ?_) (by simp)
  rw [hXU _ (hU τ hτ)]
  simpa using ((hasDerivAt_id τ).smul_const b).const_add v

omit [NormedSpace ℝ E] in
/-- `-X` is Lipschitz with the same constant. -/
theorem lipschitzWith_neg (hX : LipschitzWith K X) : LipschitzWith K (-X) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simpa [dist_neg_neg] using hX.dist_le_mul a b

/-- Gronwall comparison in forward time. -/
private theorem dist_apply_le_of_nonneg (hX : LipschitzWith K X) (hφ : IsFlow X φ)
    {Y : E → E} {ψ : ℝ → E → E} (hψ : IsFlow Y ψ) {ε : ℝ} (hXY : ∀ w, ‖X w - Y w‖ ≤ ε)
    (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t x) (ψ t y) ≤ gronwallBound (dist x y) K ε t := by
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => X) (a := 0) (b := t)
    (f := fun τ => φ τ x) (g := fun τ => ψ τ y) (f' := fun τ => X (φ τ x))
    (g' := fun τ => Y (ψ τ y)) (εf := 0) (εg := ε) (δ := dist x y)
    (fun _ => hX) (HasDerivAt.continuousOn fun τ _ => hφ.deriv τ x)
    (fun τ _ => (hφ.deriv τ x).hasDerivWithinAt) (fun _ _ => by simp)
    (HasDerivAt.continuousOn fun τ _ => hψ.deriv τ y)
    (fun τ _ => (hψ.deriv τ y).hasDerivWithinAt)
    (fun τ _ => by rw [dist_comm, dist_eq_norm]; exact hXY _)
    (by simp [hφ.zero, hψ.zero]) t ⟨ht, le_rfl⟩
  simpa using h

/-- **Continuity in the initial point and in the field (Gronwall).** If `X` is `K`-Lipschitz
and `‖X - Y‖ ≤ ε` everywhere, then the flows of `X` and `Y` satisfy
`dist (φ t x) (ψ t y) ≤ gronwallBound (dist x y) K ε |t|`, i.e.
`dist x y · e^{K|t|} + (ε/K)(e^{K|t|} - 1)` (or `dist x y + ε|t|` if `K = 0`). -/
theorem dist_apply_le (hX : LipschitzWith K X) (hφ : IsFlow X φ) {Y : E → E}
    {ψ : ℝ → E → E} (hψ : IsFlow Y ψ) {ε : ℝ} (hXY : ∀ w, ‖X w - Y w‖ ≤ ε) (x y : E) (t : ℝ) :
    dist (φ t x) (ψ t y) ≤ gronwallBound (dist x y) K ε |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hφ.dist_apply_le_of_nonneg hX hψ hXY x y ht
  · rw [abs_of_nonpos ht]
    have h := hφ.neg.dist_apply_le_of_nonneg (lipschitzWith_neg hX) hψ.neg
      (fun w => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]; exact hXY w) x y
      (neg_nonneg.mpr ht)
    simpa using h

/-- **Displacement bound.** If `‖X‖ ≤ C` everywhere then `‖φ t x - x‖ ≤ C |t|`. -/
theorem norm_apply_sub_le (hφ : IsFlow X φ) {C : ℝ} (hC : ∀ w, ‖X w‖ ≤ C) (t : ℝ) (x : E) :
    ‖φ t x - x‖ ≤ C * |t| := by
  have key : ∀ {Z : E → E} {χ : ℝ → E → E}, IsFlow Z χ → (∀ w, ‖Z w‖ ≤ C) →
      ∀ s, 0 ≤ s → ‖χ s x - x‖ ≤ C * s := by
    intro Z χ hχ hZ s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ => χ τ x)
      (f' := fun τ => Z (χ τ x)) (a := 0) (b := s)
      (fun τ _ => (hχ.deriv τ x).hasDerivWithinAt) (fun τ _ => hZ _) s ⟨hs, le_rfl⟩
    simpa [hχ.zero] using h
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact key hφ hC t ht
  · rw [abs_of_nonpos ht]
    have h := key hφ.neg (fun w => by simpa using hC w) (-t) (neg_nonneg.mpr ht)
    simpa using h

/-- **Continuity in parameters.** Let `X p` be a family of Lipschitz fields, depending on a
parameter `p` continuously in the uniform norm, with flows `φ p`. Then for each time `t`,
`(p, x) ↦ φ p t x` is jointly continuous. -/
theorem continuous_param {P : Type*} [TopologicalSpace P] {X : P → E → E}
    {φ : P → ℝ → E → E} (hX : ∀ p, ∃ K, LipschitzWith K (X p))
    (hφ : ∀ p, IsFlow (X p) (φ p))
    (hcont : ∀ p₀, ∀ ε > 0, ∀ᶠ p in nhds p₀, ∀ w, ‖X p₀ w - X p w‖ ≤ ε) (t : ℝ) :
    Continuous fun q : P × E => φ q.1 t q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, x₀⟩
  obtain ⟨K, hK⟩ := hX p₀
  have hg : Continuous fun z : ℝ × ℝ => gronwallBound z.1 K z.2 |t| := by
    unfold gronwallBound; split_ifs <;> fun_prop
  rw [Metric.continuousAt_iff']
  intro δ hδ
  obtain ⟨η, hη, hηg⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := ((0 : ℝ), (0 : ℝ)))) δ hδ
  have hev : ∀ᶠ q in nhds (p₀, x₀), (∀ w, ‖X p₀ w - X q.1 w‖ ≤ η / 2) ∧ dist q.2 x₀ < η := by
    rw [nhds_prod_eq]
    exact (hcont p₀ (η / 2) (half_pos hη)).prod_mk (Metric.ball_mem_nhds x₀ hη)
  filter_upwards [hev] with q hq
  have h1 := (hφ p₀).dist_apply_le hK (hφ q.1) hq.1 x₀ q.2 t
  have h2 : dist ((dist x₀ q.2, η / 2) : ℝ × ℝ) (0, 0) < η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs,
      abs_of_nonneg dist_nonneg, abs_of_pos (half_pos hη), dist_comm]
    exact ⟨hq.2, half_lt_self hη⟩
  have h3 := hηg h2
  simp only [gronwallBound_ε0_δ0, Real.dist_0_eq_abs] at h3
  rw [dist_comm]
  exact h1.trans_lt ((le_abs_self _).trans_lt h3)

end IsFlow

end General

/-! ### Unpacking E4 -/

/-- A `C¹` compactly supported field on `ℝ²` is globally Lipschitz. -/
theorem exists_lipschitzWith_of_contDiff {X : R2 → R2} (hX : ContDiff ℝ 2 X)
    (hc : HasCompactSupport X) : ∃ K, LipschitzWith K X :=
  ContDiff.lipschitzWith_of_hasCompactSupport hc hX (by norm_num)

/-- E4 for one field, with the flow packaged as an `IsFlow`, so that the consequences proved
above (uniqueness, group law, inverses, identity off the support, linear regions, Gronwall
continuity) apply to it. -/
theorem FlowStatement.exists_isFlow (hE4 : FlowStatement) {X : R2 → R2} (hX : ContDiff ℝ 2 X)
    (hc : HasCompactSupport X)
    (hdiv : ∀ x, LinearMap.trace ℝ R2 (fderiv ℝ X x : R2 →ₗ[ℝ] R2) = 0) :
    ∃ φ : ℝ → R2 → R2, IsFlow X φ ∧ (∀ t, ContDiff ℝ 2 (φ t)) ∧
      (∀ t x, (fderiv ℝ (φ t) x).det = 1) ∧
      ∀ M₁ M₂ : ℝ, (∀ x, ‖fderiv ℝ X x‖ ≤ M₁) → (∀ x, ‖fderiv ℝ (fderiv ℝ X) x‖ ≤ M₂) →
        ∀ t x, ‖fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ R2‖ ≤ |t| * M₁ * Real.exp (|t| * M₁) ∧
               ‖fderiv ℝ (fderiv ℝ (φ t)) x‖ ≤ |t| * M₂ * Real.exp (2 * |t| * M₁) := by
  obtain ⟨φ, h0, hd, hC, hdet, hb⟩ := hE4 X hX hc hdiv
  exact ⟨φ, ⟨h0, hd⟩, hC, hdet, hb⟩

end TorusEoA

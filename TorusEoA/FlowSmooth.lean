import TorusEoA.Flow

/-!
# Smooth flows with `C^k` bounds (Assumption E4′)

The flow assumption E4 (`FlowStatement`, `Flow.lean`) gives `C²` time-`t` maps with `C²`
bounds, which is what the `C²` theorem needs. For the theorem in the classes `C^r` and `C^∞`
(`Regularity.lean`) the random perturbations must be `C^∞`, with `C^k` bounds for every `k`.
This file states the strengthened assumption.

* `FlowSmoothStatement` (assumption E4′): a `C^∞` compactly supported divergence-free field on
  `ℝ²` has a global flow whose time-`t` maps are `C^∞`, have Jacobian determinant `1`, and
  satisfy, for each `k`, the bound `‖D^j(φ_t − id)‖ ≤ C_k M` (`1 ≤ j ≤ k`, `|t| ≤ 1`) when all
  derivatives of `X` of orders `0, …, k` are bounded by `M ≤ 1`. The constants `C_k` are
  universal: they do not depend on `X`.
* `ExternalTheoremsSmooth` extends `ExternalTheorems` by E4′.
* `FlowSmoothStatement.of_isFlow`: by uniqueness of flows (`IsFlow.unique`), the conclusions of
  E4′ hold for **every** flow of such a field, in particular for the E4 flows `hamFlow` used in
  the construction (`FactorSmooth.lean`).
-/

open scoped ContDiff

namespace TorusEoA

/-- **Assumption E4′: smooth flows of compactly supported divergence-free fields on `ℝ²`, with
`C^k` bounds.**

There are constants `C k` (`k : ℕ`) such that: if `X : ℝ² → ℝ²` is `C^∞`, compactly supported,
with divergence `tr DX = 0`, then there is a global flow `φ : ℝ → ℝ² → ℝ²` (`φ 0 = id`,
`∂ₜ φ t x = X (φ t x)`) such that each time-`t` map is `C^∞` and has Jacobian determinant `1`,
and, for every `k` and every `M ≤ 1` with `‖D^j X(x)‖ ≤ M` for all `0 ≤ j ≤ k` and all `x`,
`‖D^j(φ_t − id)(x)‖ ≤ C k · M` for all `|t| ≤ 1`, `1 ≤ j ≤ k` and all `x`.

Norms: `ℝ² = Fin 2 → ℝ` carries Mathlib's sup norm; `D^j = iteratedFDeriv ℝ j` takes values in
continuous `j`-multilinear maps `(ℝ²)^j → ℝ²` with the operator norm
`sup_{‖v₁‖, …, ‖vⱼ‖ ≤ 1} ‖D^j(·)[v₁, …, vⱼ]‖`. The constants are only asserted to exist.

**Why this is true (and standard).**
* Existence and uniqueness of the global flow: `X` is bounded and globally Lipschitz
  (Picard–Lindelöf; Hartman, *Ordinary Differential Equations*, Ch. II, Thm 1.1 and Ch. V).
* Smoothness: if the field is `C^m` then the general solution `(t, x) ↦ φ_t(x)` is `C^m`, and the
  derivatives `D^j_x φ_t(x)` are `C¹` in `t` and solve the higher variational equations obtained
  by differentiating `∂ₜ φ_t = X ∘ φ_t` `j` times in `x` (Hartman, Ch. V, Thm 3.1, Thm 4.1 and
  Cor. 4.1; Arnold, *Ordinary Differential Equations*, §32). As `X` is `C^m` for every `m`,
  every `φ_t` is `C^∞`.
* `det Dφ_t = 1`: Liouville's formula `(det A)' = tr(DX(φ_t x)) det A = 0`
  (Hartman, Ch. IV, Cor. 1.1).
* The bounds, for `0 ≤ t ≤ 1` (and `−1 ≤ t ≤ 0` by applying this to `−X`, whose flow is
  `t ↦ φ_{−t}` and whose derivatives have the same norms). All estimates below use only the
  triangle inequality and submultiplicativity of operator norms of multilinear maps
  (`‖B ∘ (A₁, …, Aᵢ)‖ ≤ ‖B‖ ‖A₁‖ ⋯ ‖Aᵢ‖`), so they hold for any norm on `ℝ²`, in particular the
  sup norm. Note `M ≥ 0`, as `‖X x‖ ≤ M`.
  - `j = 1`: `A(t) = Dφ_t(x)` solves `A' = DX(φ_t x) A`, `A(0) = I`, with `‖DX‖ ≤ M ≤ 1`.
    Gronwall gives `‖A(t)‖ ≤ e^{Mt} ≤ e` and `‖A(t) − I‖ ≤ ∫₀ᵗ M e^{Mτ} dτ ≤ e M`.
  - `2 ≤ j ≤ k`, by induction on `j`: differentiating `j` times (Faà di Bruno),
    `∂ₜ D^jφ_t = DX(φ_t) ∘ D^jφ_t + g_j(t)`, where `g_j` is a sum, over the set partitions of
    `{1, …, j}` into `i ≥ 2` blocks `B₁, …, Bᵢ`, of `D^iX(φ_t)[D^{|B₁|}φ_t, …, D^{|Bᵢ|}φ_t]`. All
    blocks have size `< j`, so by induction `‖D^{|B|}φ_t‖ ≤ c_{|B|}` with `c₁ = e` and `c_m`
    depending only on `m` (using `M ≤ 1`), while `‖D^iX‖ ≤ M`. Hence `‖g_j(t)‖ ≤ c'_j M` with
    `c'_j` depending only on `j`. Since `D^jφ_0 = D^j id = 0`, Gronwall (variation of constants
    with `‖DX‖ ≤ 1`) gives `‖D^jφ_t‖ ≤ ∫₀ᵗ e^{t − τ} c'_j M dτ ≤ e c'_j M`. For `j ≥ 2`,
    `D^j(φ_t − id) = D^jφ_t`.
  So `C k = e · max(1, c'_2, …, c'_k)` works for every field `X` satisfying the hypotheses.

Uniqueness of the flow is **not** assumed: `FlowSmoothStatement.of_isFlow` proves that every
flow of `X` (in the sense of `IsFlow`) is the flow provided here. -/
def FlowSmoothStatement : Prop :=
  ∃ C : ℕ → ℝ, ∀ X : R2 → R2, ContDiff ℝ ∞ X → HasCompactSupport X →
    (∀ x, LinearMap.trace ℝ R2 (fderiv ℝ X x : R2 →ₗ[ℝ] R2) = 0) →
    ∃ φ : ℝ → R2 → R2,
      (∀ x, φ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun τ => φ τ x) (X (φ t x)) t) ∧
      (∀ t, ContDiff ℝ ∞ (φ t)) ∧
      (∀ t x, (fderiv ℝ (φ t) x).det = 1) ∧
      ∀ (k : ℕ) (M : ℝ), M ≤ 1 → (∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j X x‖ ≤ M) →
        ∀ t : ℝ, |t| ≤ 1 → ∀ j, 1 ≤ j → j ≤ k → ∀ x,
          ‖iteratedFDeriv ℝ j (fun y => φ t y - y) x‖ ≤ C k * M

/-- The external theorems assumed by the formalization in the classes `C^r` and `C^∞`:
those of the `C²` formalization (`ExternalTheorems`: E2 and E4) and E4′. -/
structure ExternalTheoremsSmooth : Prop extends ExternalTheorems where
  flowSmooth : FlowSmoothStatement

namespace FlowSmoothStatement

variable (hS : FlowSmoothStatement)

/-- The constants `C k` of E4′. -/
noncomputable def const : ℕ → ℝ := Classical.choose hS

variable {hS}

/-- **E4′ for every flow.** If `X` is `C^∞`, compactly supported and divergence free, then every
flow `ψ` of `X` has `C^∞` time-`t` maps satisfying the `C^k` bounds of E4′. -/
theorem of_isFlow {X : R2 → R2} (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X)
    (hdiv : ∀ x, LinearMap.trace ℝ R2 (fderiv ℝ X x : R2 →ₗ[ℝ] R2) = 0)
    {ψ : ℝ → R2 → R2} (hψ : IsFlow X ψ) :
    (∀ t, ContDiff ℝ ∞ (ψ t)) ∧
      ∀ (k : ℕ) (M : ℝ), M ≤ 1 → (∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j X x‖ ≤ M) →
        ∀ t : ℝ, |t| ≤ 1 → ∀ j, 1 ≤ j → j ≤ k → ∀ x,
          ‖iteratedFDeriv ℝ j (fun y => ψ t y - y) x‖ ≤ hS.const k * M := by
  obtain ⟨φ, h0, hd, hC, -, hb⟩ := Classical.choose_spec hS X hX hc hdiv
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hX (by simp)
  have he : ψ = φ := IsFlow.unique hK ⟨h0, hd⟩ hψ
  subst he
  exact ⟨hC, hb⟩

end FlowSmoothStatement

end TorusEoA

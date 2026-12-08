import TorusEoA.Main
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The target theorem in every class `C^r` (`2 ≤ r ≤ ∞`)

Theorem A of the torus paper is stated for a regularity class `𝒞 = C^d` (`d ≥ 2`) or `C^∞`
(the Hölder classes are not formalized). The original `TargetStatement` (`Main.lean`) is the case
`C²`. This file states the general version.

* `ConservativeMap.IsOfClass n h`: the lift of `h` and the lift of its inverse are `C^n`, with
  `n : ℕ∞`; `n = ⊤` means `C^∞` (smooth). It is coerced to `WithTop ℕ∞`, where the extra top
  element `ω` (analytic) is never used.
* `CkClose k δ f g`: the lifts are within `δ` on the torus, and their derivatives of orders
  `1, …, k` are within `δ` at every point (in the norm of `iteratedFDeriv`). For finite `n = r`,
  the sets `{g | CkClose r δ f g}` form a neighbourhood basis of the `C^r` topology; for `C^∞`,
  every neighbourhood in the Fréchet topology contains one of these sets for some finite `k`.
* `OpennessIn n`: expansion on average is relatively `C¹`-open in the class `C^n`.
* `DensityIn n`: every pair of class `C^n` can be approximated, in `C^k` for every finite
  `k ≤ n`, by expanding pairs of class `C^n`.

**These definitions are what the extended theorem means and should be audited.**
-/

open scoped ContDiff

namespace TorusEoA

/-- A conservative map of class `C^n` (`n : ℕ∞`; `n = ⊤` is `C^∞`). -/
def ConservativeMap.IsOfClass (n : ℕ∞) (h : ConservativeMap) : Prop :=
  ContDiff ℝ (n : WithTop ℕ∞) h.toFun ∧ ContDiff ℝ (n : WithTop ℕ∞) h.invFun

/-- A pair of conservative maps of class `C^n`. -/
def ConservativePair.IsOfClass (n : ℕ∞) (F : ConservativePair) : Prop :=
  F.1.IsOfClass n ∧ F.2.IsOfClass n

/-- `f` and `g` are within `δ` in the `C^k` distance (`k : ℕ`): values within `δ` on the torus,
and derivatives of every order `1 ≤ j ≤ k` within `δ`, at every point. -/
def CkClose (k : ℕ) (δ : ℝ) (f g : ConservativeMap) : Prop :=
  ∀ x, TorusClose δ (f.toFun x) (g.toFun x) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j f.toFun x - iteratedFDeriv ℝ j g.toFun x‖ < δ

/-- Expansion on average is relatively `C¹`-open in the class `C^n`. -/
def OpennessIn (n : ℕ∞) : Prop :=
  ∀ F : ConservativePair, F.IsOfClass n → ExpandingOnAverage F →
    ∃ δ > 0, ∀ G : ConservativePair, G.IsOfClass n → C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ExpandingOnAverage G

/-- Expansion on average is dense in the class `C^n`: every pair of class `C^n` has expanding
pairs of class `C^n` arbitrarily close in `C^k`, for every finite `k ≤ n`. -/
def DensityIn (n : ℕ∞) : Prop :=
  ∀ F : ConservativePair, F.IsOfClass n → ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ ε > 0,
    ∃ G : ConservativePair, G.IsOfClass n ∧ CkClose k ε F.1 G.1 ∧ CkClose k ε F.2 G.2 ∧
      ExpandingOnAverage G

/-- **The target theorem in the class `C^n`.** -/
def TargetStatementIn (n : ℕ∞) : Prop := OpennessIn n ∧ DensityIn n

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`.** -/
def TargetStatementAllClasses : Prop := ∀ n : ℕ∞, 2 ≤ n → TargetStatementIn n

/-- Openness in every class follows from openness among all pairs. -/
theorem opennessIn (n : ℕ∞) : OpennessIn n := by
  intro F _ hF
  obtain ⟨δ, hδ, h⟩ := openness F hF
  exact ⟨δ, hδ, fun G _ h1 h2 => h G h1 h2⟩

end TorusEoA

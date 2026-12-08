import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Definitions for expansion on average on the two-torus

Target: Theorem A of `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`
with `I = {1/2}` and regularity class `C²` (see `FORMALIZATION_PLAN.md`, Section 1).

**These definitions are what the main theorem means. They should be audited by a
human before the later milestones are trusted.**

## Conventions

* The torus is `𝕋² = ℝ² / ℤ²`. A map of the torus is represented by a lift `F : ℝ² → ℝ²`
  with `F (x + n) = F x + A n` for an integer matrix `A` and all `n ∈ ℤ²`.
  Two lifts that differ by an integer vector represent the same torus map; every notion
  below is insensitive to that choice.
* Points of `ℝ²` are `Fin 2 → ℝ`. Mathlib's norm on this type is the sup norm. It is used
  only to *measure closeness* (C¹ and C² distances, torus distance), where any norm gives
  the same topology.
* The flat metric of the torus enters the expansion condition through `euclNorm`,
  the Euclidean length `√(v₀² + v₁²)`, exactly as in the paper.
-/

namespace TorusEoA

/-- The plane `ℝ²`, as functions `Fin 2 → ℝ`. -/
abbrev R2 := Fin 2 → ℝ

/-- The integer vector `n ∈ ℤ²` viewed in `ℝ²`. -/
def lat (n : Fin 2 → ℤ) : R2 := fun i => (n i : ℝ)

/-- Euclidean length of a plane vector (the flat metric on `𝕋²`). -/
noncomputable def euclNorm (v : R2) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- A `C²` diffeomorphism of `𝕋² = ℝ²/ℤ²` preserving Lebesgue area, given by
a lift `toFun` of the map and a lift `invFun` of its inverse.

* `toFun_add_lat`, `invFun_add_lat`: the lifts descend to the torus.
* `left_inv`, `right_inv`: the two lifts are inverse bijections of `ℝ²`; together with
  the integer equivariance this makes the induced torus map a bijection.
* `abs_det`: the Jacobian has absolute value one, i.e. the map preserves area.
  Orientation is not assumed. -/
structure ConservativeMap where
  toFun : R2 → R2
  invFun : R2 → R2
  contDiff_toFun : ContDiff ℝ 2 toFun
  contDiff_invFun : ContDiff ℝ 2 invFun
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  A : Matrix (Fin 2) (Fin 2) ℤ
  B : Matrix (Fin 2) (Fin 2) ℤ
  toFun_add_lat : ∀ x n, toFun (x + lat n) = toFun x + lat (A.mulVec n)
  invFun_add_lat : ∀ y n, invFun (y + lat n) = invFun y + lat (B.mulVec n)
  abs_det : ∀ x, |(fderiv ℝ toFun x).det| = 1

/-- A pair `(f, g)` of conservative `C²` diffeomorphisms of `𝕋²`. -/
abbrev ConservativePair := ConservativeMap × ConservativeMap

/-- The generator selected by a letter: `true ↦ f`, `false ↦ g`. -/
def ConservativePair.gen (F : ConservativePair) (b : Bool) : R2 → R2 :=
  if b then F.1.toFun else F.2.toFun

/-- The composition along a word. For the word `[b₁, …, b_N]` this is
`W = h_N ∘ ⋯ ∘ h₁`, the letter `b₁` acting first. -/
def wordMap (F : ConservativePair) : List Bool → R2 → R2
  | [] => id
  | b :: w => wordMap F w ∘ F.gen b

/-- **Expansion on average** for `μ = ½(δ_f + δ_g)`, equation `(eq:av)` of the paper with
`p = 1/2`: there are `N ≥ 1` and `χ > 0` such that for every point `x` and every unit vector
`v` (Euclidean length one), the average over the `2^N` words of length `N` of
`(1/N) log ‖D_x W v‖` is at least `χ`.
It suffices to quantify over points of `ℝ²`, since derivatives of lifts are `ℤ²`-periodic. -/
def ExpandingOnAverage (F : ConservativePair) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ χ : ℝ, 0 < χ ∧ ∀ x v : R2, euclNorm v = 1 →
    χ ≤ (1 / (N : ℝ)) * ((1 / (2 : ℝ) ^ N) *
      ∑ w : Fin N → Bool, Real.log (euclNorm (fderiv ℝ (wordMap F (List.ofFn w)) x v)))

/-- `a` and `b` are within `δ` in the torus, i.e. some integer translate of `a - b`
has (sup) norm less than `δ`. -/
def TorusClose (δ : ℝ) (a b : R2) : Prop := ∃ m : Fin 2 → ℤ, ‖a - b - lat m‖ < δ

/-- `f` and `g` are within `δ` in the `C¹` distance: their values are within `δ` on the
torus and their derivatives differ by less than `δ`, at every point. -/
def C1Close (δ : ℝ) (f g : ConservativeMap) : Prop :=
  ∀ x, TorusClose δ (f.toFun x) (g.toFun x) ∧ ‖fderiv ℝ f.toFun x - fderiv ℝ g.toFun x‖ < δ

/-- `f` and `g` are within `δ` in the `C²` distance: `C¹`-close, and second derivatives
differ by less than `δ`, at every point. -/
def C2Close (δ : ℝ) (f g : ConservativeMap) : Prop :=
  C1Close δ f g ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ f.toFun) x - fderiv ℝ (fderiv ℝ g.toFun) x‖ < δ

end TorusEoA

import TorusEoA.SignedWord
import Mathlib.LinearAlgebra.Trace

/-!
# The local-return property (conclusion of `prop:returns`)

`ReturnsAt F x̃` is the conclusion of `prop:returns` (torus paper L1080–1092) at a lifted
source point `x̃ ∈ ℝ²`. It is the interface between T3 and T5:
* `prop:exclude` (T3) shows that it fails at almost every point for the marginal of a common
  lift;
* `prop:returns` (T5) shows that it holds at almost every point for the sampled pairs.

There are scales `T_r → ∞`, a basis `A₁, A₂, A₃` of trace-zero maps, signed words `h_{i,r}`
with lattice shifts `n_{i,r}`, and steps `t_{i,r} > 0` tending to 0, such that the following
holds for **every** choice of radii with `R_r ∈ [e^{-7T_r/2}, e^{-5T_r/2}]` for all large `r`.
(Requiring this for all `r` would make the property vacuous whenever some window is empty.) The rescaled return
`G(z) = (H(x̃ + R_r z) + n_{i,r} − x̃)/R_r` of the lift `H` of `h_{i,r}` satisfies
`(G − id)/t_{i,r} → Aᵢ` in `C¹` on the ball of radius 4 (eq:inf).
-/

open MeasureTheory Filter Topology

namespace TorusEoA

/-- The action of a linear map on directions (identity where the image would vanish). -/
noncomputable def clmDir (M : R2 →L[ℝ] R2) (d : Dir) : Dir :=
  if h : M (d : R2) = 0 then d else toDir (M d) h

namespace ConservativePair

variable (F : ConservativePair)

/-- The rescaled return `z ↦ (H(x̃ + R z) + n − x̃)/R` of the lift `H` of a signed word. -/
noncomputable def returnMap (x0 : R2) (w : List (Bool × Bool)) (n : Fin 2 → ℤ) (R : ℝ)
    (z : R2) : R2 :=
  R⁻¹ • ((F.signedCM w).toFun (x0 + R • z) + lat n - x0)

/-- **The conclusion of `prop:returns` at `x̃`** (eq:inf, on the ball of radius 4). -/
def ReturnsAt (x0 : R2) : Prop :=
  ∃ (T : ℕ → ℝ) (A : Fin 3 → (R2 →L[ℝ] R2)) (h : Fin 3 → ℕ → List (Bool × Bool))
    (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ),
    Tendsto T atTop atTop ∧ LinearIndependent ℝ A ∧
    (∀ i, LinearMap.trace ℝ R2 (A i : R2 →ₗ[ℝ] R2) = 0) ∧
    (∀ i r, 0 < t i r) ∧ (∀ i, Tendsto (t i) atTop (𝓝 0)) ∧
    ∀ R : ℕ → ℝ, (∀ᶠ r in atTop,
        R r ∈ Set.Icc (Real.exp (-(7 / 2) * T r)) (Real.exp (-(5 / 2) * T r))) →
      ∀ i, ∀ ε > 0, ∀ᶠ r in atTop, ∀ z ∈ Metric.closedBall (0 : R2) 4,
        ‖F.returnMap x0 (h i r) (n i r) (R r) z - z - t i r • A i z‖ ≤ t i r * ε ∧
        ‖fderiv ℝ (F.returnMap x0 (h i r) (n i r) (R r)) z - ContinuousLinearMap.id ℝ R2 -
          t i r • A i‖ ≤ t i r * ε

/-- The `k`-fold repetition of a signed word. -/
def iterWord (w : List (Bool × Bool)) (k : ℕ) : List (Bool × Bool) :=
  (List.replicate k w).flatten

end ConservativePair

end TorusEoA

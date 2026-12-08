import TorusEoA.Factor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The unit-scale factor, as an interface (removing the flow assumptions E4 and E4∞)

The disk factors `K_i` of the random perturbation (torus paper, eq:K, L466–478) are rescaled and
periodized copies of a unit-scale map `K̂_{d,θ}` on `ℝ²`. Until round 16 that map was built from
Hamiltonian flows (`Khat`, `Factor.lean`), which needed the external flow theorems E4 and E4∞.

`UnitFamily` lists exactly the properties of the unit-scale map (and its inverse) that the rest of
the construction uses. Two instances are planned:

* `flowFamily` (from the flow theorems, `Khat`), recovering the existing results;
* `genFamily` (from generating functions, no ODEs), making the main theorems unconditional.

Parameters: `d` is the amplitude `d_s` and `θ ∈ [−1,1]⁵` the factor parameter (`b = θ.b`,
`E = traceless (toEB θ).1`). Bounds are only required for `θ` in the cube; the construction
applies the factor at clamped parameters (`clampParam`).
-/

open scoped ContDiff
open Set

namespace TorusEoA

/-- **The unit-scale factor interface.** -/
structure UnitFamily where
  /-- The unit-scale factor and its inverse. -/
  K : ℝ → FactorParam → R2 → R2
  Kinv : ℝ → FactorParam → R2 → R2
  /-- Smoothness. -/
  smooth : ∀ d θ, ContDiff ℝ ∞ (K d θ)
  smooth_inv : ∀ d θ, ContDiff ℝ ∞ (Kinv d θ)
  /-- Mutually inverse. -/
  left_inv : ∀ d θ v, Kinv d θ (K d θ v) = v
  right_inv : ∀ d θ v, K d θ (Kinv d θ v) = v
  /-- The identity outside the sup-ball of radius `3.9` (support in the `4s`-disk after
  rescaling). -/
  eq_self : ∀ d θ v, 39 / 10 ≤ ‖v‖ → K d θ v = v
  /-- The identity at the zero parameter. -/
  zero : ∀ d v, K d 0 v = v
  /-- Area preservation. -/
  det : ∀ d θ v, (fderiv ℝ (K d θ) v).det = 1
  /-- Smallness constant for the affine core. -/
  c : ℝ
  c_nonneg : 0 ≤ c
  /-- **The affine core** (eq:K): on the sup-ball of radius `2`, for parameters in the cube and
  small amplitude, `K̂(v) = exp(d E) v + d b`. -/
  core : ∀ d θ, (∀ k, θ k ∈ Icc (-1 : ℝ) 1) → c * |d| ≤ 1 / 10 → ∀ v, ‖v‖ ≤ 2 →
    K d θ v = NormedSpace.exp (d • traceless (toEB θ).1) v + d • θ.b
  /-- **`C^k` bounds linear in the amplitude**, for parameters in the cube and small amplitude,
  for the factor and its inverse. -/
  bound : ∀ k : ℕ, ∃ A d₀ : ℝ, 0 ≤ A ∧ 0 < d₀ ∧ ∀ d θ, (∀ i, θ i ∈ Icc (-1 : ℝ) 1) →
    |d| ≤ d₀ → ∀ j, j ≤ k → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => K d θ y - y) x‖ ≤ A * |d| ∧
      ‖iteratedFDeriv ℝ j (fun y => Kinv d θ y - y) x‖ ≤ A * |d|
  /-- Joint continuity in the (clamped) parameter and the point. -/
  continuous : ∀ d, Continuous fun q : FactorParam × R2 => K d (clampParam q.1) q.2
  continuous_inv : ∀ d, Continuous fun q : FactorParam × R2 => Kinv d (clampParam q.1) q.2

end TorusEoA

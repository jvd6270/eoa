import TorusEoA.SchemeInstance
import TorusEoA.MotionBound

/-!
# The target theorem

`TargetStatement` (`Main.lean`): on the two-torus, expansion on average for
`μ = ½(δ_f + δ_g)` is a `C¹`-open and `C²`-dense condition on pairs of `C²` area-preserving
diffeomorphisms (Theorem A of the torus paper with `I = {1/2}` and class `C²`, without the
stiffness and random-stable-direction conclusions).

The hypotheses are:

* **E2** `KingmanStatement` (`SkewProduct.lean`): Kingman's subadditive ergodic theorem, linearly bounded
  case (proved in `Kingman.lean`, discharged in `KingmanFinal.lean`);
* a unit-scale factor family `U : UnitFamily` (`UnitFamily.lean`): the interface of the unit-scale
  factor `K̂_{d,θ}` used by the construction (instances: `flowFamily`, from the flow theorems E4 and
  E4∞, in `FlowFamily.lean`).

This file discharges the last remaining hypothesis of `target` (`SchemeInstance.lean`), the
`motion` and `partial_bound` fields of the `FactorScheme`, with `MotionBound.lean`.
-/

namespace TorusEoA

/-- The `motion` and `partial_bound` fields hold for the concrete construction. -/
theorem motionHyp_facData (U : UnitFamily) {ε : ℝ} (hS : FactorSmallC U ε 3)
    (F₀ : ConservativePair) : MotionHyp (facData U hS F₀) ε 3 :=
  ⟨⟨512 * factorC U, fun g S hS' ω x k hk =>
      (facData U hS F₀).motion hS.ε_pos.le (by norm_num) (factorC_nonneg U) (fun _ => le_rfl)
        le_rfl g S hS' ω x k hk⟩,
    ⟨(facData U hS F₀).schemeL, fun g S hS' ω k hk q u =>
      (facData U hS F₀).partial_bound g S hS' ω k hk q u⟩⟩

/-- **The target theorem**, assuming only Kingman (E2) and a unit-scale family `U`. -/
theorem target_final (hK : KingmanStatement) (U : UnitFamily) : TargetStatement :=
  target hK U (fun _ hS F₀ => motionHyp_facData U hS F₀)

end TorusEoA

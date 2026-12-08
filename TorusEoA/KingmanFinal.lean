import TorusEoA.Kingman
import TorusEoA.Birkhoff
import TorusEoA.Final
import TorusEoA.FinalCr

/-!
# Kingman's theorem is proved; the target theorems assume only a unit-scale factor family

* `kingman : KingmanStatement`: Kingman's subadditive ergodic theorem in the linearly bounded case
  (`SkewProduct.lean`), proved from Birkhoff's pointwise ergodic theorem for bounded functions
  (`Birkhoff.lean`, itself from Mathlib's maximal ergodic theorem) by a stopping-time argument
  (`Kingman.lean`). This removes the external assumption E2.
* `target_C2_of (U : UnitFamily) : TargetStatement`: the `C²` theorem.
* `target_Cr_of (U : UnitFamily) : TargetStatementAllClasses`: the theorem in every class `C^r`,
  `2 ≤ r ≤ ∞`.

The only remaining input is a unit-scale factor family `U : UnitFamily` (`UnitFamily.lean`). The
flow-based instance `flowFamily` and the flow-based theorems `target_C2`, `target_Cr` (assuming the
flow theorems E4 and E4∞) are in `FlowFamily.lean`.
-/

namespace TorusEoA

/-- **Kingman's subadditive ergodic theorem** (linearly bounded case), proved. -/
theorem kingman : KingmanStatement := kingman_of_birkhoff birkhoffBounded

/-- **The `C²` target theorem**, for any unit-scale factor family `U`. -/
theorem target_C2_of (U : UnitFamily) : TargetStatement :=
  target_final kingman U

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`**, for any unit-scale factor family
`U`. -/
theorem target_Cr_of (U : UnitFamily) : TargetStatementAllClasses :=
  target_all_classes kingman U

end TorusEoA

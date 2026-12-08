import TorusEoA.GenFactorUnit
import TorusEoA.KingmanFinal

/-!
# The target theorems, unconditionally

The unit-scale disk factor is built from generating functions (`genFamily`, `GenFactor*.lean`),
with no flows and no ODEs, and Kingman's theorem is proved (`kingman`, `Kingman.lean`). The
target theorems therefore hold with **no hypotheses**:

* `targetStatement : TargetStatement`: on the two-torus, expansion on average for
  `μ = ½(δ_f + δ_g)` is a `C¹`-open and `C²`-dense condition on pairs of `C²` area-preserving
  diffeomorphisms (`Main.lean`);
* `targetStatementAllClasses : TargetStatementAllClasses`: the same in every class `C^r`,
  `2 ≤ r ≤ ∞`, with density in the `C^r` topology (Fréchet for `C^∞`) (`Regularity.lean`).

The statements' meaning rests only on the definitions in `Basic.lean`, `Main.lean` and
`Regularity.lean`.
-/

namespace TorusEoA

/-- **Theorem A on the torus, class `C²`, `p = 1/2`** (expansion on average is `C¹`-open and
`C²`-dense). No hypotheses. -/
theorem targetStatement : TargetStatement := target_C2_of genFamily

/-- **Theorem A on the torus in every class `C^r`, `2 ≤ r ≤ ∞`, `p = 1/2`.** No hypotheses. -/
theorem targetStatementAllClasses : TargetStatementAllClasses := target_Cr_of genFamily

end TorusEoA

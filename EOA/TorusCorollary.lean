import EOA.TorusCoExpansion
import TorusEoA.Unconditional

/-!
# Generic coexpansion for pairs on the two-torus

The density input is the proven `TorusEoA.targetStatementAllClasses` of
DeWitt's project. The action on covectors and its relation to tangent
expansion are defined and proved in `EOA.TorusCoExpansion`.
-/

open TorusEoA
open scoped ContDiff

namespace EOA.Torus

/-- Among area-preserving pairs of class `C^r` on the flat two-torus,
coexpansion for equal weights is relatively C¹ open and Cʳ dense.
For `r = ⊤` the density clause uses every finite derivative order. -/
theorem coexpansion_open_dense (r : ℕ∞) (hr : 2 ≤ r) :
    (∀ F : ConservativePair, F.IsOfClass r → CoExpandingOnAverage F →
      ∃ δ > 0, ∀ G : ConservativePair, G.IsOfClass r →
        C1Close δ F.1 G.1 → C1Close δ F.2 G.2 → CoExpandingOnAverage G) ∧
    (∀ F : ConservativePair, F.IsOfClass r → ∀ k : ℕ, (k : ℕ∞) ≤ r → ∀ ε > 0,
      ∃ G : ConservativePair, G.IsOfClass r ∧
        CkClose k ε F.1 G.1 ∧ CkClose k ε F.2 G.2 ∧ CoExpandingOnAverage G) := by
  simpa only [coexpansion_iff, TargetStatementIn, OpennessIn, DensityIn]
    using targetStatementAllClasses r hr

end EOA.Torus

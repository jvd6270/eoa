import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Birkhoff's pointwise ergodic theorem for bounded functions (statement)

Shared interface between `Birkhoff.lean` (which proves it from Mathlib's maximal ergodic theorem,
`Mathlib/Dynamics/BirkhoffSum/Maximal.lean`) and `Kingman.lean` (which proves
`KingmanStatement`, `SkewProduct.lean`, from it). Used to remove the external assumption E2.

Mathlib's `birkhoffAverage ℝ T f n x = (n : ℝ)⁻¹ • ∑ k ∈ range n, f (T^[k] x)`.
-/

open MeasureTheory Filter

namespace TorusEoA

/-- **Birkhoff's pointwise ergodic theorem, bounded measurable functions**: for a
measure-preserving map of a probability space, the Birkhoff averages of a bounded measurable
function converge almost everywhere (to a finite limit). -/
def BirkhoffBoundedStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω),
    MeasurePreserving T μ μ →
    ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) →
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n : ℕ => birkhoffAverage ℝ T f n ω) atTop (nhds L)

end TorusEoA

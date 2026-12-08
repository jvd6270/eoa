import TorusEoA.EntropyAdd
import TorusEoA.BundleEquiv
import TorusEoA.Criterion

/-!
# Additivity of entropy over words on the direction bundle

`eq:add` (L342–354) for the lifted pair `(f̂, ĝ)`: for a stationary lift `ρ`, the average over
words `W` of length `l` of `KL(Ŵ_* ρ | ρ)` is `l · 𝓗(ρ)`. The lifted generators are
measurable bijections (`ConservativeMap.bundleEquiv`), so the abstract
`average_relEntropy_wordComp` applies.
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- **(eq:add) on the bundle.** -/
theorem average_relEntropy_words (ρ : Measure Bundle) (hρ : F.IsStationaryLift ρ) (l : ℕ) :
    (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
        relEntropy (wordComp F.1.bundleMap F.2.bundleMap (List.ofFn w)) ρ =
      l * walkEntropy F.1.bundleMap F.2.bundleMap ρ := by
  have := hρ.1
  exact average_relEntropy_wordComp F.1.bundleEquiv F.2.bundleEquiv ρ hρ.2 l

end ConservativePair

end TorusEoA

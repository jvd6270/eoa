import TorusEoA.ReturnsFinal
import TorusEoA.Density

/-!
# The target theorem, given Kingman (E2) and the existence of close schemes (T6)

T5 is complete: `FactorScheme.expanding_ae` proves that, assuming Kingman's theorem, almost every
random pair of every `FactorScheme` is expanding on average. With `target_of_schemes`
(`Density.lean`) the target theorem follows from one remaining input, the T6 construction:
every pair has `FactorScheme`s all of whose random pairs are `δ`-close in `C²`.
-/

namespace TorusEoA

/-- **The target theorem from Kingman (E2) and the T6 construction.** -/
theorem target_of_kingman_of_schemes (hK : KingmanStatement)
    (hT6 : ∀ F : ConservativePair, ∀ δ > 0, ∃ Sc : FactorScheme,
      ∀ ω, C2Close δ F.1 (Sc.pair ω).1 ∧ C2Close δ F.2 (Sc.pair ω).2) :
    TargetStatement :=
  target_of_schemes (fun Sc => Sc.expanding_ae hK) hT6

end TorusEoA

import TorusEoA.Main
import TorusEoA.DeleteProb

/-!
# From random pairs to density (T6, final assembly; `T6_DESIGN.md` §3)

`density_of_schemes` derives the density half of the target theorem from two inputs:

* **(T5)** for every `FactorScheme`, `paramLaw`-almost every random pair is expanding on average;
* **(T6)** for every pair `F` and every `δ > 0` there is a `FactorScheme` all of whose random
  pairs are `δ`-close to `F` in `C²`.

The proof picks one parameter point in the almost-sure set; `paramLaw` is a probability measure,
so the almost-everywhere filter is nontrivial.
-/

open MeasureTheory

namespace TorusEoA

/-- **Density from schemes.** -/
theorem density_of_schemes
    (hT5 : ∀ Sc : FactorScheme, ∀ᵐ ω ∂paramLaw, ExpandingOnAverage (Sc.pair ω))
    (hT6 : ∀ F : ConservativePair, ∀ δ > 0, ∃ Sc : FactorScheme,
      ∀ ω, C2Close δ F.1 (Sc.pair ω).1 ∧ C2Close δ F.2 (Sc.pair ω).2) :
    DensityStatement := by
  intro F δ hδ
  obtain ⟨Sc, hSc⟩ := hT6 F δ hδ
  obtain ⟨ω, hω⟩ := (hT5 Sc).exists
  exact ⟨Sc.pair ω, (hSc ω).1, (hSc ω).2, hω⟩

/-- **The target theorem from its two remaining inputs.** -/
theorem target_of_schemes
    (hT5 : ∀ Sc : FactorScheme, ∀ᵐ ω ∂paramLaw, ExpandingOnAverage (Sc.pair ω))
    (hT6 : ∀ F : ConservativePair, ∀ δ > 0, ∃ Sc : FactorScheme,
      ∀ ω, C2Close δ F.1 (Sc.pair ω).1 ∧ C2Close δ F.2 (Sc.pair ω).2) :
    TargetStatement :=
  ⟨openness, density_of_schemes hT5 hT6⟩

end TorusEoA

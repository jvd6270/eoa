import TorusEoA.CellCount
import TorusEoA.FiniteWord

/-!
# Section 3 of the torus paper: expansion from the two obstructions

This file assembles `prop:twocrit` (L457–470) at `p = 1/2` with no hypotheses except:
* `KingmanStatement` (Assumption E2, Kingman's subadditive ergodic theorem);
* `NoCommonLift` (no probability on the direction bundle is invariant under both lifted
  generators, i.e. `b(F) > 0`);
* the absence of negative vector rates under stationary lifts (eq:negative).

The upper bound of `lem:entropy` (`EntropyUpperBound`) is now proved, with constant `6` in
place of the paper's `4`.
-/

open MeasureTheory Filter

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- **Finite-word entropy bound** (L364–381): `l 𝓗(ρ) ≤ C₀ + 6 ∫ log (1 + ‖D_x W_l‖) d(ν ⊗ β)`. -/
theorem finite_word_bound (ρ : Measure Bundle) (hρ : F.IsStationaryLift ρ) (l : ℕ) :
    l * walkEntropy F.1.bundleMap F.2.bundleMap ρ ≤
      (Real.log 4096 + 6 * Real.log 3) +
        6 * ∫ p, F.logOneAddNorm l p ∂((ρ.map Prod.fst).prod bernoulli) :=
  F.finite_word_bound_of_count (fun w ε hε => F.eventually_log_preimageCount_le w ε hε) ρ hρ l

/-- **Upper bound of `lem:entropy`** (L326), with constant `6`: `𝓗(ρ) ≤ 6 ∫ λ₊ d(ν ⊗ β)`. -/
theorem entropyUpperBound (hK : KingmanStatement) : F.EntropyUpperBound :=
  F.entropyUpperBound_of_words hK 6 (Real.log 4096 + 6 * Real.log 3) (by norm_num)
    fun ρ hρ l _ => F.finite_word_bound ρ hρ l

/-- **`prop:twocrit` at `p = 1/2`.** Assume Kingman's theorem (E2). If no probability on the
direction bundle is a common lift, and under every stationary lift the event
`limsup S_l/l < 0` is null, the pair is expanding on average. -/
theorem expandingOnAverage_of_twoCriteria (hK : KingmanStatement) (hno : F.NoCommonLift)
    (hneg : ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      (ρ.prod bernoulli) {p | limsup (fun l : ℕ => F.S l p.1 p.2 / l) atTop < 0} = 0) :
    ExpandingOnAverage F :=
  F.expandingOnAverage_of_criteria hK (F.entropyUpperBound hK) hno hneg

end ConservativePair

end TorusEoA

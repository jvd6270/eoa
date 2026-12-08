import TorusEoA.GraphBridge
import TorusEoA.NoNegativeAE

/-!
# `lem:graph`, third claim, and `prop:nonneg` without the freeness hypothesis

`FactorScheme.graph_ae` (`GraphBridge.lean`) gives, for `paramLaw`-almost every pair,
nondegenerate fixed points (in particular finite fixed sets) and no finite joint orbit. With
`ConservativePair.ae_free` (`Freeness.lean`) every stationary probability then gives full mass to
free points (torus paper L612–621). This removes the freeness hypothesis from
`FactorScheme.noNegative_ae`.
-/

open MeasureTheory Filter

namespace TorusEoA

namespace FactorScheme

/-- **`lem:graph`, freeness**: for almost every pair, every stationary probability gives full
mass to free points. -/
theorem free_ae (Sc : FactorScheme) :
    ∀ᵐ ω ∂paramLaw, ∀ ν : Measure Torus, IsProbabilityMeasure ν →
      IsStationary (Sc.pair ω).1.torusMap (Sc.pair ω).2.torusMap ν →
        ∀ᵐ x ∂ν, (Sc.pair ω).IsFree x := by
  filter_upwards [Sc.graph_ae] with ω hω ν hν hst
  exact (Sc.pair ω).ae_free (fun w hw hred => (hω.1 w hw hred).1) hω.2 ν hst

/-- **`prop:nonneg` for almost every pair**, with `lem:graph` discharged: only the conclusion of
`prop:tree` remains as a hypothesis. -/
theorem noNegative_ae_of_tree (Sc : FactorScheme) {B : ℝ} (hB : 1 < B) {K J : ℕ} (hJ : 1 ≤ J)
    (hK : 4 ≤ K) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).TreeLossBound B J →
      ∀ ρ : Measure Bundle, (Sc.pair ω).IsStationaryLift ρ →
        (ρ.prod bernoulli)
          {p | limsup (fun l : ℕ => (Sc.pair ω).S l p.1 p.2 / l) atTop < 0} = 0 := by
  filter_upwards [Sc.noNegative_ae hB hJ hK hBKJ, Sc.free_ae] with ω h hfree htree
  exact h htree (fun ν hν hst => hfree ν hν hst)

end FactorScheme

end TorusEoA

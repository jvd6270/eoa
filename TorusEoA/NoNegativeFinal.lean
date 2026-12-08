import TorusEoA.TreeLoss
import TorusEoA.GraphFree

/-!
# `prop:nonneg` for almost every random pair, unconditionally

Combines `FactorScheme.graph_ae` (`lem:graph`), `FactorScheme.treeLossBound_ae` (`prop:tree`) and
`FactorScheme.noNegative_ae_of_tree` (`lem:contractnet`, `lem:rivals`, `lem:marks`, `prop:nonneg`).
The conclusion is the `hneg` hypothesis of `expandingOnAverage_of_twoCriteria`, for
`paramLaw`-almost every pair, at `p = 1/2`.

The parameters: `B > 2(κ+1)` (eq:regpar), any `J ≥ 1`, `K ≥ 4`, and (eq:scales) in the integer
form `B^{2K} ≤ 3^J`.
-/

open MeasureTheory Filter

namespace TorusEoA

namespace FactorScheme

/-- **`prop:nonneg` for almost every random pair** (torus paper L827–830). -/
theorem noNegative_ae_final (Sc : FactorScheme) {B : ℝ} (hB : 2 * (Sc.κ + 1) < B) {K J : ℕ}
    (hJ : 1 ≤ J) (hK : 4 ≤ K) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∀ᵐ ω ∂paramLaw, ∀ ρ : Measure Bundle, (Sc.pair ω).IsStationaryLift ρ →
      (ρ.prod bernoulli)
        {p | limsup (fun l : ℕ => (Sc.pair ω).S l p.1 p.2 / l) atTop < 0} = 0 := by
  have hB1 : 1 < B := by linarith [Sc.hκ]
  filter_upwards [Sc.noNegative_ae_of_tree hB1 hJ hK hBKJ, Sc.treeLossBound_ae hB hJ,
    Sc.graph_ae] with ω hneg htree hgraph
  exact hneg (htree hgraph.1)

end FactorScheme

end TorusEoA

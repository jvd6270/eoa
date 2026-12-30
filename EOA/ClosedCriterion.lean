import EOA.UnitBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Stationary criterion for a closed manifold

The topology on unit tangent vectors is induced by Mathlib's tangent bundle.
The cocycle continuity and compactness hypotheses are consequences of the
manifold hypotheses and continuity of the length function.
-/

open MeasureTheory Bundle
open scoped Manifold

namespace EOA

variable {ι E M : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {k : WithTop ℕ∞}
  (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k)
  (L : Length (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- An arbitrary closed manifold, with a continuous choice of length on its
tangent bundle. Unit vectors carry the subspace topology and its Borel sets. -/
theorem closed_expanding_iff_stationary (hk : 1 ≤ k)
    (hL : Continuous (L.onBundle (E := E))) :
    letI := UnitVector.topology E L
    letI := borel (UnitVector L)
    let hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
    ExpandingOnAverage F hk' L ↔ ∀ μ : Measure (UnitVector L), IsProbabilityMeasure μ →
      Stationary ((tangentWalk F hk').lift L) μ →
      0 < ∫ z, (tangentWalk F hk').drift L z ∂μ := by
  let hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  exact (tangentWalk F hk').bundle_criterion L hL
    (fun i => (F i).contMDiff.continuous_tangentMap hk)

end EOA

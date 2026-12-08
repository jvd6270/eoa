import TorusEoA.PackReturn
import Mathlib.Topology.DiscreteSubset

/-!
# Nondegenerate fixed points are finitely many (L611–612)

"The fixed points of each word are isolated by the inverse function theorem and form a compact
set, hence are finite."

* `ConservativeMap.isClosed_fix`: the fixed set of a conservative map is closed.
* `ConservativeMap.fix_isolated`: a nondegenerate fixed point is isolated among fixed points
  (from the local estimate `exists_local_dist_le`).
* `ConservativeMap.fix_finite`: if every fixed point is nondegenerate, the fixed set is finite
  (closed in the compact torus, and discrete).
* `ConservativePair.fixNondegenerate_of_injective`: the word version, giving
  `ConservativePair.FixNondegenerate`.
-/

namespace TorusEoA

namespace ConservativeMap

variable (h : ConservativeMap)

/-- The fixed set of a conservative map is closed. -/
lemma isClosed_fix : IsClosed {x : Torus | h.torusMap x = x} :=
  isClosed_eq h.continuous_torusMap continuous_id

/-- **Isolation.** A nondegenerate fixed point `z` has a ball around it containing no other
fixed point. -/
lemma fix_isolated (z : Torus) (hz : h.torusMap z = z)
    (hinj : Function.Injective (h.derT z - ContinuousLinearMap.id ℝ R2)) :
    ∃ r > 0, ∀ y : Torus, h.torusMap y = y → dist y z < r → y = z := by
  obtain ⟨r, hr, K, -, hloc⟩ := h.exists_local_dist_le z hz hinj
  refine ⟨r, hr, fun y hy hyz => ?_⟩
  have hle := hloc y hyz
  rw [hy, dist_self, mul_zero] at hle
  exact dist_le_zero.1 hle

/-- **Finiteness of fixed points** (L611–612). If every fixed point is nondegenerate, the fixed
points are finitely many. -/
theorem fix_finite (hnd : ∀ x, h.torusMap x = x →
      Function.Injective (h.derT x - ContinuousLinearMap.id ℝ R2)) :
    {x : Torus | h.torusMap x = x}.Finite := by
  refine h.isClosed_fix.isCompact.finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun z hz => ?_)
  obtain ⟨r, hr, hiso⟩ := h.fix_isolated z hz (hnd z hz)
  refine ⟨Metric.ball z r, Metric.isOpen_ball, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hyz, hy⟩
    exact hiso y hy hyz
  · rintro rfl
    exact ⟨by rw [dist_self]; exact hr, hz⟩

end ConservativeMap

namespace ConservativePair

variable (F : ConservativePair)

/-- **Word version.** If every fixed point of every nonempty reduced word is nondegenerate, then
`F.FixNondegenerate` holds: the finiteness part follows from `ConservativeMap.fix_finite`. -/
theorem fixNondegenerate_of_injective
    (hnd : ∀ w : List (Bool × Bool), w ≠ [] → IsReducedWord w → ∀ x, F.wordLoc w x = x →
      Function.Injective ((F.signedCM w.reverse).derT x - ContinuousLinearMap.id ℝ R2)) :
    F.FixNondegenerate := fun w hw hred =>
  ⟨(F.signedCM w.reverse).fix_finite (hnd w hw hred), hnd w hw hred⟩

end ConservativePair

end TorusEoA

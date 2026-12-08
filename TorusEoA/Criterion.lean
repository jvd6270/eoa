import TorusEoA.Bundle
import TorusEoA.Stationary
import TorusEoA.EntropyLower
import TorusEoA.StationaryLift

/-!
# From positive drift of stationary lifts to expansion on average

The "⇐" direction of `lem:exp` in the torus paper (L436–455), at `p = 1/2`, on the
direction bundle `𝕋² × Dir`:

> if every stationary probability `ρ` on the bundle has positive drift `ρ(Γ) > 0`, then
> `(eq:av)` holds.

The abstract compactness argument is `exists_uniform_drift` (`Stationary.lean`). The bridge
to the definition `ExpandingOnAverage` is `ConservativePair.expandingOnAverage_of_bundle`
(`Bundle.lean`), which rests on the cocycle identity for `log ‖D_x W v‖`.
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- `ρ` is a stationary probability of the lifted pair `(f̂, ĝ)` on the direction bundle. -/
def IsStationaryLift (ρ : Measure Bundle) : Prop :=
  IsProbabilityMeasure ρ ∧ IsStationary F.1.bundleMap F.2.bundleMap ρ

/-- **`lem:exp`, "⇐".** If every stationary probability on the direction bundle has positive
drift, the pair is expanding on average. -/
theorem expandingOnAverage_of_drift_pos
    (hpos : ∀ ρ : Measure Bundle, F.IsStationaryLift ρ → 0 < ∫ z, F.drift z ∂ρ) :
    ExpandingOnAverage F := by
  obtain ⟨N, hN, χ, hχ, hbound⟩ := exists_uniform_drift F.1.bundleMap F.2.bundleMap
    F.1.continuous_bundleMap F.2.continuous_bundleMap F.drift F.continuous_drift
    (fun ρ hρ hst => hpos ρ ⟨hρ, hst⟩)
  exact F.expandingOnAverage_of_bundle N hN χ hχ hbound

/-- No probability on the direction bundle is invariant under both `f̂` and `ĝ`: the
condition `b(F) > 0` of Theorem C (L127–131), on the double cover `Bundle` of `N_S`. -/
def NoCommonLift : Prop :=
  ∀ ρ : Measure Bundle, IsProbabilityMeasure ρ → ¬ IsCommonLift F.1.bundleMap F.2.bundleMap ρ

/-- **Lower bound of `lem:entropy` on the bundle.** Without a common lift, the entropy
`𝓗(ρ)` of stationary lifts is bounded below by a positive constant. -/
theorem exists_entropy_lower_bound (hno : F.NoCommonLift) :
    ∃ c > 0, ∀ ρ : Measure Bundle, F.IsStationaryLift ρ →
      c ≤ walkEntropy F.1.bundleMap F.2.bundleMap ρ := by
  obtain ⟨c, hc, h⟩ := exists_walkEntropy_lower_bound F.1.bundleMap F.2.bundleMap
    F.1.continuous_bundleMap F.2.continuous_bundleMap hno
  exact ⟨c, hc, fun ρ hρ => h ρ hρ.1 hρ.2⟩

instance : Nonempty Dir :=
  (NormedSpace.sphere_nonempty (x := (0 : R2)) (r := 1)).mpr zero_le_one |>.to_subtype

/-- **Stationary lifts exist** (L291): every stationary law of the torus maps is the marginal
of a stationary probability on the direction bundle. -/
theorem exists_stationaryLift (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    ∃ ρ : Measure Bundle, F.IsStationaryLift ρ ∧ ρ.map Prod.fst = ν := by
  obtain ⟨ρ, hρ, hst, hmap⟩ := exists_stationary_lift_prod F.1.bundleMap F.2.bundleMap
    F.1.continuous_bundleMap F.2.continuous_bundleMap F.1.torusMap F.2.torusMap
    F.1.continuous_torusMap.measurable F.2.continuous_torusMap.measurable
    (fun _ => rfl) (fun _ => rfl) ν hν
  exact ⟨ρ, ⟨hρ, hst⟩, hmap⟩

end ConservativePair

end TorusEoA

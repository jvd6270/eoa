import TorusEoA.WordCM

/-!
# Signed words

Group words in `f^{±1}, g^{±1}` (the "group words" of `prop:returns` and `prop:exclude`,
L1080–1190) as conservative maps. A common lift of `(f̂, ĝ)` is invariant under the lifted maps
of all signed words.
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- A letter of a signed word: the generator (`true ↦ f`) and the sign (`true ↦` forward). -/
def letterCM (a : Bool × Bool) : ConservativeMap :=
  if a.2 then F.sel a.1 else (F.sel a.1).inv

/-- The conservative map of a signed word, first letter applied first. -/
def signedCM : List (Bool × Bool) → ConservativeMap
  | [] => ConservativeMap.id
  | a :: w => (signedCM w).comp (F.letterCM a)

lemma map_inv_bundleMap_of_map (h : ConservativeMap) (ρ : Measure Bundle)
    (hρ : ρ.map h.bundleMap = ρ) : ρ.map h.inv.bundleMap = ρ := by
  conv_lhs => rw [← hρ]
  rw [Measure.map_map h.inv.continuous_bundleMap.measurable h.continuous_bundleMap.measurable]
  have : h.inv.bundleMap ∘ h.bundleMap = id := funext h.inv_bundleMap_bundleMap
  rw [this, Measure.map_id]

/-- **A common lift is invariant under every signed word.** -/
theorem map_signedCM_of_commonLift (ρ : Measure Bundle)
    (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ) (w : List (Bool × Bool)) :
    ρ.map (F.signedCM w).bundleMap = ρ := by
  induction w with
  | nil => rw [signedCM, ConservativeMap.bundleMap_id, Measure.map_id]
  | cons a w ih =>
    have hletter : ρ.map (F.letterCM a).bundleMap = ρ := by
      obtain ⟨b, s⟩ := a
      have hsel : ρ.map (F.sel b).bundleMap = ρ := by
        cases b
        · exact hρ.2
        · exact hρ.1
      cases s
      · exact map_inv_bundleMap_of_map _ ρ hsel
      · exact hsel
    rw [signedCM, ConservativeMap.bundleMap_comp,
      ← Measure.map_map (F.signedCM w).continuous_bundleMap.measurable
        (F.letterCM a).continuous_bundleMap.measurable, hletter, ih]

end ConservativePair

end TorusEoA

import TorusEoA.Colours

/-!
# `C^k` bounds for colour maps (`CR_DESIGN.md`, route step 4)

`Colours.lean` transfers the single-factor bounds to the colour maps up to order two
(`norm_colourMap_sub_le`, `norm_fderiv_colourMap_sub_id_le`, `norm_fderiv_fderiv_colourMap_le`).
This file does the same for derivatives of every order. Near each point a colour map agrees with
a single factor or with the identity (`compList_eventuallyEq_of_mem`, `compList_eventuallyEq_id`),
and functions that agree near `x` have the same iterated derivatives at `x`
(`Filter.EventuallyEq.iteratedFDeriv`).

* `norm_iteratedFDeriv_compList_sub_id_le`: for maps with pairwise disjoint closed supports,
  `‖D^j (f i - id)‖ ≤ C` for every `i` gives `‖D^j (Γ - id)‖ ≤ C`, where `Γ` is the composition.
* `FactorCkHyp F n k c`: the factors of level `≥ 5` are `C^n` (`n` may be `∞`), satisfy the
  support hypotheses of `FactorHyp`, and `‖D^j (F i - id) x‖ ≤ c (i.l)` for `0 ≤ j ≤ k`.
* `FactorCkHyp.contDiff_colourMap` and `FactorCkHyp.norm_iteratedFDeriv_colourMap_sub_id_le`:
  the colour maps are `C^n`, and `‖D^j (colourMap F g m - id) x‖ ≤ c (slotLevel m)` for
  `0 ≤ j ≤ k`.
* `FactorCkHyp.contDiff_colourInv`, `FactorCkHyp.norm_iteratedFDeriv_colourInv_sub_id_le`: the same
  for the inverse colour maps `colourInv G g m`, given `FactorCkHyp G n k c'` for the inverse
  factors.
* `FactorCkHyp.of_inv`, `FactorCkHyp.inv`, `FactorHyp.toCk`, `FactorHyp.toCkInv`: the support
  hypotheses pass to the inverse factors, so only regularity and bounds need to be supplied for
  them.
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace Colours

/-! ### Abstract: compositions of maps with disjoint supports -/

section Abstract

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : ι → E → E) (T : ι → Set E) (l : List ι)

/-- **`C^j` bound** for a composition with pairwise disjoint closed supports:
`‖D^j (Γ - id)‖ ≤ C`. -/
theorem norm_iteratedFDeriv_compList_sub_id_le (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) (hT : ∀ i ∈ l, IsClosed (T i))
    {C : ℝ} (hC : 0 ≤ C) (j : ℕ)
    (hb : ∀ i ∈ l, ∀ x, ‖iteratedFDeriv ℝ j (f i - id) x‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ j (compList (l.map f) - id) x‖ ≤ C := by
  by_cases hx : ∃ i ∈ l, x ∈ T i
  · obtain ⟨i, hi, hxi⟩ := hx
    have h : compList (l.map f) - id =ᶠ[𝓝 x] f i - id := by
      filter_upwards [compList_eventuallyEq_of_mem f T l hsup hdisj hT hi hxi] with y hy
      simp only [Pi.sub_apply, hy]
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hb i hi x
  · simp only [not_exists, not_and] at hx
    have h : compList (l.map f) - id =ᶠ[𝓝 x] (0 : E → E) := by
      filter_upwards [compList_eventuallyEq_id f T l hsup hdisj hT hx] with y hy
      simp only [Pi.sub_apply, hy, sub_self, Pi.zero_apply]
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hC

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Disjointness of supports survives reversing the list. -/
lemma pairwise_disjoint_reverse (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) :
    l.reverse.Pairwise fun i j => Disjoint (T i) (T j) := by
  rw [List.pairwise_reverse]
  exact hdisj.imp fun h => h.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The inverse of a map supported in `T` is supported in `T`. -/
lemma SupportedIn.of_inv {f g : E → E} {T : Set E} (hf : SupportedIn f T)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : SupportedIn g T := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · conv_lhs => rw [← hf.1 x hx]
    exact hgf x
  · by_contra h
    have e : f (g y) = g y := hf.1 _ h
    rw [hfg] at e
    exact h (e ▸ hy)

end Abstract

/-! ### Colour maps -/

/-- **`C^k` hypotheses on the single factors** (for a fixed parameter): for levels `≥ 5`, the
lifts are `C^n` (`n` may be `∞`), satisfy the support hypotheses of `FactorHyp`, and
`‖D^j (F i - id) x‖ ≤ c (i.l)` for `0 ≤ j ≤ k`. -/
structure FactorCkHyp (F : FactorIndex → R2 → R2) (n : WithTop ℕ∞) (k : ℕ) (c : ℕ → ℝ) :
    Prop where
  contDiff : ∀ i, 5 ≤ i.l → ContDiff ℝ n (F i)
  /-- The identity at torus distance `≥ 4s` from the centre. -/
  eq_self : ∀ i, 5 ≤ i.l → ∀ x, 4 * i.size ≤ distCentre i x → F i x = x
  /-- The closed `4s`-disk is mapped into itself. -/
  mapsTo : ∀ i, 5 ≤ i.l → ∀ x, distCentre i x ≤ 4 * i.size → distCentre i (F i x) ≤ 4 * i.size
  bound : ∀ i, 5 ≤ i.l → ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (F i - id) x‖ ≤ c i.l

namespace FactorCkHyp

variable {F G : FactorIndex → R2 → R2} {n : WithTop ℕ∞} {k : ℕ} {c : ℕ → ℝ}

lemma supportedIn (hF : FactorCkHyp F n k c) {i : FactorIndex} (hi : 5 ≤ i.l) :
    SupportedIn (F i) (supp i) :=
  ⟨fun x hx => hF.eq_self i hi x (le_of_lt (not_le.1 hx)), fun x hx => hF.mapsTo i hi x hx⟩

/-- The colour maps are `C^n`. -/
theorem contDiff_colourMap (hF : FactorCkHyp F n k c) (g : Bool) (m : ℕ) :
    ContDiff ℝ n (colourMap F g m) :=
  contDiff_compList F _ fun i hi => hF.contDiff i (FactorHyp.five_le hi)

/-- **`C^k` colour bound**: `‖D^j (colourMap F g m - id) x‖ ≤ c (slotLevel m)` for `j ≤ k`. -/
theorem norm_iteratedFDeriv_colourMap_sub_id_le (hF : FactorCkHyp F n k c)
    (hc : ∀ l, 0 ≤ c l) (g : Bool) (m : ℕ) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (colourMap F g m - id) x‖ ≤ c (slotLevel m) :=
  norm_iteratedFDeriv_compList_sub_id_le F supp _
    (fun i hi => hF.supportedIn (FactorHyp.five_le hi)) (pairwise_disjoint_slotList g m)
    (fun i _ => isClosed_supp i) (hc _) j
    (fun i hi y => by rw [← slotList_level hi]; exact hF.bound i (FactorHyp.five_le hi) j hj y) x

/-- The inverse colour maps are `C^n` (hypotheses on the inverse factors `G`). -/
theorem contDiff_colourInv (hG : FactorCkHyp G n k c) (g : Bool) (m : ℕ) :
    ContDiff ℝ n (colourInv G g m) :=
  contDiff_compList G _ fun i hi => hG.contDiff i (FactorHyp.five_le (List.mem_reverse.1 hi))

/-- **`C^k` bound for the inverse colour maps**: `‖D^j (colourInv G g m - id) x‖ ≤ c (slotLevel m)`
for `j ≤ k` (hypotheses on the inverse factors `G`). -/
theorem norm_iteratedFDeriv_colourInv_sub_id_le (hG : FactorCkHyp G n k c)
    (hc : ∀ l, 0 ≤ c l) (g : Bool) (m : ℕ) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (colourInv G g m - id) x‖ ≤ c (slotLevel m) :=
  norm_iteratedFDeriv_compList_sub_id_le G supp _
    (fun i hi => hG.supportedIn (FactorHyp.five_le (List.mem_reverse.1 hi)))
    (pairwise_disjoint_reverse supp _ (pairwise_disjoint_slotList g m))
    (fun i _ => isClosed_supp i) (hc _) j
    (fun i hi y => by
      rw [← slotList_level (List.mem_reverse.1 hi)]
      exact hG.bound i (FactorHyp.five_le (List.mem_reverse.1 hi)) j hj y) x

/-- **Inverse factors.** If `F` satisfies the support hypotheses and `G i` inverts `F i`, then
`G` satisfies them too; only the regularity and the bounds of `G` are needed. -/
theorem of_inv
    (hFe : ∀ i, 5 ≤ i.l → ∀ x, 4 * i.size ≤ distCentre i x → F i x = x)
    (hFm : ∀ i, 5 ≤ i.l → ∀ x, distCentre i x ≤ 4 * i.size → distCentre i (F i x) ≤ 4 * i.size)
    (hGF : ∀ i, 5 ≤ i.l → ∀ x, G i (F i x) = x) (hFG : ∀ i, 5 ≤ i.l → ∀ y, F i (G i y) = y)
    (hGd : ∀ i, 5 ≤ i.l → ContDiff ℝ n (G i))
    (hGb : ∀ i, 5 ≤ i.l → ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (G i - id) x‖ ≤ c i.l) :
    FactorCkHyp G n k c where
  contDiff := hGd
  eq_self i hi x hx := by
    conv_lhs => rw [← hFe i hi x hx]
    exact hGF i hi x
  mapsTo i hi y hy := by
    have hs : SupportedIn (F i) (supp i) :=
      ⟨fun x hx => hFe i hi x (le_of_lt (not_le.1 hx)), fun x hx => hFm i hi x hx⟩
    exact (hs.of_inv (hGF i hi) (hFG i hi)).2 hy
  bound := hGb

/-- The support hypotheses of `FactorCkHyp F` pass to the inverse factors. -/
theorem inv {n' : WithTop ℕ∞} {k' : ℕ} {c' : ℕ → ℝ} (hF : FactorCkHyp F n' k' c')
    (hGF : ∀ i, 5 ≤ i.l → ∀ x, G i (F i x) = x) (hFG : ∀ i, 5 ≤ i.l → ∀ y, F i (G i y) = y)
    (hGd : ∀ i, 5 ≤ i.l → ContDiff ℝ n (G i))
    (hGb : ∀ i, 5 ≤ i.l → ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (G i - id) x‖ ≤ c i.l) :
    FactorCkHyp G n k c :=
  of_inv hF.eq_self hF.mapsTo hGF hFG hGd hGb

end FactorCkHyp

namespace FactorHyp

variable {F G : FactorIndex → R2 → R2} {C₀ C₁ C₂ : ℕ → ℝ} {n : WithTop ℕ∞} {k : ℕ}
  {c : ℕ → ℝ}

/-- `FactorHyp` supplies the support hypotheses of `FactorCkHyp` for the factors. -/
theorem toCk (hF : FactorHyp F G C₀ C₁ C₂) (hd : ∀ i, 5 ≤ i.l → ContDiff ℝ n (F i))
    (hb : ∀ i, 5 ≤ i.l → ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (F i - id) x‖ ≤ c i.l) :
    FactorCkHyp F n k c where
  contDiff := hd
  eq_self := hF.eq_self
  mapsTo := hF.mapsTo
  bound := hb

/-- `FactorHyp` supplies the support hypotheses of `FactorCkHyp` for the inverse factors. -/
theorem toCkInv (hF : FactorHyp F G C₀ C₁ C₂) (hd : ∀ i, 5 ≤ i.l → ContDiff ℝ n (G i))
    (hb : ∀ i, 5 ≤ i.l → ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (G i - id) x‖ ≤ c i.l) :
    FactorCkHyp G n k c :=
  FactorCkHyp.of_inv hF.eq_self hF.mapsTo hF.left_inv hF.right_inv hd hb

end FactorHyp

end Colours

end TorusEoA

import TorusEoA.InfiniteCompInv
import TorusEoA.Scheme
import TorusEoA.DerivLipschitz

/-!
# Colour maps (T6, round R2, helper C)

`T6_DESIGN.md`, §1 ("colour maps", layer 3), §1.3 ("Colour bounds") and §4. The factors of one
size `s = 2^{-l}` are split into `256` colours `γ ∈ (ℤ/16)²`: a centre index `c` has colour
`(c₁ mod 16, c₂ mod 16)`. Centres of one colour are at torus distance `≥ 16 s`
(`sixteen_mul_size_le_dist`), so the closed `4s`-disks around them are disjoint
(`disjoint_supp`). A colour map is the composition of the factors of one colour; near each
point it agrees with at most one factor, so it inherits the factor bounds.

The single factors are abstract here (`FactorHyp`): the lifts `F i` (for a fixed parameter) with
inverses `G i`, the identity off the closed `4s`-disk around the centre (on the torus) and
mapping it into itself, with `C⁰`, `C¹`, `C²` bounds `C₀ l`, `C₁ l`, `C₂ l` depending on the size,
`|det| = 1` and `ℤ²`-equivariance. These are the properties that the rescaled and periodized
factors of any unit-scale family `U : UnitFamily` have (`UnitFamily.lean`, `FactorTorus.lean`,
`FactorBounds.lean`; the instance is `factorHyp_factorCM` in `FactorHypInst.lean`).

## Main results

* Abstract disjoint supports: `compList_apply_of_disjoint` (pointwise: a composition of maps with
  pairwise disjoint supports acts as the single factor whose support contains the point),
  `compList_eventuallyEq_of_mem`, `compList_eventuallyEq_id` (locally, for closed supports), and
  the bounds `norm_compList_sub_le`, `norm_fderiv_compList_sub_id_le`,
  `norm_fderiv_fderiv_compList_le`; inverses `compList_reverse_left_inv`,
  `compList_reverse_right_inv`; `abs_det_fderiv_compList`, `compList_add_lat`.
* Colours: `FactorIndex.colour`, `sixteen_mul_size_le_dist`, `disjoint_supp`.
* Slots: slot `n` is level `slotLevel n = 5 + n / 256` and colour `slotColour n`;
  `slotList g n` lists its factor indices (centre order); `mem_slotList`, `nodup_slotList`,
  `FactorIndex.slot`. Colour maps `colourMap F g n`, inverses `colourInv G g n`.
* `nearIdSeq_colourMap`, `nearIdInv_colourMap`: the colour maps feed `NearIdSeq` and `NearIdInv`
  (`InfiniteComp.lean`, `InfiniteCompInv.lean`) with `c n = C₀ + C₁` and `ℓ n = C₂` at level
  `slotLevel n`, summable when `C₀, C₁, C₂` are summable over levels (`summable_comp_slotLevel`).
  `contDiff_colourMap`, `abs_det_fderiv_colourMap`, `colourMap_add_lat` give the remaining
  hypotheses of `fwdLimCM`.
* Rank: `FactorIndex.rank`, the global order by level, then colour, then centre;
  `rank_lt_rank_of_slot_lt`, `rank_injective`, `pairwise_rank_slotList` (each slot list is in rank
  order).
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace Colours

/-! ### Compositions of maps with disjoint supports -/

section Disjoint

variable {E ι : Type*}

/-- `f` is the identity off `T` and maps `T` into itself. -/
def SupportedIn (f : E → E) (T : Set E) : Prop := (∀ x ∉ T, f x = x) ∧ MapsTo f T T

/-- **Pointwise structure.** A composition of maps with pairwise disjoint supports acts on each
support as the corresponding single map, and as the identity off all supports. -/
theorem compList_apply_of_disjoint (f : ι → E → E) (T : ι → Set E) (l : List ι)
    (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) :
    (∀ j ∈ l, ∀ x ∈ T j, compList (l.map f) x = f j x) ∧
      ∀ x, (∀ j ∈ l, x ∉ T j) → compList (l.map f) x = x := by
  induction l with
  | nil => exact ⟨fun j hj => absurd hj List.not_mem_nil, fun x _ => rfl⟩
  | cons i l ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hsup j (List.mem_cons_of_mem _ hj)) hdisj.2
    have hi := hsup i List.mem_cons_self
    simp only [List.map_cons, compList_cons, Function.comp_apply]
    refine ⟨fun j hj x hx => ?_, fun x hx => ?_⟩
    · by_cases hji : j = i
      · subst hji
        exact ih2 _ fun j' hj' hmem => Set.disjoint_left.1 (hdisj.1 j' hj') (hi.2 hx) hmem
      · have hj' : j ∈ l := (List.mem_cons.1 hj).resolve_left hji
        have hxi : x ∉ T i := fun hxi => Set.disjoint_left.1 (hdisj.1 j hj') hxi hx
        rw [hi.1 x hxi]
        exact ih1 j hj' x hx
    · rw [hi.1 x (hx i List.mem_cons_self)]
      exact ih2 x fun j hj => hx j (List.mem_cons_of_mem _ hj)

/-- Inverse of a composition: compose the inverses in reverse order. -/
theorem compList_reverse_left_inv (f g : ι → E → E) (l : List ι)
    (h : ∀ i ∈ l, ∀ x, g i (f i x) = x) (x : E) :
    compList (l.reverse.map g) (compList (l.map f) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.reverse_cons, List.map_append, compList_append, List.map_cons, List.map_nil,
      compList_cons, compList_nil, Function.comp_apply, id]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact h i List.mem_cons_self x

theorem compList_reverse_right_inv (f g : ι → E → E) (l : List ι)
    (h : ∀ i ∈ l, ∀ y, f i (g i y) = y) (y : E) :
    compList (l.map f) (compList (l.reverse.map g) y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    simp only [List.reverse_cons, List.map_append, compList_append, List.map_cons, List.map_nil,
      compList_cons, compList_nil, Function.comp_apply, id]
    rw [h i List.mem_cons_self]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) y

variable [TopologicalSpace E]

lemma eventually_mem_imp (T : ι → Set E) (l : List ι) (hT : ∀ i ∈ l, IsClosed (T i)) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ j ∈ l, y ∈ T j → x ∈ T j := by
  induction l with
  | nil => exact Filter.Eventually.of_forall fun _ j hj => absurd hj List.not_mem_nil
  | cons i l ih =>
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ T i → x ∈ T i := by
      by_cases hx : x ∈ T i
      · exact Filter.Eventually.of_forall fun _ _ => hx
      · filter_upwards [(hT i List.mem_cons_self).isOpen_compl.mem_nhds hx] with y hy h
        exact absurd h hy
    filter_upwards [h1, ih fun j hj => hT j (List.mem_cons_of_mem _ hj)] with y hy1 hy2 j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hy1
    · exact hy2 j hj

/-- **Locally a single factor**: near a point of the (closed) support of `f j`, the composition
agrees with `f j`. -/
theorem compList_eventuallyEq_of_mem (f : ι → E → E) (T : ι → Set E) (l : List ι)
    (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) (hT : ∀ i ∈ l, IsClosed (T i))
    {j : ι} (hj : j ∈ l) {x : E} (hx : x ∈ T j) : compList (l.map f) =ᶠ[𝓝 x] f j := by
  have : Std.Symm fun i j => Disjoint (T i) (T j) := ⟨fun _ _ h => h.symm⟩
  have hc := compList_apply_of_disjoint f T l hsup hdisj
  filter_upwards [eventually_mem_imp T l hT x] with y hy
  by_cases hyj : y ∈ T j
  · exact hc.1 j hj y hyj
  · rw [(hsup j hj).1 y hyj]
    refine hc.2 y fun j' hj' hy' => ?_
    have hx' := hy j' hj' hy'
    by_cases hjj : j' = j
    · exact hyj (hjj ▸ hy')
    · exact Set.disjoint_left.1 (hdisj.forall hj' hj hjj) hx' hx

/-- Off all (closed) supports, the composition is locally the identity. -/
theorem compList_eventuallyEq_id (f : ι → E → E) (T : ι → Set E) (l : List ι)
    (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) (hT : ∀ i ∈ l, IsClosed (T i))
    {x : E} (hx : ∀ j ∈ l, x ∉ T j) : compList (l.map f) =ᶠ[𝓝 x] id := by
  filter_upwards [eventually_mem_imp T l hT x] with y hy
  exact (compList_apply_of_disjoint f T l hsup hdisj).2 y fun j hj hy' =>
    hx j hj (hy j hj hy')

end Disjoint

section Bounds

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : ι → E → E) (T : ι → Set E) (l : List ι)

omit [NormedSpace ℝ E] in
/-- `C⁰` bound for a composition with disjoint supports: `‖Γ x - x‖ ≤ C`. -/
theorem norm_compList_sub_le (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ i ∈ l, ∀ x, ‖f i x - x‖ ≤ C) (x : E) : ‖compList (l.map f) x - x‖ ≤ C := by
  have hc := compList_apply_of_disjoint f T l hsup hdisj
  by_cases hx : ∃ j ∈ l, x ∈ T j
  · obtain ⟨j, hj, hxj⟩ := hx
    rw [hc.1 j hj x hxj]
    exact h0 j hj x
  · simp only [not_exists, not_and] at hx
    rw [hc.2 x hx, sub_self, norm_zero]
    exact hC

/-- `C¹` bound: `‖DΓ - I‖ ≤ C`. -/
theorem norm_fderiv_compList_sub_id_le (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) (hT : ∀ i ∈ l, IsClosed (T i))
    {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ i ∈ l, ∀ x, ‖fderiv ℝ (f i) x - ContinuousLinearMap.id ℝ E‖ ≤ C) (x : E) :
    ‖fderiv ℝ (compList (l.map f)) x - ContinuousLinearMap.id ℝ E‖ ≤ C := by
  by_cases hx : ∃ j ∈ l, x ∈ T j
  · obtain ⟨j, hj, hxj⟩ := hx
    rw [(compList_eventuallyEq_of_mem f T l hsup hdisj hT hj hxj).fderiv_eq]
    exact h1 j hj x
  · simp only [not_exists, not_and] at hx
    rw [(compList_eventuallyEq_id f T l hsup hdisj hT hx).fderiv_eq, fderiv_id, sub_self,
      norm_zero]
    exact hC

/-- `C²` bound: `‖D²Γ‖ ≤ C`. -/
theorem norm_fderiv_fderiv_compList_le (hsup : ∀ i ∈ l, SupportedIn (f i) (T i))
    (hdisj : l.Pairwise fun i j => Disjoint (T i) (T j)) (hT : ∀ i ∈ l, IsClosed (T i))
    {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ i ∈ l, ∀ x, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ C) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (compList (l.map f))) x‖ ≤ C := by
  by_cases hx : ∃ j ∈ l, x ∈ T j
  · obtain ⟨j, hj, hxj⟩ := hx
    rw [(compList_eventuallyEq_of_mem f T l hsup hdisj hT hj hxj).fderiv.fderiv_eq]
    exact h2 j hj x
  · simp only [not_exists, not_and] at hx
    rw [(compList_eventuallyEq_id f T l hsup hdisj hT hx).fderiv.fderiv_eq]
    have e : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_id
    rw [e, fderiv_const_apply, norm_zero]
    exact hC

lemma abs_det_fderiv_compList [FiniteDimensional ℝ E] (hd : ∀ i ∈ l, Differentiable ℝ (f i))
    (hdet : ∀ i ∈ l, ∀ x, |(fderiv ℝ (f i) x).det| = 1) (x : E) :
    |(fderiv ℝ (compList (l.map f)) x).det| = 1 := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, compList_nil, fderiv_id, ContinuousLinearMap.det,
      ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
  | cons i l ih =>
    have hd' : ∀ j ∈ l, Differentiable ℝ (f j) := fun j hj => hd j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, compList_cons]
    rw [fderiv_comp x (differentiable_compList f l hd' _) (hd i List.mem_cons_self x)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have h1 := ih hd' (fun j hj => hdet j (List.mem_cons_of_mem _ hj)) (f i x)
    have h2 := hdet i List.mem_cons_self x
    simp only [ContinuousLinearMap.det] at h1 h2
    rw [h1, h2, one_mul]

end Bounds

lemma compList_add_lat {ι : Type*} (f : ι → R2 → R2) (l : List ι)
    (h : ∀ i ∈ l, ∀ x m, f i (x + lat m) = f i x + lat m) (x : R2) (m : Fin 2 → ℤ) :
    compList (l.map f) (x + lat m) = compList (l.map f) x + lat m := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, compList_cons, Function.comp_apply]
    rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-! ### Colours and separation of centres -/

/-- The colour of a factor index: the residues of its centre indices mod 16. -/
def _root_.TorusEoA.FactorIndex.colour (i : FactorIndex) : ℕ × ℕ :=
  ((i.c.1 : ℕ) % 16, (i.c.2 : ℕ) % 16)

/-- The closed `4s`-disk about the centre, on the torus: the support of a factor. -/
def supp (i : FactorIndex) : Set R2 := {x | distCentre i x ≤ 4 * i.size}

lemma isClosed_supp (i : FactorIndex) : IsClosed (supp i) :=
  isClosed_le (continuous_tproj.dist continuous_const) continuous_const

lemma size_pos (i : FactorIndex) : 0 < i.size := pow_pos (by norm_num) _

lemma size_mul_two_pow (i : FactorIndex) : i.size * 2 ^ i.l = 1 := by
  rw [FactorIndex.size, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

/-- Integer core of the separation: two residues `p ≡ q mod 16` in `[0, N)` with `16 ∣ N` and
`p ≠ q` differ by at least `16` modulo `N`. -/
lemma sixteen_le_abs (N : ℤ) (hN : 16 ∣ N) (p q : ℕ) (hp : (p : ℤ) < N) (hq : (q : ℤ) < N)
    (hpq : p % 16 = q % 16) (hne : p ≠ q) (m : ℤ) : 16 ≤ |(p : ℤ) - q - N * m| := by
  obtain ⟨r, rfl⟩ := hN
  have h16 : (16 : ℤ) ∣ (p : ℤ) - q := by omega
  obtain ⟨t, ht⟩ := h16
  have hz : (p : ℤ) - q - 16 * r * m = 16 * (t - r * m) := by rw [ht]; ring
  rw [hz]
  have hne' : t - r * m ≠ 0 := by
    intro h0
    have hpq' : (p : ℤ) - q = 16 * r * m := by rw [ht]; linarith [h0]
    have hr : 0 < r := by omega
    rcases lt_trichotomy m 0 with hm | hm | hm
    · nlinarith
    · subst hm; omega
    · nlinarith
  rw [abs_mul]
  have : 1 ≤ |t - r * m| := Int.one_le_abs hne'
  norm_num
  linarith

lemma centre_sub_apply (i j : FactorIndex) (hl : i.l = j.l) (n : Fin 2 → ℤ) (k : Fin 2) :
    (i.centre - (j.centre + lat n)) k =
      i.size * (((if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)) : ℕ) -
        ((if k = 0 then j.c.1 else j.c.2 : Fin (2 ^ j.l)) : ℕ) - (2 : ℝ) ^ i.l * n k) := by
  have hs : j.size = i.size := by rw [FactorIndex.size, FactorIndex.size, hl]
  have h1 := size_mul_two_pow i
  simp only [Pi.sub_apply, Pi.add_apply, FactorIndex.centre, lat, hs]
  linear_combination (n k : ℝ) * h1

/-- **Separation.** Two distinct centres of one level and one colour are at torus distance at
least `16 s` (level `l ≥ 4`, so that `16 ∣ 2^l`). -/
theorem sixteen_mul_size_le_dist (i j : FactorIndex) (hl : i.l = j.l) (h4 : 4 ≤ i.l)
    (hcol : i.colour = j.colour)
    (hne : (i.c.1 : ℕ) ≠ (j.c.1 : ℕ) ∨ (i.c.2 : ℕ) ≠ (j.c.2 : ℕ)) :
    16 * i.size ≤ dist (tproj i.centre) (tproj j.centre) := by
  obtain ⟨n, hn⟩ := exists_rep_dist_eq i.centre j.centre
  rw [← hn, dist_eq_norm]
  have hN : (16 : ℤ) ∣ 2 ^ i.l := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h4
    rw [hr, pow_add]
    exact Dvd.dvd.mul_right (by norm_num) _
  simp only [FactorIndex.colour, Prod.mk.injEq] at hcol
  have key : ∀ k : Fin 2,
      ((if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)) : ℕ) ≠
        ((if k = 0 then j.c.1 else j.c.2 : Fin (2 ^ j.l)) : ℕ) →
      ((if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)) : ℕ) % 16 =
        ((if k = 0 then j.c.1 else j.c.2 : Fin (2 ^ j.l)) : ℕ) % 16 →
      16 * i.size ≤ ‖i.centre - (j.centre + lat n)‖ := by
    intro k hk hk16
    refine le_trans ?_ (norm_le_pi_norm _ k)
    rw [centre_sub_apply i j hl n k, Real.norm_eq_abs, abs_mul, abs_of_pos (size_pos i),
      mul_comm 16]
    refine mul_le_mul_of_nonneg_left ?_ (size_pos i).le
    have hp : (((if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)) : ℕ) : ℤ) < 2 ^ i.l := by
      exact_mod_cast (if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)).isLt
    have hq : (((if k = 0 then j.c.1 else j.c.2 : Fin (2 ^ j.l)) : ℕ) : ℤ) < 2 ^ i.l := by
      rw [hl]; exact_mod_cast (if k = 0 then j.c.1 else j.c.2 : Fin (2 ^ j.l)).isLt
    have := sixteen_le_abs (2 ^ i.l) hN _ _ hp hq hk16 hk (n k)
    exact_mod_cast this
  rcases hne with h | h
  · exact key 0 (by simpa using h) (by simpa using hcol.1)
  · exact key 1 (by simpa using h) (by simpa using hcol.2)

lemma FactorIndex.ext_coords {i j : FactorIndex} (hg : i.gen = j.gen) (hl : i.l = j.l)
    (h1 : (i.c.1 : ℕ) = j.c.1) (h2 : (i.c.2 : ℕ) = j.c.2) : i = j := by
  obtain ⟨g, l, c⟩ := i
  obtain ⟨g', l', c'⟩ := j
  simp only at hg hl h1 h2
  subst hg hl
  rw [Prod.ext (Fin.ext h1) (Fin.ext h2)]

/-- **Disjoint supports.** Distinct factors of one generator, level `l ≥ 4` and colour have
disjoint closed `4s`-disks. -/
theorem disjoint_supp {i j : FactorIndex} (hg : i.gen = j.gen) (hl : i.l = j.l) (h4 : 4 ≤ i.l)
    (hcol : i.colour = j.colour) (hne : i ≠ j) : Disjoint (supp i) (supp j) := by
  have hne' : (i.c.1 : ℕ) ≠ (j.c.1 : ℕ) ∨ (i.c.2 : ℕ) ≠ (j.c.2 : ℕ) := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (FactorIndex.ext_coords hg hl h.1 h.2)
  have hsep := sixteen_mul_size_le_dist i j hl h4 hcol hne'
  have hs : j.size = i.size := by rw [FactorIndex.size, FactorIndex.size, hl]
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [supp, distCentre, Set.mem_ofPred_eq] at hxi hxj
  rw [hs] at hxj
  have := dist_triangle_left (tproj i.centre) (tproj j.centre) (tproj x)
  linarith [size_pos i]

/-! ### Slots: one colour at one level -/

/-- The level of slot `n`: slots `256 (l - 5), …, 256 (l - 5) + 255` are the colours of level
`l ≥ 5`. -/
def slotLevel (n : ℕ) : ℕ := 5 + n / 256

/-- The colour of slot `n`. -/
def slotColour (n : ℕ) : ℕ × ℕ := (n % 256 / 16, n % 256 % 16)

/-- The slot of a factor index of level `≥ 5`. -/
def _root_.TorusEoA.FactorIndex.slot (i : FactorIndex) : ℕ :=
  256 * (i.l - 5) + 16 * ((i.c.1 : ℕ) % 16) + (i.c.2 : ℕ) % 16

lemma five_le_slotLevel (n : ℕ) : 5 ≤ slotLevel n := Nat.le_add_right _ _

/-- The factor indices of generator `g` in slot `n`, in lexicographic centre order. -/
def slotList (g : Bool) (n : ℕ) : List FactorIndex :=
  ((List.finRange (2 ^ slotLevel n) ×ˢ List.finRange (2 ^ slotLevel n)).filter fun c =>
      ((c.1 : ℕ) % 16, (c.2 : ℕ) % 16) = slotColour n).map fun c => ⟨g, slotLevel n, c⟩

theorem mem_slotList {g : Bool} {n : ℕ} {i : FactorIndex} :
    i ∈ slotList g n ↔ i.gen = g ∧ 5 ≤ i.l ∧ i.slot = n := by
  constructor
  · intro hi
    simp only [slotList, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨c, ⟨-, hc⟩, rfl⟩ := hi
    simp only [slotColour, Prod.mk.injEq] at hc
    refine ⟨rfl, five_le_slotLevel n, ?_⟩
    simp only [FactorIndex.slot, slotLevel]
    omega
  · rintro ⟨hg, hl, hn⟩
    obtain ⟨g', l, c⟩ := i
    simp only at hg hl hn
    subst hg
    have hL : slotLevel n = l := by
      simp only [slotLevel, FactorIndex.slot] at hn ⊢
      omega
    have hcol : ((c.1 : ℕ) % 16, (c.2 : ℕ) % 16) = slotColour n := by
      simp only [slotColour, FactorIndex.slot, Prod.mk.injEq] at hn ⊢
      omega
    subst hL
    simp only [slotList, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨c, ⟨List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, hcol⟩, rfl⟩

theorem nodup_slotList (g : Bool) (n : ℕ) : (slotList g n).Nodup := by
  refine List.Nodup.map (fun c c' h => ?_)
    (((List.nodup_finRange _).product (List.nodup_finRange _)).filter _)
  simp only [FactorIndex.mk.injEq, true_and] at h
  exact eq_of_heq h

lemma slotList_level {g : Bool} {n : ℕ} {i : FactorIndex} (hi : i ∈ slotList g n) :
    i.l = slotLevel n := by
  simp only [slotList, List.mem_map] at hi
  obtain ⟨c, -, rfl⟩ := hi
  rfl

lemma slotList_colour {g : Bool} {n : ℕ} {i : FactorIndex} (hi : i ∈ slotList g n) :
    i.colour = slotColour n := by
  simp only [slotList, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi
  obtain ⟨c, ⟨-, hc⟩, rfl⟩ := hi
  exact hc

/-- The supports of the factors of one slot are pairwise disjoint. -/
theorem pairwise_disjoint_slotList (g : Bool) (n : ℕ) :
    (slotList g n).Pairwise fun i j => Disjoint (supp i) (supp j) :=
  (nodup_slotList g n).pairwise_of_forall_ne fun i hi j hj hij => by
    have hl : i.l = j.l := (slotList_level hi).trans (slotList_level hj).symm
    exact disjoint_supp ((mem_slotList.1 hi).1.trans (mem_slotList.1 hj).1.symm) hl
      (by rw [slotList_level hi]; exact le_trans (by norm_num) (five_le_slotLevel n))
      ((slotList_colour hi).trans (slotList_colour hj).symm) hij

/-- Summability over slots of a summable sequence indexed by levels: each level carries
`256` slots. -/
theorem summable_comp_slotLevel {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (hs : Summable a) :
    Summable fun n => a (slotLevel n) := by
  have hb : Summable fun k => a (k + 5) := (summable_nat_add_iff 5).2 hs
  have e : (fun n => a (slotLevel n)) =
      (fun p : ℕ × Fin 256 => a (p.1 + 5)) ∘ Nat.divModEquiv 256 := by
    funext n
    simp only [slotLevel, Function.comp_apply, Nat.divModEquiv, Equiv.coe_fn_mk]
    rw [Nat.add_comm]
  rw [e, (Nat.divModEquiv 256).summable_iff,
    summable_prod_of_nonneg (fun p => ha (p.1 + 5))]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hb.mul_left _

/-! ### Rank: the global order by level, then colour, then centre -/

/-- The colour index `16 (c₁ mod 16) + (c₂ mod 16) < 256`. -/
def _root_.TorusEoA.FactorIndex.colourIdx (i : FactorIndex) : ℕ :=
  16 * ((i.c.1 : ℕ) % 16) + (i.c.2 : ℕ) % 16

/-- The centre index `c₁ 2^l + c₂ < 4^l`. -/
def _root_.TorusEoA.FactorIndex.centreIdx (i : FactorIndex) : ℕ := (i.c.1 : ℕ) * 2 ^ i.l + i.c.2

/-- The rank `(512 + colour) 4^l + centre`: lexicographic in (level, colour, centre). Indices of
level `< 5` come first. -/
def _root_.TorusEoA.FactorIndex.rank (i : FactorIndex) : ℕ :=
  (512 + i.colourIdx) * 4 ^ i.l + i.centreIdx

lemma colourIdx_lt (i : FactorIndex) : i.colourIdx < 256 := by
  simp only [FactorIndex.colourIdx]; omega

lemma centreIdx_lt (i : FactorIndex) : i.centreIdx < 4 ^ i.l := by
  have h1 := i.c.1.isLt
  have h2 := i.c.2.isLt
  have e : (4 : ℕ) ^ i.l = 2 ^ i.l * 2 ^ i.l := by rw [← mul_pow]; norm_num
  simp only [FactorIndex.centreIdx, e]
  nlinarith

lemma rank_lt_of_l_lt {i j : FactorIndex} (h : i.l < j.l) : i.rank < j.rank := by
  have hA : 4 * 4 ^ i.l ≤ 4 ^ j.l := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) h
  have hc := colourIdx_lt i
  have hk := centreIdx_lt i
  simp only [FactorIndex.rank]
  nlinarith

lemma rank_lt_of_colourIdx_lt {i j : FactorIndex} (hl : i.l = j.l)
    (h : i.colourIdx < j.colourIdx) : i.rank < j.rank := by
  have hk := centreIdx_lt i
  simp only [FactorIndex.rank, ← hl]
  nlinarith

lemma rank_lt_of_centreIdx_lt {i j : FactorIndex} (hl : i.l = j.l)
    (hc : i.colourIdx = j.colourIdx) (h : i.centreIdx < j.centreIdx) : i.rank < j.rank := by
  simp only [FactorIndex.rank, ← hl, hc]
  omega

/-- **The rank refines the slot order.** -/
theorem rank_lt_rank_of_slot_lt {i j : FactorIndex} (hi : 5 ≤ i.l) (hj : 5 ≤ j.l)
    (h : i.slot < j.slot) : i.rank < j.rank := by
  have hci := colourIdx_lt i
  have hcj := colourIdx_lt j
  have h' : 256 * (i.l - 5) + i.colourIdx < 256 * (j.l - 5) + j.colourIdx := by
    simp only [FactorIndex.slot] at h
    simp only [FactorIndex.colourIdx]
    omega
  rcases lt_trichotomy i.l j.l with hl | hl | hl
  · exact rank_lt_of_l_lt hl
  · exact rank_lt_of_colourIdx_lt hl (by omega)
  · omega

/-- **The rank is injective** on the factor indices of one generator. -/
theorem rank_injective {i j : FactorIndex} (hg : i.gen = j.gen) (h : i.rank = j.rank) : i = j := by
  have hl : i.l = j.l := by
    rcases lt_trichotomy i.l j.l with hl | hl | hl
    · exact absurd h (rank_lt_of_l_lt hl).ne
    · exact hl
    · exact absurd h (rank_lt_of_l_lt hl).ne'
  have hc : i.colourIdx = j.colourIdx := by
    rcases lt_trichotomy i.colourIdx j.colourIdx with hc | hc | hc
    · exact absurd h (rank_lt_of_colourIdx_lt hl hc).ne
    · exact hc
    · exact absurd h (rank_lt_of_colourIdx_lt hl.symm hc).ne'
  have hk : i.centreIdx = j.centreIdx := by
    simp only [FactorIndex.rank, hl, hc] at h
    omega
  have h1 := i.c.2.isLt
  have h2 := j.c.2.isLt
  simp only [FactorIndex.centreIdx, hl] at hk h1
  have hpos : 0 < 2 ^ j.l := Nat.pow_pos (by norm_num)
  have key : ∀ a b : ℕ, b < 2 ^ j.l → (a * 2 ^ j.l + b) / 2 ^ j.l = a := fun a b hb => by
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  have e1 : (i.c.1 : ℕ) = j.c.1 := by
    calc (i.c.1 : ℕ) = ((i.c.1 : ℕ) * 2 ^ j.l + i.c.2) / 2 ^ j.l := (key _ _ h1).symm
      _ = ((j.c.1 : ℕ) * 2 ^ j.l + j.c.2) / 2 ^ j.l := by rw [hk]
      _ = j.c.1 := key _ _ h2
  refine FactorIndex.ext_coords hg hl e1 ?_
  rw [e1] at hk
  omega

lemma pairwise_centre_product (L : ℕ) (l₁ : List (Fin L)) (hl₁ : l₁.Pairwise (· < ·)) :
    (l₁ ×ˢ List.finRange L).Pairwise fun a b => (a.1 : ℕ) * L + a.2 < (b.1 : ℕ) * L + b.2 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    rw [List.pairwise_cons] at hl₁
    rw [List.product_cons, List.pairwise_append]
    refine ⟨?_, ih hl₁.2, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange L).imp fun h => by dsimp only; rw [Fin.lt_def] at h; omega
    · intro x hx y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', b'⟩ := y
      rw [List.mem_product] at hy
      have h1 := hl₁.1 a' hy.1
      have hb := b.isLt
      rw [Fin.lt_def] at h1
      simp only
      nlinarith

/-- **Within a slot, the list is in rank order.** -/
theorem pairwise_rank_slotList (g : Bool) (n : ℕ) :
    (slotList g n).Pairwise fun i j => i.rank < j.rank := by
  simp only [slotList, List.pairwise_map]
  rw [List.pairwise_filter]
  refine (pairwise_centre_product _ _ (List.pairwise_lt_finRange _)).imp fun {a b} h ha hb => ?_
  simp only [decide_eq_true_eq] at ha hb
  have hab := ha.trans hb.symm
  simp only [Prod.mk.injEq] at hab
  refine rank_lt_of_centreIdx_lt rfl ?_ h
  simp only [FactorIndex.colourIdx, hab.1, hab.2]

/-! ### Colour maps -/

/-- **Abstract single-factor interface** (for a fixed parameter): the lift `F i` of the factor
`i` and its inverse `G i`, for sizes `l ≥ 5`, with bounds `C₀ l`, `C₁ l`, `C₂ l`. -/
structure FactorHyp (F G : FactorIndex → R2 → R2) (C₀ C₁ C₂ : ℕ → ℝ) : Prop where
  contDiff : ∀ i, 5 ≤ i.l → ContDiff ℝ 2 (F i)
  left_inv : ∀ i, 5 ≤ i.l → ∀ x, G i (F i x) = x
  right_inv : ∀ i, 5 ≤ i.l → ∀ y, F i (G i y) = y
  /-- The identity at torus distance `≥ 4s` from the centre. -/
  eq_self : ∀ i, 5 ≤ i.l → ∀ x, 4 * i.size ≤ distCentre i x → F i x = x
  /-- The closed `4s`-disk is mapped into itself. -/
  mapsTo : ∀ i, 5 ≤ i.l → ∀ x, distCentre i x ≤ 4 * i.size → distCentre i (F i x) ≤ 4 * i.size
  disp : ∀ i, 5 ≤ i.l → ∀ x, ‖F i x - x‖ ≤ C₀ i.l
  dev : ∀ i, 5 ≤ i.l → ∀ x, ‖fderiv ℝ (F i) x - ContinuousLinearMap.id ℝ R2‖ ≤ C₁ i.l
  second : ∀ i, 5 ≤ i.l → ∀ x, ‖fderiv ℝ (fderiv ℝ (F i)) x‖ ≤ C₂ i.l
  abs_det : ∀ i, 5 ≤ i.l → ∀ x, |(fderiv ℝ (F i) x).det| = 1
  add_lat : ∀ i, 5 ≤ i.l → ∀ x m, F i (x + lat m) = F i x + lat m

/-- The colour map of slot `n` (generator `g`): the composition of the factors of that slot. -/
def colourMap (F : FactorIndex → R2 → R2) (g : Bool) (n : ℕ) : R2 → R2 :=
  compList ((slotList g n).map F)

/-- Its inverse: the inverse factors in reverse order. -/
def colourInv (G : FactorIndex → R2 → R2) (g : Bool) (n : ℕ) : R2 → R2 :=
  compList ((slotList g n).reverse.map G)

namespace FactorHyp

variable {F G : FactorIndex → R2 → R2} {C₀ C₁ C₂ : ℕ → ℝ}

lemma five_le {g : Bool} {n : ℕ} {i : FactorIndex} (hi : i ∈ slotList g n) : 5 ≤ i.l :=
  (mem_slotList.1 hi).2.1

lemma supportedIn (hF : FactorHyp F G C₀ C₁ C₂) {i : FactorIndex} (hi : 5 ≤ i.l) :
    SupportedIn (F i) (supp i) :=
  ⟨fun x hx => hF.eq_self i hi x (le_of_lt (not_le.1 hx)), fun x hx => hF.mapsTo i hi x hx⟩

theorem contDiff_colourMap (hF : FactorHyp F G C₀ C₁ C₂) (g : Bool) (n : ℕ) :
    ContDiff ℝ 2 (colourMap F g n) :=
  contDiff_compList F _ fun i hi => hF.contDiff i (five_le hi)

theorem abs_det_fderiv_colourMap (hF : FactorHyp F G C₀ C₁ C₂) (g : Bool) (n : ℕ) (x : R2) :
    |(fderiv ℝ (colourMap F g n) x).det| = 1 :=
  abs_det_fderiv_compList F _
    (fun i hi => (hF.contDiff i (five_le hi)).differentiable (by norm_num))
    (fun i hi => hF.abs_det i (five_le hi)) x

theorem colourMap_add_lat (hF : FactorHyp F G C₀ C₁ C₂) (g : Bool) (n : ℕ) (x : R2)
    (m : Fin 2 → ℤ) : colourMap F g n (x + lat m) = colourMap F g n x + lat m :=
  compList_add_lat F _ (fun i hi => hF.add_lat i (five_le hi)) x m

theorem colourInv_colourMap (hF : FactorHyp F G C₀ C₁ C₂) (g : Bool) (n : ℕ) (x : R2) :
    colourInv G g n (colourMap F g n x) = x :=
  compList_reverse_left_inv F G _ (fun i hi => hF.left_inv i (five_le hi)) x

theorem colourMap_colourInv (hF : FactorHyp F G C₀ C₁ C₂) (g : Bool) (n : ℕ) (y : R2) :
    colourMap F g n (colourInv G g n y) = y :=
  compList_reverse_right_inv F G _ (fun i hi => hF.right_inv i (five_le hi)) y

/-- `C⁰` colour bound. -/
theorem norm_colourMap_sub_le (hF : FactorHyp F G C₀ C₁ C₂) (hC₀ : ∀ l, 0 ≤ C₀ l) (g : Bool)
    (n : ℕ) (x : R2) : ‖colourMap F g n x - x‖ ≤ C₀ (slotLevel n) :=
  norm_compList_sub_le F supp _ (fun i hi => hF.supportedIn (five_le hi))
    (pairwise_disjoint_slotList g n) (hC₀ _)
    (fun i hi y => by rw [← slotList_level hi]; exact hF.disp i (five_le hi) y) x

/-- `C¹` colour bound. -/
theorem norm_fderiv_colourMap_sub_id_le (hF : FactorHyp F G C₀ C₁ C₂) (hC₁ : ∀ l, 0 ≤ C₁ l)
    (g : Bool) (n : ℕ) (x : R2) :
    ‖fderiv ℝ (colourMap F g n) x - ContinuousLinearMap.id ℝ R2‖ ≤ C₁ (slotLevel n) :=
  norm_fderiv_compList_sub_id_le F supp _ (fun i hi => hF.supportedIn (five_le hi))
    (pairwise_disjoint_slotList g n) (fun i _ => isClosed_supp i) (hC₁ _)
    (fun i hi y => by rw [← slotList_level hi]; exact hF.dev i (five_le hi) y) x

/-- `C²` colour bound. -/
theorem norm_fderiv_fderiv_colourMap_le (hF : FactorHyp F G C₀ C₁ C₂) (hC₂ : ∀ l, 0 ≤ C₂ l)
    (g : Bool) (n : ℕ) (x : R2) :
    ‖fderiv ℝ (fderiv ℝ (colourMap F g n)) x‖ ≤ C₂ (slotLevel n) :=
  norm_fderiv_fderiv_compList_le F supp _ (fun i hi => hF.supportedIn (five_le hi))
    (pairwise_disjoint_slotList g n) (fun i _ => isClosed_supp i) (hC₂ _)
    (fun i hi y => by rw [← slotList_level hi]; exact hF.second i (five_le hi) y) x

/-- **The colour maps satisfy the hypotheses of the infinite composition lemma**, with
`c n = C₀ + C₁` and `ℓ n = C₂` at level `slotLevel n`. -/
theorem nearIdSeq_colourMap (hF : FactorHyp F G C₀ C₁ C₂) (hC₀ : ∀ l, 0 ≤ C₀ l)
    (hC₁ : ∀ l, 0 ≤ C₁ l) (hC₂ : ∀ l, 0 ≤ C₂ l) (hs₀ : Summable C₀) (hs₁ : Summable C₁)
    (hs₂ : Summable C₂) (g : Bool) :
    InfiniteComp.NearIdSeq (colourMap F g) (fun n => C₀ (slotLevel n) + C₁ (slotLevel n))
      (fun n => C₂ (slotLevel n)) where
  differentiable n := (hF.contDiff_colourMap g n).differentiable (by norm_num)
  disp n x := (hF.norm_colourMap_sub_le hC₀ g n x).trans (le_add_of_nonneg_right (hC₁ _))
  dev n x := (hF.norm_fderiv_colourMap_sub_id_le hC₁ g n x).trans (le_add_of_nonneg_left (hC₀ _))
  lip n x y := lip_fderiv_of_norm_fderiv_fderiv_le (hF.contDiff_colourMap g n)
    (hF.norm_fderiv_fderiv_colourMap_le hC₂ g n) x y
  ℓ_nonneg n := hC₂ _
  summable_c := (summable_comp_slotLevel hC₀ hs₀).add (summable_comp_slotLevel hC₁ hs₁)
  summable_ℓ := summable_comp_slotLevel hC₂ hs₂

theorem nearIdInv_colourMap (hF : FactorHyp F G C₀ C₁ C₂)
    (hsmall : ∀ l, 5 ≤ l → C₀ l + C₁ l ≤ 1 / 2) (g : Bool) :
    InfiniteComp.NearIdInv (colourMap F g) (colourInv G g)
      (fun n => C₀ (slotLevel n) + C₁ (slotLevel n)) where
  left_inv n x := hF.colourInv_colourMap g n x
  right_inv n y := hF.colourMap_colourInv g n y
  c_le n := hsmall _ (five_le_slotLevel n)

end FactorHyp

end Colours

end TorusEoA

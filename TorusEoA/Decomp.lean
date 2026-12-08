import TorusEoA.Construction

/-!
# Toward the decomposition field `decomp` (T6, R4 helper A): proved ingredients

**Status:** `decomp` is proved in `DecompProof.lean` (`Construction.Data.decomp`), following the
plan recorded at the end of this file. Everything below is proved.

`T6_DESIGN.md`, §1 row `decomp` and risk 3. For a finite set `S` of factors of generator `g`,
sorted by rank as `o = order g S`, the generator splits as
`piece m ∘ K_{o[m-1]} ∘ ⋯ ∘ K_{o[0]} ∘ piece 0`.

Planned proof. At a finite truncation `N` (past every slot of `S`), the forward product is the composition
of the rank-sorted flat list of factors (`fwd_colourMap_eq`, `pairwise_rank_flat`). Splitting this
list by the monotone `band` (`compList_band_split`) gives, for each band `2k`, the truncation of
piece `k` (masked factors are identities), and for band `2k + 1` the single factor `o[k]`. Then
`N → ∞`: each piece converges uniformly to a continuous limit (`InfiniteComp.lean`), so the
compositions converge pointwise (`tendsto_compList_seq`). No commutation of factors is used.
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace Construction

open InfiniteComp Colours

/-! ### General list lemmas -/

section Lists

variable {E ι : Type*}

lemma compList_map_eq_id (f : ι → E → E) (l : List ι) (h : ∀ i ∈ l, f i = id) :
    compList (l.map f) = id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, compList_cons, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    rfl

lemma compList_map_congr {f f' : ι → E → E} {l : List ι} (h : ∀ i ∈ l, f i = f' i) :
    compList (l.map f) = compList (l.map f') := by
  rw [List.map_congr_left h]

/-- **Cut** a band-sorted composition at a threshold `t`. -/
lemma compList_cut (band : ι → ℕ) (f : ι → E → E) (l : List ι)
    (hl : l.Pairwise fun i j => band i ≤ band j) (t : ℕ) :
    compList (l.map f) =
      compList (l.map fun i => if t ≤ band i then f i else id) ∘
        compList (l.map fun i => if band i < t then f i else id) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hi : band i < t
    · simp only [List.map_cons, compList_cons, ite_eq_left hi, ite_eq_right (not_le.2 hi), ih hl.2]
      rfl
    · have h1 : compList ((i :: l).map fun j => if band j < t then f j else id) = id :=
        compList_map_eq_id _ _ fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ite_eq_right hi
          · exact ite_eq_right (by have := hl.1 j hj; omega)
      have h2 : compList ((i :: l).map fun j => if t ≤ band j then f j else id) =
          compList ((i :: l).map f) := compList_map_congr fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ite_eq_left (not_lt.1 hi)
        · exact ite_eq_left (by have := hl.1 j hj; omega)
      rw [h1, h2]
      rfl

/-- **Band split**: a band-sorted composition is the composition, over the bands in increasing
order, of the compositions of each band. -/
lemma compList_band_split (band : ι → ℕ) (f : ι → E → E) (l : List ι)
    (hl : l.Pairwise fun i j => band i ≤ band j) (B : ℕ) (hB : ∀ i ∈ l, band i < B) :
    compList (l.map f) = compList ((List.range B).map fun b =>
      compList (l.map fun i => if band i = b then f i else id)) := by
  have key : ∀ B, compList (l.map fun i => if band i < B then f i else id) =
      compList ((List.range B).map fun b =>
        compList (l.map fun i => if band i = b then f i else id)) := by
    intro B
    induction B with
    | zero => exact compList_map_eq_id _ _ fun i _ => ite_eq_right (Nat.not_lt_zero _)
    | succ B ih =>
      rw [compList_cut band _ l hl B, List.range_succ, List.map_append, compList_append, ← ih]
      congr 1
      · simp only [List.map_cons, List.map_nil, compList_cons, compList_nil, Function.id_comp]
        refine compList_map_congr fun i _ => ?_
        by_cases h1 : band i = B
        · simp [h1]
        · by_cases h2 : B ≤ band i
          · simp only [h2, ite_true, h1, ite_false]
            rw [ite_eq_right (by omega)]
          · simp only [h2, ite_false, h1]
      · refine compList_map_congr fun i _ => ?_
        by_cases h : band i < B
        · simp only [h, ite_true, show band i < B + 1 by omega]
        · simp only [h, ite_false]
  rw [← key B]
  exact compList_map_congr fun i hi => (ite_eq_left (hB i hi)).symm

/-- A composition in which only the entry `a` (appearing at most once) is not the identity. -/
lemma compList_single [DecidableEq ι] (f : ι → E → E) (l : List ι) (hl : l.Nodup) (a : ι)
    (h : ∀ i ∈ l, i ≠ a → f i = id) : compList (l.map f) = if a ∈ l then f a else id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, compList_cons]
    by_cases hia : i = a
    · subst hia
      rw [compList_map_eq_id f l fun j hj => h j (List.mem_cons_of_mem _ hj)
        (fun e => hl.1 (e ▸ hj)), ite_eq_left List.mem_cons_self]
      rfl
    · rw [h i List.mem_cons_self hia, ih']
      by_cases ha : a ∈ l
      · rw [ite_eq_left ha, ite_eq_left (List.mem_cons_of_mem _ ha)]; rfl
      · rw [ite_eq_right ha, ite_eq_right (by simp [Ne.symm hia, ha])]; rfl

/-- Limits of compositions: if each factor sequence converges uniformly to a continuous limit,
the compositions converge pointwise (along a converging sequence of points). -/
lemma tendsto_compList_seq [UniformSpace E] (F : ι → ℕ → E → E)
    (Φ : ι → E → E) (l : List ι) (hu : ∀ i ∈ l, TendstoUniformly (F i) (Φ i) atTop)
    (hc : ∀ i ∈ l, Continuous (Φ i)) {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun N => compList (l.map fun i => F i N) (x N)) atTop
      (𝓝 (compList (l.map Φ) x₀)) := by
  induction l generalizing x x₀ with
  | nil => exact hx
  | cons i l ih =>
    simp only [List.map_cons, compList_cons, Function.comp_apply]
    exact ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))
      (fun j hj => hc j (List.mem_cons_of_mem _ hj))
      ((hu i List.mem_cons_self).tendsto_comp (hc i List.mem_cons_self).continuousAt hx)

/-! ### Bands along the rank order -/

lemma countP_lt_countP {α : Type*} (p q : α → Bool) (l : List α)
    (hpq : ∀ x ∈ l, p x → q x) {a : α} (ha : a ∈ l) (hqa : q a) (hpa : ¬p a) :
    l.countP p < l.countP q := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x l ih =>
    simp only [List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun y hy => hpq y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [Bool.not_eq_true] at hpa
      simp only [hqa, hpa, Bool.false_eq_true, ite_false, ite_true]
      omega
    · have := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy)) ha'
      by_cases hpx : p x = true
      · simp only [hpx, hpq x List.mem_cons_self hpx, ite_true]
        omega
      · simp only [Bool.not_eq_true] at hpx
        simp only [hpx, Bool.false_eq_true, ite_false]
        split_ifs <;> omega

lemma before_mono (g : Bool) (S : Finset FactorIndex) {i j : FactorIndex} (h : i.rank ≤ j.rank) :
    before g S i ≤ before g S j :=
  List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega

/-- The band is monotone in rank. -/
lemma band_mono (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    {i j : FactorIndex} (h : i.rank < j.rank) : band g S i ≤ band g S j := by
  have h1 := before_mono g S h.le
  by_cases hi : i ∈ S
  · have hlt : before g S i < before g S j :=
      countP_lt_countP _ _ _ (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega)
        (mem_order.2 ⟨hi, hS i hi⟩) (by simpa using h) (by simp)
    simp only [band, hi, ite_true]
    split_ifs <;> omega
  · simp only [band, hi, ite_false]
    split_ifs <;> omega

/-- All bands are below `2 m + 1`, `m` the number of chosen factors. -/
lemma band_lt (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g) (i : FactorIndex) :
    band g S i < 2 * (order g S).length + 1 := by
  have h1 : before g S i ≤ (order g S).length := List.countP_le_length
  by_cases hi : i ∈ S
  · have h2 : before g S i < (order g S).length := by
      have := countP_lt_countP (fun j => decide (j.rank < i.rank)) (fun _ => true) (order g S)
        (fun _ _ _ => rfl) (mem_order.2 ⟨hi, hS i hi⟩) rfl (by simp)
      rwa [List.countP_true] at this
    simp only [band, hi, ite_true]
    omega
  · simp only [band, hi, ite_false]
    omega

lemma countP_rank_lt_getElem (l : List FactorIndex) (hl : l.Pairwise fun i j => i.rank < j.rank)
    (k : ℕ) (hk : k < l.length) : l.countP (fun j => decide (j.rank < l[k].rank)) = k := by
  induction l generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [List.countP_eq_zero]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · simp
      · have := hl.1 a ha
        simp only [decide_eq_true_eq]
        omega
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      simp only [List.getElem_cons_succ, List.countP_cons]
      rw [ih hl.2 k hk']
      have := hl.1 _ (List.getElem_mem hk')
      simp only [this, decide_true, ite_true]

/-- The `k`-th chosen factor has band `2k + 1`. -/
lemma band_order_getElem (g : Bool) (S : Finset FactorIndex) (k : ℕ)
    (hk : k < (order g S).length) : band g S (order g S)[k] = 2 * k + 1 := by
  have hmem : (order g S)[k] ∈ S := (mem_order.1 (List.getElem_mem hk)).1
  simp only [band, hmem, ite_true, before]
  rw [countP_rank_lt_getElem _ (pairwise_rank_order g S) k hk]

/-- A chosen factor of band `2k + 1` is the `k`-th one. -/
lemma eq_order_getElem_of_band (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    {i : FactorIndex} (hi : i ∈ S) {k : ℕ} (hk : k < (order g S).length)
    (h : band g S i = 2 * k + 1) : i = (order g S)[k] := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_order.2 ⟨hi, hS i hi⟩)
  rw [band_order_getElem g S j hj] at h
  have : j = k := by omega
  subst this
  rfl

/-! ### The flat list of factors up to slot `N` -/

/-- The factor indices of generator `g` in the slots `< N`, in slot order. -/
def flat (g : Bool) (N : ℕ) : List FactorIndex := (List.range N).flatMap (slotList g)

lemma fwd_colourMap_eq (F : FactorIndex → R2 → R2) (g : Bool) (N : ℕ) :
    fwd (colourMap F g) N = compList ((flat g N).map F) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [fwd_succ, ih]
    simp only [flat]
    rw [List.range_succ, List.flatMap_append, List.map_append, compList_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

lemma mem_flat {g : Bool} {N : ℕ} {i : FactorIndex} :
    i ∈ flat g N ↔ i.gen = g ∧ 5 ≤ i.l ∧ i.slot < N := by
  simp only [flat, List.mem_flatMap, List.mem_range, mem_slotList]
  constructor
  · rintro ⟨n, hn, h1, h2, rfl⟩
    exact ⟨h1, h2, hn⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, h3, h1, h2, rfl⟩

lemma pairwise_rank_flat (g : Bool) (N : ℕ) :
    (flat g N).Pairwise fun i j => i.rank < j.rank := by
  rw [flat, List.pairwise_flatMap]
  refine ⟨fun n _ => pairwise_rank_slotList g n, ?_⟩
  refine List.pairwise_lt_range.imp fun {n n'} hnn x hx y hy => ?_
  have hx' := mem_slotList.1 hx
  have hy' := mem_slotList.1 hy
  exact rank_lt_rank_of_slot_lt hx'.2.1 hy'.2.1 (by rw [hx'.2.2, hy'.2.2]; exact hnn)

lemma nodup_flat (g : Bool) (N : ℕ) : (flat g N).Nodup :=
  (pairwise_rank_flat g N).imp fun h e => (e ▸ h).false

end Lists

/-! ### Masked factors and `composeList` -/

lemma composeList_toFun (L : List ConservativeMap) :
    (composeList L).toFun = compList (L.map ConservativeMap.toFun) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (composeList L).toFun ∘ a.toFun = _
    rw [ih]
    rfl

namespace Data

variable (D : Data)

/-- On generator `g`, the masked factors of piece `k` are the factors of band `2k`, the others
are identities (the masking trick). -/
lemma K_pieceMask {g : Bool} {S : Finset FactorIndex} {k : ℕ} {ω : ParamSpace} {i : FactorIndex}
    (hi : i.gen = g) :
    D.K (pieceMask g S k ω) i = if band g S i = 2 * k then D.K ω i else id := by
  by_cases h : band g S i = 2 * k
  · rw [ite_eq_left h]
    simp only [Data.K, pieceMask]
    rw [mask_apply_of (keep := fun i => i.gen = g ∧ band g S i = 2 * k) (ω := ω) ⟨hi, h⟩]
  · rw [ite_eq_right h]
    funext x
    simp only [Data.K, pieceMask]
    rw [mask_apply_of_not (keep := fun i => i.gen = g ∧ band g S i = 2 * k) (ω := ω)
      fun h' => h h'.2, D.fac_zero]
    rfl

lemma K_genMask {g : Bool} {ω : ParamSpace} {i : FactorIndex} (hi : i.gen = g) :
    D.K (genMask g ω) i = D.K ω i := by
  simp only [Data.K, genMask]
  rw [mask_apply_of (keep := fun i => i.gen = g) (ω := ω) hi]

end Data

/-! ### What remains for `decomp`

The statement still to be proved (the `FactorScheme` field, with `factor := D.fac`):

```
theorem Data.decomp (D : Data) (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) :
    tproj ∘ ((D.pair ω).sel g).toFun =
      tproj ∘ (composeList ((List.range ((order g S).length + 1)).flatMap fun k =>
        if h : k < (order g S).length then
          [D.piece g S k ω, D.fac ((order g S).get ⟨k, h⟩) (ω ((order g S).get ⟨k, h⟩))]
        else [D.piece g S k ω])).toFun
```

Plan (all ingredients above are proved): with `μ = genMask g ω`, `m = (order g S).length` and
`N` past every slot of `S`,
1. `fwd (D.colours μ g) N = compList ((flat g N).map (D.K μ))` (`fwd_colourMap_eq`);
2. split by `band g S` (`compList_band_split`, sorted by `pairwise_rank_flat` and `band_mono`,
   `B = 2m + 1` by `band_lt`);
3. band `2k`: `K_pieceMask`, `K_genMask` and `fwd_colourMap_eq` give `fwd (D.colours
   (pieceMask g S k ω) g) N`; band `2k + 1`: `compList_single` with `nodup_flat`,
   `eq_order_getElem_of_band`, `band_order_getElem`, and `fac_low` when `o[k]` has level `< 5`;
4. rewrite `(List.range (2m+1)).map Φ` as `(List.range m).flatMap (fun k => [A k, B k]) ++ [A m]`
   and the `flatMap` with `if h : k < m` likewise (`List.range_succ`), absorbing `F₀.sel g` into
   piece `0`, and `composeList_toFun`;
5. let `N → ∞` with `tendsto_compList_seq` (`tendstoUniformly_fwd`, `differentiable_fwdLim`) and
   `tendsto_nhds_unique`.
-/

end Construction

end TorusEoA

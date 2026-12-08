import TorusEoA.OrbitTree
import TorusEoA.SkewProduct
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.List

/-!
# Marks: most visits are isolated along their own path (`lem:marks`, L740–783)

Forward word law at `p = 1/2`. Put `n = 3^r`, `k = K r`, `τ = δ_k/16` (eq:n).

* `BlockLoss`: the incoming `k`-block of a future fails the tree rule from its root.
  `blockRetained_iff` relates it to `BlockRetained` through the skew product.
* Block loss (L748–755): `measurableSet_blockLoss`, `bernoulli_blockLoss_le` (at most
  `Σ_m #discarded(z, m) 2^{-m}`), `discarded_eq_empty` (no discards through a fixed depth at a
  free root for large `r`), `tendsto_blockLoss` (bounded convergence under `ν`).
* Earlier visits (L756–762): `measure_hit_le`, at most one retained `k`-word ends near a fixed
  earlier visit, so a hit has probability `≤ 2^{-k}`.
* Counting (L764–770): `card_nonmarks_le_two_mul`, `card_notGood_le`.
* `integral_nonmarks_le` (the expectation at a fixed scale) and **`tendsto_nonmarks`**
  (`lem:marks`).
-/

open MeasureTheory Filter

namespace TorusEoA

lemma ConservativeMap.marks_torusMap_id (q : Torus) : ConservativeMap.id.torusMap q = q := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma ConservativeMap.marks_torusMap_comp (g f : ConservativeMap) (q : Torus) :
    (g.comp f).torusMap q = g.torusMap (f.torusMap q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

namespace ConservativePair

variable (F : ConservativePair)

/-- The forward word of the first `t` letters, head = last applied letter. -/
def fwdWord (ω : ℕ → Bool) (t : ℕ) : List (Bool × Bool) :=
  (List.ofFn fun i : Fin t => (ω i, true)).reverse

/-- The position `X_t = w_t(x)`. -/
noncomputable def fwdPos (x : Torus) (ω : ℕ → Bool) (t : ℕ) : Torus := F.wordLoc (fwdWord ω t) x

/-- The incoming `k`-block at time `t ≥ k`, as a formal word rooted at `X_{t-k}`. -/
def blockWord (ω : ℕ → Bool) (t k : ℕ) : List (Bool × Bool) :=
  (List.ofFn fun i : Fin k => (ω (t - k + i), true)).reverse

/-- The block is retained: every partial block survives the tree rule rooted at `X_{t−k}`. -/
def BlockRetained (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (t k : ℕ) : Prop :=
  ∀ m ≤ k, (blockWord ω t k).drop (k - m) ∈ F.retained B J r (F.fwdPos x ω (t - k)) m

/-- `t` is a mark (L740): a retained incoming block and isolation at radius `τ` from all other
visits `0 ≤ i ≤ n`. -/
def IsMark (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (n k : ℕ) (τ : ℝ) (t : ℕ) : Prop :=
  k ≤ t ∧ F.BlockRetained B J r x ω t k ∧
    ∀ i ≤ n, i ≠ t → τ < dist (F.fwdPos x ω t) (F.fwdPos x ω i)

/-- Freeness (`lem:graph`): distinct reduced words have distinct values at `x`. -/
def IsFree (x : Torus) : Prop :=
  ∀ w w' : List (Bool × Bool), IsReducedWord w → IsReducedWord w' → w ≠ w' →
    F.wordLoc w x ≠ F.wordLoc w' x

/-! ### Forward segments and positions -/

/-- The `m` forward letters starting at time `s`, head = last letter. -/
def seg (ω : ℕ → Bool) (s m : ℕ) : List (Bool × Bool) :=
  (List.ofFn fun i : Fin m => (ω (s + i), true)).reverse

lemma seg_zero (ω : ℕ → Bool) (s : ℕ) : seg ω s 0 = [] := rfl

lemma seg_succ (ω : ℕ → Bool) (s m : ℕ) : seg ω s (m + 1) = (ω (s + m), true) :: seg ω s m := by
  rw [seg, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp [seg]

lemma length_seg (ω : ℕ → Bool) (s m : ℕ) : (seg ω s m).length = m := by simp [seg]

lemma fwdWord_eq_seg (ω : ℕ → Bool) (t : ℕ) : fwdWord ω t = seg ω 0 t := by
  simp [fwdWord, seg]

lemma blockWord_eq_seg (ω : ℕ → Bool) (t k : ℕ) : blockWord ω t k = seg ω (t - k) k := rfl

lemma seg_shift (ω : ℕ → Bool) (s m : ℕ) : seg ω s m = seg (fun n => ω (n + s)) 0 m := by
  simp only [seg, zero_add, add_comm s]

lemma seg_drop (ω : ℕ → Bool) (s : ℕ) {m k : ℕ} (h : m ≤ k) :
    (seg ω s k).drop (k - m) = seg ω s m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m + (d + 1) - m = (m + d - m) + 1 by omega, ← add_assoc, seg_succ,
      List.drop_succ_cons, ih (by omega)]

lemma seg_congr {ω ω' : ℕ → Bool} {s m : ℕ} (h : ∀ i, s ≤ i → i < s + m → ω i = ω' i) :
    seg ω s m = seg ω' s m := by
  simp only [seg]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  rw [h (s + i) (by omega) (by omega)]

lemma seg_inj {ω ω' : ℕ → Bool} {s m : ℕ} (h : seg ω s m = seg ω' s m) :
    ∀ i, s ≤ i → i < s + m → ω i = ω' i := by
  intro i hi1 hi2
  simp only [seg, List.reverse_inj] at h
  have := congrFun (List.ofFn_inj.mp h) ⟨i - s, by omega⟩
  simp only [Prod.mk.injEq, and_true] at this
  rwa [show s + (i - s) = i by omega] at this

lemma isReducedWord_seg (ω : ℕ → Bool) (s m : ℕ) : IsReducedWord (seg ω s m) := by
  induction m with
  | zero => exact List.IsChain.nil
  | succ m ih =>
    rw [seg_succ]
    refine ih.cons fun y hy => ?_
    cases m with
    | zero => simp [seg_zero] at hy
    | succ m =>
      rw [seg_succ] at hy
      simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
      subst hy
      simp [letterInv]

lemma signedCM_append_torusMap (u v : List (Bool × Bool)) (x : Torus) :
    (F.signedCM (u ++ v)).torusMap x = (F.signedCM v).torusMap ((F.signedCM u).torusMap x) := by
  induction u generalizing x with
  | nil => simp [signedCM, ConservativeMap.marks_torusMap_id]
  | cons a u ih =>
    simp only [List.cons_append, signedCM, ConservativeMap.marks_torusMap_comp]
    exact ih _

lemma wordLoc_nil (x : Torus) : F.wordLoc [] x = x := ConservativeMap.marks_torusMap_id x

lemma wordLoc_cons (a : Bool × Bool) (w : List (Bool × Bool)) (x : Torus) :
    F.wordLoc (a :: w) x = (F.letterCM a).torusMap (F.wordLoc w x) := by
  simp only [wordLoc, List.reverse_cons, signedCM_append_torusMap, signedCM,
    ConservativeMap.marks_torusMap_comp, ConservativeMap.marks_torusMap_id]

lemma letterCM_fwd (b : Bool) : F.letterCM (b, true) = F.sel b := rfl

lemma continuous_wordLoc (w : List (Bool × Bool)) : Continuous (F.wordLoc w) := by
  induction w with
  | nil =>
    have : F.wordLoc [] = id := funext F.wordLoc_nil
    rw [this]; exact continuous_id
  | cons a w ih =>
    have : F.wordLoc (a :: w) = (F.letterCM a).torusMap ∘ F.wordLoc w :=
      funext fun x => F.wordLoc_cons a w x
    rw [this]
    exact (F.letterCM a).continuous_torusMap.comp ih

lemma fwdPos_zero (x : Torus) (ω : ℕ → Bool) : F.fwdPos x ω 0 = x := F.wordLoc_nil x

lemma fwdPos_succ (x : Torus) (ω : ℕ → Bool) (t : ℕ) :
    F.fwdPos x ω (t + 1) = (F.sel (ω t)).torusMap (F.fwdPos x ω t) := by
  simp only [fwdPos, fwdWord_eq_seg, seg_succ, wordLoc_cons, zero_add, letterCM_fwd]

lemma wordLoc_seg (x : Torus) (ω : ℕ → Bool) (s m : ℕ) :
    F.wordLoc (seg ω s m) (F.fwdPos x ω s) = F.fwdPos x ω (s + m) := by
  induction m with
  | zero => simp [seg_zero, wordLoc_nil]
  | succ m ih => rw [seg_succ, wordLoc_cons, ih, letterCM_fwd, ← add_assoc, fwdPos_succ]

lemma fwdPos_congr (x : Torus) {ω ω' : ℕ → Bool} {t : ℕ} (h : ∀ i < t, ω i = ω' i) :
    F.fwdPos x ω t = F.fwdPos x ω' t := by
  simp only [fwdPos, fwdWord_eq_seg]
  rw [seg_congr fun i _ hi => h i (by omega)]

lemma skew_iterate_fwdPos (j : ℕ) (x : Torus) (ω : ℕ → Bool) :
    F.skew^[j] (x, ω) = (F.fwdPos x ω j, fun n => ω (n + j)) := by
  induction j with
  | zero => simp [fwdPos_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, fwdPos_succ]
    simp only [skew, zero_add]
    congr 1
    funext n
    congr 1
    omega

lemma measurable_fwdPos (t : ℕ) : Measurable fun p : Torus × (ℕ → Bool) => F.fwdPos p.1 p.2 t := by
  have : (fun p : Torus × (ℕ → Bool) => F.fwdPos p.1 p.2 t) = fun p => (F.skew^[t] p).1 := by
    funext p; rw [skew_iterate_fwdPos]
  rw [this]
  exact measurable_fst.comp (F.measurable_skew.iterate t)

/-! ### The tree -/

/-- Loss of the incoming `k`-block of a future `p.2` from the root `p.1`. -/
def BlockLoss (B : ℝ) (J r k : ℕ) (p : Torus × (ℕ → Bool)) : Prop :=
  ¬ ∀ m ≤ k, seg p.2 0 m ∈ F.retained B J r p.1 m

lemma blockRetained_iff (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (s k : ℕ) :
    F.BlockRetained B J r x ω (s + k) k ↔ ¬ F.BlockLoss B J r k (F.skew^[s] (x, ω)) := by
  simp only [BlockRetained, BlockLoss, not_not, skew_iterate_fwdPos, blockWord_eq_seg,
    Nat.add_sub_cancel]
  refine forall₂_congr fun m hm => ?_
  rw [seg_drop _ _ hm, seg_shift]

lemma treeData_succ (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) :
    F.treeData B J r x (j + 1) =
      ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1,
        (F.treeStep B J r x (j + 1) ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1)
          (F.treeData B J r x j).2.1).1,
        (F.treeStep B J r x (j + 1) ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1)
          (F.treeData B J r x j).2.1).2) := rfl

lemma retained_zero (B : ℝ) (J r : ℕ) (x : Torus) : F.retained B J r x 0 = {[]} := rfl

lemma retained_subset_older (B : ℝ) (J r : ℕ) (x : Torus) :
    ∀ j, ∀ m ≤ j, F.retained B J r x m ⊆
      (F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1 := by
  intro j
  induction j with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact Finset.subset_union_right
  | succ j ih =>
    intro m hm
    rcases Nat.lt_or_ge m (j + 1) with h | h
    · refine (ih m (by omega)).trans ?_
      rw [treeData_succ]
      exact Finset.subset_union_left
    · obtain rfl : m = j + 1 := by omega
      exact Finset.subset_union_right

open Classical in
lemma mem_retained_succ_iff (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) (c : List (Bool × Bool)) :
    c ∈ F.retained B J r x (j + 1) ↔
      (c ∈ (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c)) ∧
      ¬ ((∃ u ∈ ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1) ∪
              (F.treeData B J r x j).2.1,
            dist (F.wordLoc c x) (F.wordLoc u x) ≤ treeDelta B J r (j + 1)) ∨
        (∃ c' ∈ (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c), c' ≠ c ∧
            dist (F.wordLoc c x) (F.wordLoc c' x) ≤ treeDelta B J r (j + 1))) := by
  simp only [retained, treeData_succ, treeStep, Finset.mem_filter]

open Classical in
lemma mem_discarded_succ_iff (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) (c : List (Bool × Bool)) :
    c ∈ F.discarded B J r x (j + 1) ↔
      (c ∈ (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c)) ∧
      ((∃ u ∈ ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1) ∪
              (F.treeData B J r x j).2.1,
            dist (F.wordLoc c x) (F.wordLoc u x) ≤ treeDelta B J r (j + 1)) ∨
        (∃ c' ∈ (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c), c' ≠ c ∧
            dist (F.wordLoc c x) (F.wordLoc c' x) ≤ treeDelta B J r (j + 1))) := by
  simp only [discarded, treeData_succ, treeStep, Finset.mem_filter]
  rfl

/-- Distinct retained vertices of one depth `j ≥ 1` are `δ_j`-separated. -/
lemma dist_retained_sibling (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ)
    {c c' : List (Bool × Bool)} (hc : c ∈ F.retained B J r x (j + 1))
    (hc' : c' ∈ F.retained B J r x (j + 1)) (hne : c ≠ c') :
    treeDelta B J r (j + 1) < dist (F.wordLoc c x) (F.wordLoc c' x) := by
  rw [mem_retained_succ_iff] at hc hc'
  by_contra h
  exact hc.2 (Or.inr ⟨c', hc'.1, Ne.symm hne, not_lt.mp h⟩)

/-- A retained vertex of depth `j ≥ 1` is `δ_j`-far from every retained vertex of smaller
depth. -/
lemma dist_retained_older (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ)
    {c v : List (Bool × Bool)} {m : ℕ} (hm : m ≤ j) (hc : c ∈ F.retained B J r x (j + 1))
    (hv : v ∈ F.retained B J r x m) :
    treeDelta B J r (j + 1) < dist (F.wordLoc c x) (F.wordLoc v x) := by
  rw [mem_retained_succ_iff] at hc
  by_contra h
  exact hc.2 (Or.inl ⟨v, Finset.mem_union_left _ (F.retained_subset_older B J r x j m hm hv),
    not_lt.mp h⟩)

/-- A forward child of a retained vertex that is not retained is discarded. -/
lemma mem_discarded_of_not_retained (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) (b : Bool)
    {v : List (Bool × Bool)} (hv : v ∈ F.retained B J r x j)
    (hred : IsReducedWord ((b, true) :: v))
    (hnot : (b, true) :: v ∉ F.retained B J r x (j + 1)) :
    (b, true) :: v ∈ F.discarded B J r x (j + 1) := by
  classical
  have hcand : (b, true) :: v ∈ (((F.retained B J r x j).biUnion fun v =>
      (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
        fun c => IsReducedWord c) := by
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨⟨v, hv, (b, true), rfl⟩, hred⟩
  rw [mem_retained_succ_iff] at hnot
  rw [mem_discarded_succ_iff]
  refine ⟨hcand, ?_⟩
  by_contra h
  exact hnot ⟨hcand, h⟩

/-- A lost block passes through a discarded vertex at some depth `1 ≤ m ≤ k`. -/
lemma exists_discarded_of_blockLoss (B : ℝ) (J r k : ℕ) (p : Torus × (ℕ → Bool))
    (h : F.BlockLoss B J r k p) :
    ∃ m ∈ Finset.Icc 1 k, seg p.2 0 m ∈ F.discarded B J r p.1 m := by
  classical
  simp only [BlockLoss, not_forall] at h
  have hex : ∃ m, m ≤ k ∧ seg p.2 0 m ∉ F.retained B J r p.1 m := by
    obtain ⟨m, hm, h⟩ := h; exact ⟨m, hm, h⟩
  let m := Nat.find hex
  have hm : m ≤ k ∧ seg p.2 0 m ∉ F.retained B J r p.1 m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm.2
    rw [h0, seg_zero, retained_zero]
    exact Finset.mem_singleton_self _
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hprev : seg p.2 0 m' ∈ F.retained B J r p.1 m' := by
    by_contra hc
    have := Nat.find_min hex (show m' < m by omega)
    exact this ⟨by omega, hc⟩
  refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm.1⟩, ?_⟩
  have h2 := hm.2
  rw [hm'] at h2 ⊢
  rw [seg_succ] at h2 ⊢
  have hred := isReducedWord_seg p.2 0 (m' + 1)
  rw [seg_succ] at hred
  exact F.mem_discarded_of_not_retained B J r p.1 m' _ hprev hred h2

/-! ### Counting (L764–770) -/

lemma blockRetained_iff_seg (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (s k : ℕ) :
    F.BlockRetained B J r x ω (s + k) k ↔
      ∀ m ≤ k, seg ω s m ∈ F.retained B J r (F.fwdPos x ω s) m := by
  simp only [BlockRetained, blockWord_eq_seg, Nat.add_sub_cancel]
  refine forall₂_congr fun m hm => ?_
  rw [seg_drop _ _ hm]

/-- Inside a retained block the endpoint is `δ_k`-far from the earlier block vertices. -/
lemma dist_block_lt (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (s k i : ℕ)
    (hret : F.BlockRetained B J r x ω (s + k) k) (hi1 : s ≤ i) (hi2 : i < s + k) :
    treeDelta B J r k < dist (F.fwdPos x ω (s + k)) (F.fwdPos x ω i) := by
  rw [blockRetained_iff_seg] at hret
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := hret (j + 1) le_rfl
  have h2 := hret (i - s) (by omega)
  have := F.dist_retained_older B J r (F.fwdPos x ω s) j (by omega) h1 h2
  rwa [wordLoc_seg, wordLoc_seg, show s + (i - s) = i by omega] at this

/-- A good time: retained incoming block and no earlier visit within `4τ`. -/
def GoodTime (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (k : ℕ) (τ : ℝ) (t : ℕ) : Prop :=
  k ≤ t ∧ F.BlockRetained B J r x ω t k ∧
    ∀ i < t, 4 * τ < dist (F.fwdPos x ω t) (F.fwdPos x ω i)

open Classical in
/-- Each good non-mark is spoiled by a distinct bad visit (L766–770). -/
lemma card_nonmarks_le_two_mul (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (n k : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    ((Finset.range n).filter fun t => ¬ F.IsMark B J r x ω n k τ t).card ≤
      2 * ((Finset.range (n + 1)).filter fun t => ¬ F.GoodTime B J r x ω k τ t).card := by
  set NM := (Finset.range n).filter fun t => ¬ F.IsMark B J r x ω n k τ t
  set Bad := (Finset.range (n + 1)).filter fun t => ¬ F.GoodTime B J r x ω k τ t
  set X := F.fwdPos x ω
  have h1 : (NM.filter fun t => ¬ F.GoodTime B J r x ω k τ t).card ≤ Bad.card := by
    refine Finset.card_le_card fun t ht => ?_
    simp only [NM, Bad, Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨by omega, ht.2⟩
  have h2 : (NM.filter fun t => F.GoodTime B J r x ω k τ t).card ≤ Bad.card := by
    let φ : ℕ → ℕ := fun t =>
      if h : ∃ i, i ≤ n ∧ i ≠ t ∧ dist (X t) (X i) ≤ τ then Classical.choose h else 0
    have hφ : ∀ t ∈ NM.filter fun t => F.GoodTime B J r x ω k τ t,
        φ t ≤ n ∧ φ t ≠ t ∧ dist (X t) (X (φ t)) ≤ τ := by
      intro t ht
      simp only [NM, Finset.mem_filter, Finset.mem_range] at ht
      have hex : ∃ i, i ≤ n ∧ i ≠ t ∧ dist (X t) (X i) ≤ τ := by
        by_contra hne
        push Not at hne
        exact ht.1.2 ⟨ht.2.1, ht.2.2.1, fun i hi hit => hne i hi hit⟩
      simp only [φ, dite_eq_left hex]
      exact Classical.choose_spec hex
    refine Finset.card_le_card_of_injOn φ (fun t ht => ?_) (fun t ht t' ht' heq => ?_)
    · obtain ⟨hn, hne, hd⟩ := hφ t ht
      have hgood := (Finset.mem_filter.mp ht).2
      have : φ t ∈ Bad := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hg => ?_⟩
        rcases lt_or_gt_of_ne hne with h | h
        · have := hgood.2.2 _ h; linarith
        · have := hg.2.2 t h; rw [dist_comm] at this; linarith
      exact this
    · have ht0 := hφ t ht
      have ht0' := hφ t' ht'
      have hg := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).2
      have hd : dist (X t) (X t') ≤ 2 * τ := by
        have := dist_triangle (X t) (X (φ t)) (X t')
        rw [heq, dist_comm (X (φ t')) (X t')] at this
        rw [heq] at ht0
        linarith [ht0.2.2, ht0'.2.2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hg'.2.2 t h; rw [dist_comm] at this; linarith
      · have := hg.2.2 t' h; linarith
  have := Finset.card_filter_add_card_filter_not
    (s := NM) (fun t => F.GoodTime B J r x ω k τ t)
  omega

open Classical in
/-- Bad times: the first `k`, lost blocks, and hits of earlier visits (L756–764). -/
lemma card_notGood_le (B : ℝ) (J r : ℕ) (x : Torus) (ω : ℕ → Bool) (n k : ℕ) (τ : ℝ)
    (hk : 1 ≤ k) (hδ : 4 * τ ≤ treeDelta B J r k) :
    ((Finset.range (n + 1)).filter fun t => ¬ F.GoodTime B J r x ω k τ t).card ≤
      k + ∑ s ∈ Finset.range (n + 1),
        ((if ¬ F.BlockRetained B J r x ω (s + k) k then 1 else 0) +
          ∑ i ∈ Finset.range (s + 1),
            if F.BlockRetained B J r x ω (s + k) k ∧
              dist (F.fwdPos x ω (s + k)) (F.fwdPos x ω i) ≤ 4 * τ then 1 else 0) := by
  set X := F.fwdPos x ω
  set S1 := (Finset.range (n + 1)).filter fun s => ¬ F.BlockRetained B J r x ω (s + k) k
  set S2 := (Finset.range (n + 1)).filter fun s => ∃ i ∈ Finset.range (s + 1),
    F.BlockRetained B J r x ω (s + k) k ∧ dist (X (s + k)) (X i) ≤ 4 * τ
  have hsub : ((Finset.range (n + 1)).filter fun t => ¬ F.GoodTime B J r x ω k τ t) ⊆
      Finset.range k ∪ (S1.image fun s => s + k) ∪ (S2.image fun s => s + k) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    rcases Nat.lt_or_ge t k with htk | htk
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr htk))
    obtain ⟨s, rfl⟩ : ∃ s, t = s + k := ⟨t - k, by omega⟩
    by_cases hret : F.BlockRetained B J r x ω (s + k) k
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩)
      simp only [S2, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have : ¬ ∀ i < s + k, 4 * τ < dist (X (s + k)) (X i) := fun h => ht.2 ⟨htk, hret, h⟩
      push Not at this
      obtain ⟨i, hi, hd⟩ := this
      refine ⟨i, ?_, hret, hd⟩
      by_contra hsi
      have := F.dist_block_lt B J r x ω s k i hret (by omega) hi
      linarith
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩))
      simp only [S1, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hret⟩
  have hS2 : S2.card ≤ ∑ s ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (s + 1),
      if F.BlockRetained B J r x ω (s + k) k ∧ dist (X (s + k)) (X i) ≤ 4 * τ then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · obtain ⟨i, hi, hh⟩ := h
      exact Finset.single_le_sum (f := fun i => if F.BlockRetained B J r x ω (s + k) k ∧
        dist (X (s + k)) (X i) ≤ 4 * τ then 1 else 0) (fun _ _ => Nat.zero_le _) hi |>.trans'
        (by simp [hh])
    · exact Nat.zero_le _
  have hS1 : S1.card = ∑ s ∈ Finset.range (n + 1),
      if ¬ F.BlockRetained B J r x ω (s + k) k then 1 else 0 := Finset.card_filter _ _
  calc _ ≤ (Finset.range k ∪ (S1.image fun s => s + k) ∪ (S2.image fun s => s + k)).card :=
        Finset.card_le_card hsub
    _ ≤ k + S1.card + S2.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans ?_) Finset.card_image_le
        rw [Finset.card_range]
        exact add_le_add le_rfl Finset.card_image_le
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← hS1, add_assoc]
        exact add_le_add le_rfl (add_le_add le_rfl hS2)

/-! ### At most one retained block ends near a fixed earlier visit -/

/-- The hit event at time `s + k` against the visit `i`. -/
def HitEvent (B : ℝ) (J r : ℕ) (s k i : ℕ) (ρ : ℝ) (x : Torus) (ω : ℕ → Bool) : Prop :=
  F.BlockRetained B J r x ω (s + k) k ∧
    dist (F.fwdPos x ω (s + k)) (F.fwdPos x ω i) ≤ ρ

lemma hitEvent_congr (B : ℝ) (J r : ℕ) (s k i : ℕ) (hi : i ≤ s) (ρ : ℝ) (x : Torus)
    {ω ω' : ℕ → Bool} (h : ∀ n < s + k, ω n = ω' n) :
    F.HitEvent B J r s k i ρ x ω ↔ F.HitEvent B J r s k i ρ x ω' := by
  have hb : blockWord ω (s + k) k = blockWord ω' (s + k) k := by
    rw [blockWord_eq_seg, blockWord_eq_seg]
    exact seg_congr fun n _ hn => h n (by omega)
  have hs : F.fwdPos x ω (s + k - k) = F.fwdPos x ω' (s + k - k) :=
    F.fwdPos_congr x fun n hn => h n (by omega)
  have ht : F.fwdPos x ω (s + k) = F.fwdPos x ω' (s + k) := F.fwdPos_congr x h
  have hi' : F.fwdPos x ω i = F.fwdPos x ω' i := F.fwdPos_congr x fun n hn => h n (by omega)
  simp only [HitEvent, BlockRetained, hb, hs, ht, hi']

/-- Two futures with the same first `s` letters that both hit coincide through `s + k`. -/
lemma hitEvent_unique (B : ℝ) (J r : ℕ) (s k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ s) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (x : Torus) {ω ω' : ℕ → Bool}
    (h : F.HitEvent B J r s k i ρ x ω) (h' : F.HitEvent B J r s k i ρ x ω')
    (hpre : ∀ n < s, ω n = ω' n) : ∀ n < s + k, ω n = ω' n := by
  have hXs : F.fwdPos x ω s = F.fwdPos x ω' s := F.fwdPos_congr x hpre
  have hXi : F.fwdPos x ω i = F.fwdPos x ω' i :=
    F.fwdPos_congr x fun n hn => hpre n (by omega)
  have hret : ∀ {η : ℕ → Bool}, F.HitEvent B J r s k i ρ x η →
      seg η s k ∈ F.retained B J r (F.fwdPos x η s) k := by
    intro η hη
    have := hη.1 k le_rfl
    rwa [Nat.sub_self, List.drop_zero, blockWord_eq_seg, Nat.add_sub_cancel] at this
  have hc := hret h
  have hc' := hret h'
  rw [← hXs] at hc'
  have hseg : seg ω s k = seg ω' s k := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hsep := F.dist_retained_sibling B J r (F.fwdPos x ω s) j hc hc' hne
    rw [F.wordLoc_seg x ω s, hXs, F.wordLoc_seg x ω' s] at hsep
    have h1 := h.2
    have h2 := h'.2
    rw [← hXi] at h2
    have := dist_triangle_right (F.fwdPos x ω (s + (j + 1))) (F.fwdPos x ω' (s + (j + 1)))
      (F.fwdPos x ω i)
    linarith
  intro n hn
  rcases Nat.lt_or_ge n s with h1 | h1
  · exact hpre n h1
  · exact seg_inj hseg n h1 hn

/-- The extension of a finite word by `false`. -/
def extWord {l : ℕ} (a : Fin l → Bool) : ℕ → Bool := fun n => if h : n < l then a ⟨n, h⟩ else false

lemma extWord_prefix {l : ℕ} (ω : ℕ → Bool) : ∀ n < l, extWord (prefixMap l ω) n = ω n := by
  intro n hn
  simp [extWord, hn, prefixMap]

/-- The slice bound: given the root, the hit has probability at most `2^{-k}`. -/
lemma bernoulli_hit_le (B : ℝ) (J r : ℕ) (s k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ s) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (x : Torus) :
    bernoulli {ω | F.HitEvent B J r s k i ρ x ω} ≤ (2⁻¹ : ENNReal) ^ k := by
  classical
  let A : Finset (Fin (s + k) → Bool) :=
    Finset.univ.filter fun a => F.HitEvent B J r s k i ρ x (extWord a)
  have hsub : {ω | F.HitEvent B J r s k i ρ x ω} ⊆
      ⋃ a ∈ A, prefixMap (s + k) ⁻¹' {a} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨prefixMap (s + k) ω, ?_, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (F.hitEvent_congr B J r s k i hi ρ x (extWord_prefix ω)).mpr hω
  have hcard : A.card ≤ 2 ^ s := by
    let f : (Fin (s + k) → Bool) → (Fin s → Bool) := fun a j => a (Fin.castLE (by omega) j)
    have := Finset.card_le_card_of_injOn (s := A) (t := (Finset.univ : Finset (Fin s → Bool))) f
      (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
    intro a ha a' ha' heq
    simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
    have hpre : ∀ n < s, extWord a n = extWord a' n := by
      intro n hn
      have := congrFun heq ⟨n, hn⟩
      simpa [f, extWord, show n < s + k by omega] using this
    have hall := F.hitEvent_unique B J r s k i hk hi ρ hρ x ha ha' hpre
    funext j
    have := hall j j.2
    simpa [extWord, j.2] using this
  calc bernoulli {ω | F.HitEvent B J r s k i ρ x ω}
      ≤ bernoulli (⋃ a ∈ A, prefixMap (s + k) ⁻¹' {a}) := measure_mono hsub
    _ ≤ ∑ a ∈ A, bernoulli (prefixMap (s + k) ⁻¹' {a}) := measure_biUnion_finset_le _ _
    _ = A.card * (2⁻¹ : ENNReal) ^ (s + k) := by
        simp [bernoulli_prefix_preimage]
    _ ≤ (2 ^ s : ENNReal) * (2⁻¹ : ENNReal) ^ (s + k) := by
        gcongr
        exact_mod_cast hcard
    _ = (2⁻¹ : ENNReal) ^ k := by
        rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero
          ENNReal.ofNat_ne_top, one_pow, one_mul]

theorem measure_hit_le (B : ℝ) (J r : ℕ) (s k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ s) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hmeas : MeasurableSet {p : Torus × (ℕ → Bool) | F.BlockRetained B J r p.1 p.2 (s + k) k ∧
      dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ ρ}) :
    (ν.prod bernoulli) {p : Torus × (ℕ → Bool) | F.BlockRetained B J r p.1 p.2 (s + k) k ∧
      dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ ρ} ≤ (2⁻¹ : ENNReal) ^ k := by
  rw [Measure.prod_apply hmeas]
  calc ∫⁻ x, bernoulli (Prod.mk x ⁻¹' {p : Torus × (ℕ → Bool) |
        F.BlockRetained B J r p.1 p.2 (s + k) k ∧
        dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ ρ}) ∂ν
      ≤ ∫⁻ _, (2⁻¹ : ENNReal) ^ k ∂ν := by
        refine lintegral_mono fun x => ?_
        exact F.bernoulli_hit_le B J r s k i hk hi ρ hρ x
    _ = (2⁻¹ : ENNReal) ^ k := by simp


/-! ### Measurability of the tree (fork D) -/

lemma measurable_dist_le (u v : List (Bool × Bool)) (δ : ℝ) :
    Measurable fun x : Torus => dist (F.wordLoc u x) (F.wordLoc v x) ≤ δ :=
  measurableSet_setOfPred.mp (measurableSet_le
    ((F.continuous_wordLoc u).dist (F.continuous_wordLoc v)).measurable measurable_const)

lemma measurable_mem_treeData (B : ℝ) (J r : ℕ) (j : ℕ) :
    ∀ c : List (Bool × Bool), Measurable (fun x => c ∈ (F.treeData B J r x j).1) ∧
      Measurable (fun x => c ∈ (F.treeData B J r x j).2.1) ∧
      Measurable (fun x => c ∈ (F.treeData B J r x j).2.2) := by
  classical
  induction j with
  | zero => intro c; exact ⟨measurable_const, measurable_const, measurable_const⟩
  | succ j ih =>
    intro c
    have hcand : ∀ c : List (Bool × Bool), Measurable fun x => c ∈
        (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c) := by
      intro c
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Measurable.and (Measurable.exists fun v => Measurable.and (ih v).2.1
        measurable_const) measurable_const
    have hclose : Measurable fun x =>
        ((∃ u ∈ ((F.treeData B J r x j).1 ∪ (F.treeData B J r x j).2.1) ∪
              (F.treeData B J r x j).2.1,
            dist (F.wordLoc c x) (F.wordLoc u x) ≤ treeDelta B J r (j + 1)) ∨
        (∃ c' ∈ (((F.retained B J r x j).biUnion fun v =>
          (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
            fun c => IsReducedWord c), c' ≠ c ∧
            dist (F.wordLoc c x) (F.wordLoc c' x) ≤ treeDelta B J r (j + 1))) := by
      refine Measurable.or (Measurable.exists fun u => Measurable.and ?_ ?_)
        (Measurable.exists fun c' => Measurable.and (hcand c') ?_)
      · simp only [Finset.mem_union]
        exact ((ih u).1.or (ih u).2.1).or (ih u).2.1
      · exact F.measurable_dist_le c u _
      · exact measurable_const.and (F.measurable_dist_le c c' _)
    refine ⟨?_, ?_, ?_⟩
    · simp only [treeData_succ, Finset.mem_union]
      exact (ih c).1.or (ih c).2.1
    · have : (fun x => c ∈ (F.treeData B J r x (j + 1)).2.1) =
          fun x => c ∈ F.retained B J r x (j + 1) := rfl
      rw [this]
      simp only [mem_retained_succ_iff]
      exact (hcand c).and hclose.not
    · have : (fun x => c ∈ (F.treeData B J r x (j + 1)).2.2) =
          fun x => c ∈ F.discarded B J r x (j + 1) := rfl
      rw [this]
      simp only [mem_discarded_succ_iff]
      exact (hcand c).and hclose

lemma measurable_mem_retained (B : ℝ) (J r m : ℕ) (c : List (Bool × Bool)) :
    Measurable fun x => c ∈ F.retained B J r x m :=
  (F.measurable_mem_treeData B J r m c).2.1

/-- An extension of a finite prefix. -/
def extPrefix (k : ℕ) (w : Fin k → Bool) : ℕ → Bool := fun n => if h : n < k then w ⟨n, h⟩ else false

theorem measurableSet_blockLoss (B : ℝ) (J r k : ℕ) :
    MeasurableSet {p : Torus × (ℕ → Bool) | F.BlockLoss B J r k p} := by
  have hQ : Measurable fun q : Torus × (Fin k → Bool) =>
      F.BlockLoss B J r k (q.1, extPrefix k q.2) := by
    refine measurable_from_prod_countable_left fun w => ?_
    simp only [BlockLoss]
    exact Measurable.not (Measurable.forall fun m => Measurable.imp measurable_const
      (F.measurable_mem_retained B J r m _))
  have heq : {p : Torus × (ℕ → Bool) | F.BlockLoss B J r k p} =
      (fun p : Torus × (ℕ → Bool) => (p.1, prefixMap k p.2)) ⁻¹'
        {q | F.BlockLoss B J r k (q.1, extPrefix k q.2)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, BlockLoss]
    refine not_congr (forall₂_congr fun m hm => ?_)
    rw [seg_congr (ω' := extPrefix k (prefixMap k p.2)) fun i _ hi => ?_]
    simp [extPrefix, prefixMap, show i < k by omega]
  rw [heq]
  exact (measurableSet_setOfPred.mpr hQ).preimage
    (measurable_fst.prodMk ((measurable_prefixMap k).comp measurable_snd))

/-! ### Loss of the incoming block (fork D) -/

lemma bernoulli_seg_eq_le (m : ℕ) (d : List (Bool × Bool)) :
    bernoulli {ω : ℕ → Bool | seg ω 0 m = d} ≤ (2⁻¹ : ENNReal) ^ m := by
  by_cases h : ∃ ω₀, seg ω₀ 0 m = d
  · obtain ⟨ω₀, rfl⟩ := h
    calc bernoulli {ω | seg ω 0 m = seg ω₀ 0 m}
        ≤ bernoulli (prefixMap m ⁻¹' {prefixMap m ω₀}) := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          funext i
          exact seg_inj hω i (Nat.zero_le _) (by simp)
      _ = _ := bernoulli_prefix_preimage m _
  · push Not at h
    have : {ω : ℕ → Bool | seg ω 0 m = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => h ω hω
    rw [this, measure_empty]
    exact bot_le

lemma bernoulli_blockLoss_le (B : ℝ) (J r k : ℕ) (z : Torus) :
    bernoulli {ω | F.BlockLoss B J r k (z, ω)} ≤
      ∑ m ∈ Finset.Icc 1 k, ((F.discarded B J r z m).card : ENNReal) * (2⁻¹ : ENNReal) ^ m := by
  calc bernoulli {ω | F.BlockLoss B J r k (z, ω)}
      ≤ bernoulli (⋃ m ∈ Finset.Icc 1 k, ⋃ d ∈ F.discarded B J r z m,
          {ω : ℕ → Bool | seg ω 0 m = d}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨m, hm, hd⟩ := F.exists_discarded_of_blockLoss B J r k (z, ω) hω
        simp only [Set.mem_iUnion]
        exact ⟨m, hm, _, hd, rfl⟩
    _ ≤ ∑ m ∈ Finset.Icc 1 k, bernoulli (⋃ d ∈ F.discarded B J r z m,
          {ω : ℕ → Bool | seg ω 0 m = d}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 k, ∑ d ∈ F.discarded B J r z m,
          bernoulli {ω : ℕ → Bool | seg ω 0 m = d} :=
        Finset.sum_le_sum fun m _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 k, ∑ d ∈ F.discarded B J r z m, (2⁻¹ : ENNReal) ^ m :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun d _ => bernoulli_seg_eq_le m d
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Tree words are reduced, of the right lengths. -/
lemma treeData_words (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) :
    (∀ v ∈ (F.treeData B J r x j).1, IsReducedWord v ∧ v.length < j) ∧
      (∀ v ∈ (F.treeData B J r x j).2.1, IsReducedWord v ∧ v.length = j) := by
  induction j with
  | zero =>
    refine ⟨fun v hv => by simp [treeData] at hv, fun v hv => ?_⟩
    have : v = [] := by simpa [treeData] using hv
    subst this
    exact ⟨List.IsChain.nil, rfl⟩
  | succ j ih =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp only [treeData_succ, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact ⟨(ih.1 v hv).1, by have := (ih.1 v hv).2; omega⟩
      · exact ⟨(ih.2 v hv).1, by have := (ih.2 v hv).2; omega⟩
    · change v ∈ F.retained B J r x (j + 1) at hv
      rw [mem_retained_succ_iff] at hv
      obtain ⟨hc, -⟩ := hv
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and] at hc
      obtain ⟨⟨u, hu, a, rfl⟩, hred⟩ := hc
      exact ⟨hred, by simp [(ih.2 u hu).2]⟩

lemma treeDelta_le_exp (B : ℝ) (hB : 1 ≤ B) (J r j : ℕ) :
    treeDelta B J r j ≤ Real.exp (-(r : ℝ)) := by
  unfold treeDelta
  apply Real.exp_le_exp.mpr
  have h1 : (1 : ℝ) ≤ B ^ ((j + J - 1) / J) := one_le_pow₀ hB
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

open Classical in
/-- If the reduced words through depth `j₀` are `e^{-r}`-separated at `x`, nothing is
discarded through depth `j₀`. -/
lemma discarded_eq_empty (B : ℝ) (hB : 1 ≤ B) (J r : ℕ) (x : Torus) (j₀ : ℕ)
    (hsep : ∀ u v : List (Bool × Bool), IsReducedWord u → IsReducedWord v → u.length ≤ j₀ →
      v.length ≤ j₀ → u ≠ v → Real.exp (-(r : ℝ)) < dist (F.wordLoc u x) (F.wordLoc v x)) :
    ∀ m, m ≤ j₀ → F.discarded B J r x m = ∅ := by
  intro m hm
  cases m with
  | zero => rfl
  | succ j =>
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    rw [mem_discarded_succ_iff] at hc
    obtain ⟨hcand, hclose⟩ := hc
    have hcw : ∀ c ∈ (((F.retained B J r x j).biUnion fun v =>
        (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
          fun c => IsReducedWord c), IsReducedWord c ∧ c.length = j + 1 := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and] at hc
      obtain ⟨⟨u, hu, a, rfl⟩, hred⟩ := hc
      exact ⟨hred, by simp [((F.treeData_words B J r x j).2 u hu).2]⟩
    obtain ⟨hcr, hcl⟩ := hcw c hcand
    have hδ := treeDelta_le_exp B hB J r (j + 1)
    rcases hclose with ⟨u, hu, hd⟩ | ⟨c', hc', hne, hd⟩
    · have hu' : IsReducedWord u ∧ u.length ≤ j := by
        simp only [Finset.mem_union] at hu
        have hw := F.treeData_words B J r x j
        rcases hu with (hu | hu) | hu
        · exact ⟨(hw.1 u hu).1, by have := (hw.1 u hu).2; omega⟩
        · exact ⟨(hw.2 u hu).1, by have := (hw.2 u hu).2; omega⟩
        · exact ⟨(hw.2 u hu).1, by have := (hw.2 u hu).2; omega⟩
      have hne : c ≠ u := fun h => by subst h; omega
      have := hsep c u hcr hu'.1 (by omega) (by omega) hne
      linarith
    · obtain ⟨hcr', hcl'⟩ := hcw c' hc'
      have := hsep c c' hcr hcr' (by omega) (by omega) (fun h => hne h.symm)
      linarith

lemma eventually_sep (x : Torus) (hx : F.IsFree x) (j₀ : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ u v : List (Bool × Bool), IsReducedWord u → IsReducedWord v →
      u.length ≤ j₀ → v.length ≤ j₀ → u ≠ v →
        Real.exp (-(r : ℝ)) < dist (F.wordLoc u x) (F.wordLoc v x) := by
  have hfin : ({l : List (Bool × Bool) | l.length ≤ j₀} ×ˢ
      {l : List (Bool × Bool) | l.length ≤ j₀}).Finite :=
    (List.finite_length_le _ _).prod (List.finite_length_le _ _)
  have hexp : Tendsto (fun r : ℕ => Real.exp (-(r : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have key := (Filter.eventually_all_finite hfin (l := atTop)
    (p := fun (q : List (Bool × Bool) × List (Bool × Bool)) (r : ℕ) =>
      IsReducedWord q.1 → IsReducedWord q.2 → q.1 ≠ q.2 →
        Real.exp (-(r : ℝ)) < dist (F.wordLoc q.1 x) (F.wordLoc q.2 x))).mpr ?_
  · filter_upwards [key] with r hr u v hu hv hlu hlv hne
    exact hr (u, v) ⟨hlu, hlv⟩ hu hv hne
  · intro q _
    by_cases h : IsReducedWord q.1 ∧ IsReducedWord q.2 ∧ q.1 ≠ q.2
    · have hpos : 0 < dist (F.wordLoc q.1 x) (F.wordLoc q.2 x) :=
        dist_pos.mpr (hx _ _ h.1 h.2.1 h.2.2)
      filter_upwards [hexp.eventually (gt_mem_nhds hpos)] with r hr _ _ _ using hr
    · exact Eventually.of_forall fun r h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h

lemma sum_Ico_inv_two_pow_le (a n : ℕ) :
    ∑ m ∈ Finset.Ico a (a + n), (2⁻¹ : ENNReal) ^ m ≤ 2 * 2⁻¹ ^ a := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  calc ∑ i ∈ Finset.range n, (2⁻¹ : ENNReal) ^ i ≤ ∑' i, (2⁻¹ : ENNReal) ^ i :=
        sum_le_tsum _
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

lemma tendsto_bernoulli_blockLoss (B : ℝ) (hB : 1 < B) (J K : ℕ) (htree : F.TreeLossBound B J)
    (z : Torus) (hz : F.IsFree z) :
    Tendsto (fun r : ℕ => bernoulli {ω | F.BlockLoss B J r (K * r) (z, ω)}) atTop (nhds 0) := by
  obtain ⟨r₀, C, hC⟩ := htree
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hg : Tendsto (fun j : ℕ => (C : ENNReal) * (2⁻¹ : ENNReal) ^ j) atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
      (a := (C : ENNReal)) (Or.inr (ENNReal.natCast_ne_top C))
    simpa using this
  obtain ⟨j₀, hj₀⟩ := ((ENNReal.tendsto_nhds_zero.mp hg) ε hε).exists
  filter_upwards [eventually_ge_atTop r₀, F.eventually_sep z hz j₀] with r hr hsep
  have hdisc := F.discarded_eq_empty B hB.le J r z j₀ hsep
  calc bernoulli {ω | F.BlockLoss B J r (K * r) (z, ω)}
      ≤ ∑ m ∈ Finset.Icc 1 (K * r), ((F.discarded B J r z m).card : ENNReal) * 2⁻¹ ^ m :=
        F.bernoulli_blockLoss_le B J r _ z
    _ ≤ ∑ m ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + K * r), (C : ENNReal) * 2⁻¹ ^ m := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (K * r)) (fun m => j₀ < m)]
        have h1 : ∑ m ∈ (Finset.Icc 1 (K * r)).filter (fun m => ¬ j₀ < m),
            ((F.discarded B J r z m).card : ENNReal) * 2⁻¹ ^ m = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          simp only [Finset.mem_filter, not_lt] at hm
          rw [hdisc m hm.2]
          simp
        rw [h1, add_zero]
        calc _ ≤ ∑ m ∈ (Finset.Icc 1 (K * r)).filter (fun m => j₀ < m),
              (C : ENNReal) * 2⁻¹ ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm
              gcongr
              exact_mod_cast hC r hr z m hm.1.1
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset fun m hm => ?_
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm
              simp only [Finset.mem_Ico]
              omega
    _ = C * ∑ m ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + K * r), (2⁻¹ : ENNReal) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ C * (2 * 2⁻¹ ^ (j₀ + 1)) := by
        gcongr
        exact sum_Ico_inv_two_pow_le _ _
    _ = C * 2⁻¹ ^ j₀ := by
        congr 1
        rw [pow_succ, mul_comm ((2⁻¹ : ENNReal) ^ j₀) 2⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ ε := hj₀

theorem tendsto_blockLoss (B : ℝ) (hB : 1 < B) (J K : ℕ) (htree : F.TreeLossBound B J)
    (ν : Measure Torus) [IsProbabilityMeasure ν] (hfree : ∀ᵐ x ∂ν, F.IsFree x) :
    Tendsto (fun r : ℕ => (ν.prod bernoulli) {p | F.BlockLoss B J r (K * r) p}) atTop
      (nhds 0) := by
  have hmeas := fun r : ℕ => F.measurableSet_blockLoss B J r (K * r)
  have heq : ∀ r : ℕ, (ν.prod bernoulli) {p | F.BlockLoss B J r (K * r) p} =
      ∫⁻ z, bernoulli (Prod.mk z ⁻¹' {p | F.BlockLoss B J r (K * r) p}) ∂ν :=
    fun r => Measure.prod_apply (hmeas r)
  simp_rw [heq]
  have h0 : (0 : ENNReal) = ∫⁻ _z, (0 : ENNReal) ∂ν := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun r => measurable_measure_prodMk_left (hmeas r))
    (fun r => ae_of_all _ fun z => prob_le_one) (by simp) ?_
  filter_upwards [hfree] with z hz
  exact F.tendsto_bernoulli_blockLoss B hB J K htree z hz

/-! ### Expectations (L748–770) -/

lemma integrable_ite_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → Prop) [DecidablePred P] (hP : MeasurableSet {a | P a}) :
    Integrable (fun a => if P a then (1 : ℝ) else 0) μ ∧
      ∫ a, (if P a then (1 : ℝ) else 0) ∂μ = μ.real {a | P a} := by
  have h : (fun a => if P a then (1 : ℝ) else 0) = Set.indicator {a | P a} 1 := by
    funext a; simp [Set.indicator_apply]
  rw [h]
  exact ⟨(integrable_const (1 : ℝ)).indicator hP, integral_indicator_one hP⟩

lemma setOf_not_blockRetained (B : ℝ) (J r s k : ℕ) :
    {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} =
      F.skew^[s] ⁻¹' {p | F.BlockLoss B J r k p} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, blockRetained_iff, not_not, Prod.mk.eta]

lemma measurableSet_not_blockRetained (B : ℝ) (J r s k : ℕ) :
    MeasurableSet {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} := by
  rw [setOf_not_blockRetained]
  exact (F.measurable_skew.iterate s) (F.measurableSet_blockLoss B J r k)

lemma measurableSet_hit (B : ℝ) (J r s k i : ℕ) (ρ : ℝ) :
    MeasurableSet {p : Torus × (ℕ → Bool) | F.BlockRetained B J r p.1 p.2 (s + k) k ∧
      dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ ρ} := by
  have h1 := (F.measurableSet_not_blockRetained B J r s k).compl
  have h2 : MeasurableSet {p : Torus × (ℕ → Bool) |
      dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ ρ} :=
    measurableSet_le ((F.measurable_fwdPos _).dist (F.measurable_fwdPos _)) measurable_const
  convert h1.inter h2 using 1
  ext p
  simp

lemma measure_not_blockRetained (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) (B : ℝ) (J r s k : ℕ) :
    (ν.prod bernoulli) {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} =
      (ν.prod bernoulli) {p | F.BlockLoss B J r k p} := by
  rw [setOf_not_blockRetained]
  exact ((F.measurePreserving_skew ν hν).iterate s).measure_preimage
    (F.measurableSet_blockLoss B J r k).nullMeasurableSet

open Classical in
/-- **Expected number of non-marks at a fixed scale.** -/
lemma integral_nonmarks_le (B : ℝ) (J r n k : ℕ) (τ : ℝ) (hτ : 0 < τ) (hk : 1 ≤ k)
    (hδ : 16 * τ ≤ treeDelta B J r k) (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    ∫ p, (((Finset.range n).filter fun t => ¬ F.IsMark B J r p.1 p.2 n k τ t).card : ℝ)
        ∂(ν.prod bernoulli) ≤
      2 * (k + (n + 1) * (ν.prod bernoulli).real {p | F.BlockLoss B J r k p} +
        (n + 1) ^ 2 * (1 / 2) ^ k) := by
  set μ := ν.prod bernoulli with hμ
  set L := μ.real {p | F.BlockLoss B J r k p}
  let f1 : ℕ → Torus × (ℕ → Bool) → ℝ := fun s p =>
    if ¬ F.BlockRetained B J r p.1 p.2 (s + k) k then 1 else 0
  let f2 : ℕ → ℕ → Torus × (ℕ → Bool) → ℝ := fun s i p =>
    if F.BlockRetained B J r p.1 p.2 (s + k) k ∧
      dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ 4 * τ then 1 else 0
  have hf1 : ∀ s, Integrable (f1 s) μ ∧ ∫ p, f1 s p ∂μ =
      μ.real {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} :=
    fun s => integrable_ite_one μ _ (F.measurableSet_not_blockRetained B J r s k)
  have hf2 : ∀ s i, Integrable (f2 s i) μ ∧ ∫ p, f2 s i p ∂μ =
      μ.real {p : Torus × (ℕ → Bool) | F.BlockRetained B J r p.1 p.2 (s + k) k ∧
        dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ 4 * τ} :=
    fun s i => integrable_ite_one μ _ (F.measurableSet_hit B J r s k i (4 * τ))
  let G : Torus × (ℕ → Bool) → ℝ := fun p =>
    2 * (k + ∑ s ∈ Finset.range (n + 1), (f1 s p + ∑ i ∈ Finset.range (s + 1), f2 s i p))
  have hint_s : ∀ s, Integrable
      (fun p => f1 s p + ∑ i ∈ Finset.range (s + 1), f2 s i p) μ := fun s =>
    (hf1 s).1.add (integrable_finsetSum _ fun i _ => (hf2 s i).1)
  have hint_all : Integrable (fun p => ∑ s ∈ Finset.range (n + 1),
      (f1 s p + ∑ i ∈ Finset.range (s + 1), f2 s i p)) μ :=
    integrable_finsetSum _ fun s _ => hint_s s
  have hGint : Integrable G μ := ((integrable_const (k : ℝ)).add hint_all).const_mul 2
  have hle : ∀ p : Torus × (ℕ → Bool),
      (((Finset.range n).filter fun t => ¬ F.IsMark B J r p.1 p.2 n k τ t).card : ℝ) ≤ G p := by
    intro p
    have h1 := F.card_nonmarks_le_two_mul B J r p.1 p.2 n k τ hτ
    have h2 := F.card_notGood_le B J r p.1 p.2 n k τ hk (by linarith)
    have h3 := h1.trans (Nat.mul_le_mul_left 2 h2)
    simp only [G, f1, f2]
    exact_mod_cast h3
  have hint : ∫ p, G p ∂μ = 2 * (k + ∑ s ∈ Finset.range (n + 1),
      (μ.real {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} +
        ∑ i ∈ Finset.range (s + 1), μ.real {p : Torus × (ℕ → Bool) |
          F.BlockRetained B J r p.1 p.2 (s + k) k ∧
            dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ 4 * τ})) := by
    have e_inner : ∀ s, ∫ p, (f1 s p + ∑ i ∈ Finset.range (s + 1), f2 s i p) ∂μ =
        μ.real {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k} +
        ∑ i ∈ Finset.range (s + 1), μ.real {p : Torus × (ℕ → Bool) |
          F.BlockRetained B J r p.1 p.2 (s + k) k ∧
            dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ 4 * τ} := by
      intro s
      have hsum : Integrable (fun p => ∑ i ∈ Finset.range (s + 1), f2 s i p) μ :=
        integrable_finsetSum _ fun i _ => (hf2 s i).1
      rw [integral_add (hf1 s).1 hsum, integral_finsetSum _ fun i _ => (hf2 s i).1, (hf1 s).2]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => (hf2 s i).2)
    simp only [G]
    rw [integral_const_mul, integral_add (integrable_const (k : ℝ)) hint_all,
      integral_finsetSum _ fun s _ => hint_s s]
    simp only [e_inner, integral_const, probReal_univ, one_smul]
  have hL : ∀ s, μ.real {p : Torus × (ℕ → Bool) | ¬ F.BlockRetained B J r p.1 p.2 (s + k) k}
      = L := fun s => by
    simp only [L, measureReal_def, hμ, F.measure_not_blockRetained ν hν]
  have hH : ∀ s i, i ≤ s → μ.real {p : Torus × (ℕ → Bool) |
      F.BlockRetained B J r p.1 p.2 (s + k) k ∧
        dist (F.fwdPos p.1 p.2 (s + k)) (F.fwdPos p.1 p.2 i) ≤ 4 * τ} ≤ (1 / 2) ^ k := by
    intro s i hi
    have := F.measure_hit_le B J r s k i hk hi (4 * τ) (by linarith) ν
      (F.measurableSet_hit B J r s k i (4 * τ))
    rw [measureReal_def]
    have h' := ENNReal.toReal_mono (by simp) this
    simpa using h'
  calc _ ≤ ∫ p, G p ∂μ := integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) hGint
        (ae_of_all _ hle)
    _ ≤ _ := by
      rw [hint, add_assoc (k : ℝ)]
      gcongr 2 * (_ + ?_)
      calc _ ≤ ∑ s ∈ Finset.range (n + 1), (L + (n + 1) * (1 / 2 : ℝ) ^ k) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [hL s]
            gcongr
            calc _ ≤ ∑ i ∈ Finset.range (s + 1), (1 / 2 : ℝ) ^ k :=
                  Finset.sum_le_sum fun i hi => hH s i (by simpa [Nat.lt_succ_iff] using hi)
              _ = (s + 1) * (1 / 2 : ℝ) ^ k := by simp
              _ ≤ _ := by
                  gcongr
                  have := Finset.mem_range.mp hs
                  exact_mod_cast (by omega : s ≤ n)
        _ = _ := by simp; ring

open Classical in
/-- **`lem:marks`** (forward law at `p = 1/2`): the expected number of non-marks among
`0 ≤ t < n = 3^r` is `o(n)`, with `k = K r` and `τ = δ_k/16`. -/
theorem tendsto_nonmarks (B : ℝ) (hB : 1 < B) (J K : ℕ) (_hJ : 1 ≤ J) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J) (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : IsStationary F.1.torusMap F.2.torusMap ν)
    (hfree : ∀ᵐ x ∂ν, F.IsFree x) :
    Filter.Tendsto (fun r : ℕ => (1 / (3 ^ r : ℝ)) * ∫ p, (((Finset.range (3 ^ r)).filter fun t =>
        ¬ F.IsMark B J r p.1 p.2 (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ)
        ∂(ν.prod bernoulli)) Filter.atTop (nhds 0) := by
  set μ := ν.prod bernoulli with hμ
  set Lr : ℕ → ℝ := fun r => μ.real {p | F.BlockLoss B J r (K * r) p} with hLr
  have hLlim : Tendsto Lr atTop (nhds 0) := by
    have h1 := F.tendsto_blockLoss B hB J K htree ν hfree
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Lr, measureReal_def, Function.comp_def] using h2
  set bnd : ℕ → ℝ := fun r =>
    2 * K * ((r : ℝ) ^ 1 / 3 ^ r) + 4 * Lr r + 8 * (3 / 16 : ℝ) ^ r with hbnd_def
  have hbnd : Tendsto bnd atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16)
      (by norm_num : (3 / 16 : ℝ) < 1)
    have := ((h1.const_mul (2 * (K : ℝ))).add (hLlim.const_mul 4)).add (h3.const_mul 8)
    rw [hbnd_def]
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ hbnd
  · exact mul_nonneg (by positivity) (integral_nonneg fun p => Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hk : 1 ≤ K * r := by nlinarith
    have hτ : 0 < treeDelta B J r (K * r) / 16 := by unfold treeDelta; positivity
    have hI := F.integral_nonmarks_le B J r (3 ^ r) (K * r) _ hτ hk (by linarith) ν hν
    have hL0 : 0 ≤ Lr r := measureReal_nonneg
    set n : ℝ := (3 : ℝ) ^ r with hn
    set u : ℝ := 1 / n with hu_def
    set h : ℝ := (1 / 2 : ℝ) ^ (K * r) with hh_def
    have hn1 : 1 ≤ n := one_le_pow₀ (by norm_num)
    have hu : n * u = 1 := by rw [hu_def]; field_simp
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := by rw [hu_def, div_le_one (by positivity)]; exact hn1
    have hh0 : 0 ≤ h := by positivity
    have hnh : n * h ≤ (3 / 16 : ℝ) ^ r := by
      have : h ≤ (1 / 16 : ℝ) ^ r := by
        calc h ≤ (1 / 2 : ℝ) ^ (4 * r) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
          _ = (1 / 16 : ℝ) ^ r := by rw [pow_mul]; norm_num
      calc n * h ≤ (3 : ℝ) ^ r * (1 / 16 : ℝ) ^ r := by rw [hn]; gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    have hI' : ∫ p, (((Finset.range (3 ^ r)).filter fun t =>
        ¬ F.IsMark B J r p.1 p.2 (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ) ∂μ ≤
        2 * ((K * r : ℝ) + (n + 1) * Lr r + (n + 1) ^ 2 * h) := by
      convert hI using 3 <;> push_cast <;> rfl
    have he : u * (2 * ((K * r : ℝ) + (n + 1) * Lr r + (n + 1) ^ 2 * h)) =
        2 * (K * r) * u + 2 * (1 + u) * Lr r + 2 * (n + 2 + u) * h := by
      linear_combination (2 * Lr r + 2 * h * (n + 2)) * hu
    calc 1 / (3 ^ r : ℝ) * _ = u * _ := rfl
      _ ≤ u * (2 * ((K * r : ℝ) + (n + 1) * Lr r + (n + 1) ^ 2 * h)) :=
          mul_le_mul_of_nonneg_left hI' hu0.le
      _ = _ := he
      _ ≤ 2 * (K * r) * u + 4 * Lr r + 8 * (n * h) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hu1) hL0,
            mul_nonneg (show (0 : ℝ) ≤ 6 * n - 4 - 2 * u by linarith) hh0]
      _ ≤ bnd r := by
          simp only [bnd, pow_one]
          rw [show (r : ℝ) / 3 ^ r = r * u by rw [hu_def, hn]; ring]
          nlinarith

end ConservativePair

end TorusEoA

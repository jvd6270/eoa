import TorusEoA.Marks
import TorusEoA.SlowWords
import TorusEoA.Disintegration

/-!
# Marks for the signed word law (`lem:marks`, L740–783)

The signed law `𝐏_n` is uniform on `reducedWords n` (head = last applied letter), and the root
has a law `ν` invariant under both generators. For a word `w` of length `n`, the position at time
`t ≤ n` is `X_t = wordLoc (w.drop (n - t)) x`, and the incoming `k`-block at time `t` is
`(w.drop (n - t)).take k`, rooted at `X_{t-k}`.

The proof is the one of `Marks.lean`:
* counting (L764–770): `card_nonmarksT_le_two_mul`, `card_notGoodT_le` (stated for an arbitrary
  sequence of positions and an arbitrary retention predicate);
* reduced-word counting: `card_filter_drop_reducedWords` (each reduced prefix of length `t ≥ 1`
  has exactly `3^{n-t}` reduced extensions to length `n`);
* invariance: `map_wordLoc` (`ν` is invariant under every signed word);
* block loss (L748–755) and hits of earlier visits (L756–762), then **`tendsto_nonmarks_signed`**.
-/

open MeasureTheory Filter

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-! ### Words and positions -/

/-- The position `X_t = wordLoc (w.drop (n - t)) x` of a word of length `n`. -/
noncomputable def wpos (x : Torus) (w : List (Bool × Bool)) (n t : ℕ) : Torus :=
  F.wordLoc (w.drop (n - t)) x

/-- The incoming `k`-block at time `t` (head = last letter). -/
def blockW (w : List (Bool × Bool)) (n t k : ℕ) : List (Bool × Bool) := (w.drop (n - t)).take k

/-- The block is retained: every partial block survives the tree rule rooted at `X_{t−k}`. -/
def BlockRetainedW (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n t k : ℕ) : Prop :=
  ∀ m ≤ k, (blockW w n t k).drop (k - m) ∈ F.retained B J r (F.wpos x w n (t - k)) m

/-- `t` is a mark of the word `w` (L740): a retained incoming block and isolation at radius `τ`
from all other visits `0 ≤ i ≤ n`. -/
def IsMarkW (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n k : ℕ) (τ : ℝ) (t : ℕ) :
    Prop :=
  k ≤ t ∧ F.BlockRetainedW B J r x w n t k ∧
    ∀ i ≤ n, i ≠ t → τ < dist (F.wpos x w n t) (F.wpos x w n i)

lemma wordLoc_append (u v : List (Bool × Bool)) (x : Torus) :
    F.wordLoc (u ++ v) x = F.wordLoc u (F.wordLoc v x) := by
  simp only [wordLoc, List.reverse_append, signedCM_append_torusMap]

/-- Block retention of a word `c` of length `k` from a root `z`. -/
def RetL (B : ℝ) (J r k : ℕ) (z : Torus) (c : List (Bool × Bool)) : Prop :=
  ∀ m ≤ k, c.drop (k - m) ∈ F.retained B J r z m

lemma blockRetainedW_iff (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n s k : ℕ) :
    F.BlockRetainedW B J r x w n (s + k) k ↔
      F.RetL B J r k (F.wpos x w n s) (blockW w n (s + k) k) := by
  simp only [BlockRetainedW, RetL, Nat.add_sub_cancel]

lemma drop_eq_take_append (w : List (Bool × Bool)) (n s k : ℕ) (h : s + k ≤ n) :
    w.drop (n - (s + k)) = blockW w n (s + k) k ++ w.drop (n - s) := by
  conv_lhs => rw [← List.take_append_drop k (w.drop (n - (s + k)))]
  rw [blockW, List.drop_drop]
  congr 2
  omega

lemma wpos_add (x : Torus) (w : List (Bool × Bool)) (n s k : ℕ) (h : s + k ≤ n) :
    F.wpos x w n (s + k) = F.wordLoc (blockW w n (s + k) k) (F.wpos x w n s) := by
  rw [wpos, drop_eq_take_append w n s k h, wordLoc_append, wpos]

/-! ### Counting (L764–770), for an arbitrary path -/

open Classical in
/-- Each good non-mark is spoiled by a distinct bad visit (L766–770). -/
lemma card_nonmarksT_le_two_mul (X : ℕ → Torus) (Ret : ℕ → Prop) (n k : ℕ) (τ : ℝ)
    (hτ : 0 < τ) :
    ((Finset.range n).filter fun t =>
        ¬ (k ≤ t ∧ Ret t ∧ ∀ i ≤ n, i ≠ t → τ < dist (X t) (X i))).card ≤
      2 * ((Finset.range (n + 1)).filter fun t =>
        ¬ (k ≤ t ∧ Ret t ∧ ∀ i < t, 4 * τ < dist (X t) (X i))).card := by
  set G : ℕ → Prop := fun t => k ≤ t ∧ Ret t ∧ ∀ i < t, 4 * τ < dist (X t) (X i) with hG
  set NM := (Finset.range n).filter fun t =>
    ¬ (k ≤ t ∧ Ret t ∧ ∀ i ≤ n, i ≠ t → τ < dist (X t) (X i))
  set Bad := (Finset.range (n + 1)).filter fun t => ¬ G t
  have h1 : (NM.filter fun t => ¬ G t).card ≤ Bad.card := by
    refine Finset.card_le_card fun t ht => ?_
    simp only [NM, Bad, Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨by omega, ht.2⟩
  have h2 : (NM.filter fun t => G t).card ≤ Bad.card := by
    let φ : ℕ → ℕ := fun t =>
      if h : ∃ i, i ≤ n ∧ i ≠ t ∧ dist (X t) (X i) ≤ τ then Classical.choose h else 0
    have hφ : ∀ t ∈ NM.filter fun t => G t,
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
  have := Finset.card_filter_add_card_filter_not (s := NM) (fun t => G t)
  omega

open Classical in
/-- Bad times: the first `k`, lost blocks, and hits of earlier visits (L756–764). -/
lemma card_notGoodT_le (X : ℕ → Torus) (Ret : ℕ → Prop) (n k : ℕ) (τ : ℝ)
    (hblock : ∀ s, s + k ≤ n → Ret (s + k) → ∀ i, s ≤ i → i < s + k →
      4 * τ < dist (X (s + k)) (X i)) :
    ((Finset.range (n + 1)).filter fun t =>
        ¬ (k ≤ t ∧ Ret t ∧ ∀ i < t, 4 * τ < dist (X t) (X i))).card ≤
      k + ∑ s ∈ Finset.range (n + 1 - k),
        ((if ¬ Ret (s + k) then 1 else 0) +
          ∑ i ∈ Finset.range (s + 1),
            if Ret (s + k) ∧ dist (X (s + k)) (X i) ≤ 4 * τ then 1 else 0) := by
  set S1 := (Finset.range (n + 1 - k)).filter fun s => ¬ Ret (s + k)
  set S2 := (Finset.range (n + 1 - k)).filter fun s => ∃ i ∈ Finset.range (s + 1),
    Ret (s + k) ∧ dist (X (s + k)) (X i) ≤ 4 * τ
  have hsub : ((Finset.range (n + 1)).filter fun t =>
        ¬ (k ≤ t ∧ Ret t ∧ ∀ i < t, 4 * τ < dist (X t) (X i))) ⊆
      Finset.range k ∪ (S1.image fun s => s + k) ∪ (S2.image fun s => s + k) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    rcases Nat.lt_or_ge t k with htk | htk
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr htk))
    obtain ⟨s, rfl⟩ : ∃ s, t = s + k := ⟨t - k, by omega⟩
    by_cases hret : Ret (s + k)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩)
      simp only [S2, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have : ¬ ∀ i < s + k, 4 * τ < dist (X (s + k)) (X i) := fun h => ht.2 ⟨htk, hret, h⟩
      push Not at this
      obtain ⟨i, hi, hd⟩ := this
      refine ⟨i, ?_, hret, hd⟩
      by_contra hsi
      have := hblock s (by omega) hret i (by simp at hsi; omega) hi
      linarith
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩))
      simp only [S1, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hret⟩
  have hS2 : S2.card ≤ ∑ s ∈ Finset.range (n + 1 - k), ∑ i ∈ Finset.range (s + 1),
      if Ret (s + k) ∧ dist (X (s + k)) (X i) ≤ 4 * τ then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · obtain ⟨i, hi, hh⟩ := h
      exact Finset.single_le_sum (f := fun i => if Ret (s + k) ∧
        dist (X (s + k)) (X i) ≤ 4 * τ then 1 else 0) (fun _ _ => Nat.zero_le _) hi |>.trans'
        (by simp [hh])
    · exact Nat.zero_le _
  have hS1 : S1.card = ∑ s ∈ Finset.range (n + 1 - k),
      if ¬ Ret (s + k) then 1 else 0 := Finset.card_filter _ _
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

/-! ### Counting reduced words -/

lemma card_filter_ne_invLetter (b : Bool × Bool) :
    ((Finset.univ : Finset (Bool × Bool)).filter fun a => b ≠ invLetter a).card = 3 := by
  revert b; decide

open Classical in
/-- Each reduced prefix of length `t ≥ 1` has exactly `3^L` reduced extensions by `L` letters. -/
lemma card_filter_drop_reducedWords (Q : List (Bool × Bool) → Prop) (t : ℕ) (ht : 1 ≤ t) :
    ∀ L, ((reducedWords (t + L)).filter fun w => Q (w.drop L)).card =
      3 ^ L * ((reducedWords t).filter Q).card := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have key : (reducedWords (t + (L + 1))).filter (fun w => Q (w.drop (L + 1))) =
        ((reducedWords (t + L)).filter fun w => Q (w.drop L)).biUnion fun v =>
          ((Finset.univ : Finset (Bool × Bool)).filter
            fun a => StoppedWord.IsReduced (a :: v)).image fun a => a :: v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and, mem_reducedWords]
      constructor
      · rintro ⟨⟨hlen, hred⟩, hQ⟩
        obtain ⟨a, v, rfl⟩ : ∃ a v, w = a :: v := by
          cases w with
          | nil => simp at hlen
          | cons a v => exact ⟨a, v, rfl⟩
        refine ⟨v, ⟨⟨by simp at hlen; omega, hred.tail⟩, by simpa using hQ⟩, a, hred, rfl⟩
      · rintro ⟨v, ⟨⟨hlen, hred⟩, hQ⟩, a, ha, rfl⟩
        exact ⟨⟨by simp [hlen]; omega, ha⟩, by simpa using hQ⟩
    have h3 : ∀ v ∈ (reducedWords (t + L)).filter (fun w => Q (w.drop L)),
        (((Finset.univ : Finset (Bool × Bool)).filter
          fun a => StoppedWord.IsReduced (a :: v)).image fun a => a :: v).card = 3 := by
      intro v hv
      simp only [Finset.mem_filter, mem_reducedWords] at hv
      obtain ⟨b, l, rfl⟩ : ∃ b l, v = b :: l := by
        cases v with
        | nil => simp at hv; omega
        | cons b l => exact ⟨b, l, rfl⟩
      rw [Finset.card_image_of_injective _ (fun a a' h => by simpa using h)]
      have : ((Finset.univ : Finset (Bool × Bool)).filter
          fun a => StoppedWord.IsReduced (a :: b :: l)) =
          (Finset.univ.filter fun a => b ≠ invLetter a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact List.isChain_cons_cons.trans (and_iff_left hv.1.2)
      rw [this, card_filter_ne_invLetter]
    rw [key, Finset.card_biUnion, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, ih]
    · ring
    · intro v _ v' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image] at hc hc'
      obtain ⟨a, _, rfl⟩ := hc
      obtain ⟨a', _, h⟩ := hc'
      exact hne (List.cons.inj h).2.symm

lemma card_reducedWords_zero : (reducedWords 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨[], Finset.ext fun w => ?_⟩
  rw [mem_reducedWords, Finset.mem_singleton, List.length_eq_zero_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, List.IsChain.nil⟩

lemma card_reducedWords_one : (reducedWords 1).card = 4 := by
  have : reducedWords 1 = (Finset.univ : Finset (Bool × Bool)).image fun a => [a] := by
    ext w
    rw [mem_reducedWords, Finset.mem_image]
    constructor
    · rintro ⟨h, -⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      exact ⟨a, Finset.mem_univ _, rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨rfl, List.isChain_singleton a⟩
  rw [this, Finset.card_image_of_injective _ (fun a a' h => by simpa using h)]
  rfl

open Classical in
lemma card_filter_drop_reducedWords' (Q : List (Bool × Bool) → Prop) {t n : ℕ} (ht : 1 ≤ t)
    (h : t ≤ n) :
    ((reducedWords n).filter fun w => Q (w.drop (n - t))).card =
      3 ^ (n - t) * ((reducedWords t).filter Q).card := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact card_filter_drop_reducedWords Q t ht L

lemma pow_mul_card_reducedWords_le {t n : ℕ} (h : t ≤ n) :
    3 ^ (n - t) * (reducedWords t).card ≤ (reducedWords n).card := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [card_reducedWords_zero, mul_one, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [card_reducedWords_zero]; rfl
    · have := card_filter_drop_reducedWords' (fun _ => True) (le_refl 1) hn
      rw [Finset.filter_true, Finset.filter_true, card_reducedWords_one] at this
      rw [this]
      calc 3 ^ n = 3 ^ (n - 1) * 3 := by rw [← pow_succ]; congr 1; omega
        _ ≤ _ := by omega
  · have := card_filter_drop_reducedWords' (fun _ => True) ht h
    rw [Finset.filter_true, Finset.filter_true] at this
    rw [this]

open Classical in
/-- If a property of the prefix of length `s + k` determines its last `k` letters from the
first `s`, it has `𝐏_n`-probability at most `3^{-k}` (fact (ii) of the proof). -/
lemma pow_mul_card_le_of_inj (P : List (Bool × Bool) → Prop) {s k n : ℕ} (hk : 1 ≤ k)
    (h : s + k ≤ n)
    (hP : ∀ p ∈ reducedWords (s + k), ∀ p' ∈ reducedWords (s + k), P p → P p' →
      p.drop k = p'.drop k → p = p') :
    3 ^ k * ((reducedWords n).filter fun w => P (w.drop (n - (s + k)))).card ≤
      (reducedWords n).card := by
  rw [card_filter_drop_reducedWords' P (by omega) h]
  have hinj : ((reducedWords (s + k)).filter P).card ≤ (reducedWords s).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.drop k) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_reducedWords] at hp
      simp only [Finset.mem_coe, mem_reducedWords]
      exact ⟨by simp [hp.1.1], hp.1.2.drop k⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
      exact hP p hp.1 p' hp'.1 hp.2 hp'.2 e
  calc 3 ^ k * (3 ^ (n - (s + k)) * ((reducedWords (s + k)).filter P).card)
      ≤ 3 ^ k * (3 ^ (n - (s + k)) * (reducedWords s).card) := by gcongr
    _ = 3 ^ (n - s) * (reducedWords s).card := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ _ := pow_mul_card_reducedWords_le (by omega)

/-! ### The tree along a signed block -/

lemma mem_discarded_of_not_retained' (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) (a : Bool × Bool)
    {v : List (Bool × Bool)} (hv : v ∈ F.retained B J r x j)
    (hred : IsReducedWord (a :: v))
    (hnot : a :: v ∉ F.retained B J r x (j + 1)) :
    a :: v ∈ F.discarded B J r x (j + 1) := by
  classical
  have hcand : a :: v ∈ (((F.retained B J r x j).biUnion fun v =>
      (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
        fun c => IsReducedWord c) := by
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨⟨v, hv, a, rfl⟩, hred⟩
  rw [mem_retained_succ_iff] at hnot
  rw [mem_discarded_succ_iff]
  refine ⟨hcand, ?_⟩
  by_contra h
  exact hnot ⟨hcand, h⟩

/-- A lost reduced block passes through a discarded vertex at some depth `1 ≤ m ≤ k`. -/
lemma exists_discarded_of_not_retL (B : ℝ) (J r k : ℕ) (z : Torus) (c : List (Bool × Bool))
    (hc : IsReducedWord c) (hlen : c.length = k) (h : ¬ F.RetL B J r k z c) :
    ∃ m ∈ Finset.Icc 1 k, c.drop (k - m) ∈ F.discarded B J r z m := by
  classical
  simp only [RetL, not_forall] at h
  have hex : ∃ m, m ≤ k ∧ c.drop (k - m) ∉ F.retained B J r z m := by
    obtain ⟨m, hm, h⟩ := h; exact ⟨m, hm, h⟩
  let m := Nat.find hex
  have hm : m ≤ k ∧ c.drop (k - m) ∉ F.retained B J r z m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm.2
    rw [h0, Nat.sub_zero, List.drop_eq_nil_of_le (by omega), retained_zero]
    exact Finset.mem_singleton_self _
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hprev : c.drop (k - m') ∈ F.retained B J r z m' := by
    by_contra hc'
    have := Nat.find_min hex (show m' < m by omega)
    exact this ⟨by omega, hc'⟩
  refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm.1⟩, ?_⟩
  have h2 := hm.2
  have hlt : k - (m' + 1) < c.length := by omega
  have hcons : c.drop (k - (m' + 1)) = c[k - (m' + 1)] :: c.drop (k - m') := by
    rw [List.drop_eq_getElem_cons hlt]
    congr 2
    omega
  rw [hm'] at h2 ⊢
  rw [hcons] at h2 ⊢
  have hred : IsReducedWord (c[k - (m' + 1)] :: c.drop (k - m')) := by
    rw [← hcons]; exact List.IsChain.drop hc _
  exact F.mem_discarded_of_not_retained' B J r z m' _ hprev hred h2

/-! ### Invariance of `ν` under signed words -/

lemma map_wordLoc (ν : Measure Torus) (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (u : List (Bool × Bool)) : ν.map (F.wordLoc u) = ν := by
  have hsel : ∀ b, ν.map (F.sel b).torusMap = ν := by
    intro b; cases b
    · exact hν₂
    · exact hν₁
  have hletter : ∀ a, ν.map (F.letterCM a).torusMap = ν := by
    rintro ⟨b, e⟩
    cases e
    · show ν.map (F.sel b).inv.torusMap = ν
      conv_lhs => rw [← hsel b]
      rw [Measure.map_map (F.sel b).inv.continuous_torusMap.measurable
        (F.sel b).continuous_torusMap.measurable]
      have : (F.sel b).inv.torusMap ∘ (F.sel b).torusMap = id :=
        funext (F.sel b).inv_torusMap_torusMap
      rw [this, Measure.map_id]
    · exact hsel b
  induction u with
  | nil =>
    have : F.wordLoc [] = id := funext F.wordLoc_nil
    rw [this, Measure.map_id]
  | cons a u ih =>
    have : F.wordLoc (a :: u) = (F.letterCM a).torusMap ∘ F.wordLoc u :=
      funext fun x => F.wordLoc_cons a u x
    rw [this, ← Measure.map_map (F.letterCM a).continuous_torusMap.measurable
      (F.continuous_wordLoc u).measurable, ih, hletter]

lemma measure_wordLoc_preimage (ν : Measure Torus) (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (u : List (Bool × Bool)) {S : Set Torus}
    (hS : MeasurableSet S) : ν.real (F.wordLoc u ⁻¹' S) = ν.real S := by
  rw [measureReal_def, measureReal_def,
    ← Measure.map_apply (F.continuous_wordLoc u).measurable hS, F.map_wordLoc ν hν₁ hν₂]

lemma measurableSet_retL (B : ℝ) (J r k : ℕ) (c : List (Bool × Bool)) :
    MeasurableSet {z | F.RetL B J r k z c} :=
  measurableSet_setOfPred.mpr (Measurable.forall fun m => Measurable.imp measurable_const
    (F.measurable_mem_retained B J r m _))

open Classical in
lemma sum_measureReal_le {α : Type*} (ν : Measure Torus) [IsProbabilityMeasure ν]
    (R : Finset α) (S : α → Set Torus) (hS : ∀ a, MeasurableSet (S a)) (g : Torus → ℝ)
    (hg : Integrable g ν) (h : ∀ y, ((R.filter fun a => y ∈ S a).card : ℝ) ≤ g y) :
    ∑ a ∈ R, ν.real (S a) ≤ ∫ y, g y ∂ν := by
  have e : ∀ a, ν.real (S a) = ∫ y, (S a).indicator (fun _ => (1 : ℝ)) y ∂ν :=
    fun a => (integral_indicator_one (hS a)).symm
  rw [Finset.sum_congr rfl fun a _ => e a,
    ← integral_finsetSum _ fun a _ => (integrable_const (1 : ℝ)).indicator (hS a)]
  refine integral_mono ?_ hg fun y => ?_
  · exact integrable_finsetSum _ fun a _ => (integrable_const (1 : ℝ)).indicator (hS a)
  · simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
    exact h y

/-! ### Hits of earlier visits (L756–762) -/

/-- The hit event in terms of `y = X_i` and the prefix `p` of length `s + k`. -/
def HitP (B : ℝ) (J r k s i : ℕ) (ρ : ℝ) (y : Torus) (p : List (Bool × Bool)) : Prop :=
  F.RetL B J r k (F.wordLoc ((p.drop k).take (s - i)) y) (p.take k) ∧
    dist (F.wordLoc (p.take k) (F.wordLoc ((p.drop k).take (s - i)) y)) y ≤ ρ

lemma hitW_iff (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n s k i : ℕ) (ρ : ℝ)
    (hi : i ≤ s) (h : s + k ≤ n) :
    (F.BlockRetainedW B J r x w n (s + k) k ∧
      dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ ρ) ↔
      F.HitP B J r k s i ρ (F.wpos x w n i) (w.drop (n - (s + k))) := by
  have e1 : (w.drop (n - (s + k))).drop k = w.drop (n - s) := by
    rw [List.drop_drop]; congr 1; omega
  have e2 : F.wpos x w n s = F.wordLoc ((w.drop (n - s)).take (s - i)) (F.wpos x w n i) := by
    rw [wpos, wpos, ← wordLoc_append]
    conv_lhs => rw [← List.take_append_drop (s - i) (w.drop (n - s))]
    rw [List.drop_drop]
    congr 3
    omega
  rw [blockRetainedW_iff, wpos_add F x w n s k h, HitP, e1, ← e2]
  rfl

lemma hitP_unique (B : ℝ) (J r k s i : ℕ) (hk : 1 ≤ k) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (y : Torus) {p p' : List (Bool × Bool)}
    (h : F.HitP B J r k s i ρ y p) (h' : F.HitP B J r k s i ρ y p') (e : p.drop k = p'.drop k) :
    p = p' := by
  have ht : p.take k = p'.take k := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc := h.1 (j + 1) le_rfl
    have hc' := h'.1 (j + 1) le_rfl
    rw [Nat.sub_self, List.drop_zero] at hc hc'
    rw [← e] at hc'
    have hsep := F.dist_retained_sibling B J r _ j hc hc' hne
    have h1 := h.2
    have h2 := h'.2
    rw [← e] at h2
    have := dist_triangle_right (F.wordLoc (p.take (j + 1))
      (F.wordLoc ((p.drop (j + 1)).take (s - i)) y))
      (F.wordLoc (p'.take (j + 1)) (F.wordLoc ((p.drop (j + 1)).take (s - i)) y)) y
    linarith
  rw [← List.take_append_drop k p, ← List.take_append_drop k p', ht, e]

open Classical in
lemma card_hit_le (B : ℝ) (J r k s i n : ℕ) (hk : 1 ≤ k) (h : s + k ≤ n) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (y : Torus) :
    3 ^ k * ((reducedWords n).filter fun w =>
      F.HitP B J r k s i ρ y (w.drop (n - (s + k)))).card ≤ (reducedWords n).card :=
  pow_mul_card_le_of_inj _ hk h fun _ _ _ _ hp hp' e =>
    F.hitP_unique B J r k s i hk ρ hρ y hp hp' e

/-! ### Loss of the incoming block (L748–755) -/

lemma blockW_drop (w : List (Bool × Bool)) (n s k m : ℕ) (hm : m ≤ k) (h : s + k ≤ n) :
    (blockW w n (s + k) k).drop (k - m) = (w.drop (n - (s + m))).take m := by
  rw [blockW, List.drop_take, List.drop_drop]
  congr 2
  · omega
  · omega

open Classical in
lemma card_lost_le (B : ℝ) (J r k s n : ℕ) (h : s + k ≤ n) (y : Torus) :
    (((reducedWords n).filter fun w =>
      ¬ F.RetL B J r k y (blockW w n (s + k) k)).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 k, ((F.discarded B J r y m).card : ℝ) *
        ((reducedWords n).card * (1 / 3 : ℝ) ^ m) := by
  set R := reducedWords n with hR
  have hsub : (R.filter fun w => ¬ F.RetL B J r k y (blockW w n (s + k) k)) ⊆
      (Finset.Icc 1 k).biUnion fun m => (F.discarded B J r y m).biUnion fun d =>
        R.filter fun w => (w.drop (n - (s + m))).take m = d := by
    intro w hw
    simp only [Finset.mem_filter, R, mem_reducedWords] at hw
    have hred : IsReducedWord (blockW w n (s + k) k) :=
      List.IsChain.take (List.IsChain.drop hw.1.2 _) _
    have hlen : (blockW w n (s + k) k).length = k := by
      simp [blockW, hw.1.1]; omega
    obtain ⟨m, hm, hd⟩ := F.exists_discarded_of_not_retL B J r k y _ hred hlen hw.2
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨m, hm, _, hd, mem_reducedWords.mpr hw.1, ?_⟩
    rw [blockW_drop w n s k m (Finset.mem_Icc.mp hm).2 h]
  calc _ ≤ (((Finset.Icc 1 k).biUnion fun m => (F.discarded B J r y m).biUnion fun d =>
        R.filter fun w => (w.drop (n - (s + m))).take m = d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 k, ∑ d ∈ F.discarded B J r y m,
        ((R.filter fun w => (w.drop (n - (s + m))).take m = d).card : ℝ) := by
        refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
        push_cast
        exact Finset.sum_le_sum fun m _ => by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun d _ => ?_
        have hm' := Finset.mem_Icc.mp hm
        have := pow_mul_card_le_of_inj (fun p => p.take m = d) (s := s) (k := m) (n := n)
          hm'.1 (by omega) fun p _ p' _ hp hp' e => by
            rw [← List.take_append_drop m p, ← List.take_append_drop m p', hp, hp', e]
        have h3 : (0 : ℝ) < 3 ^ m := by positivity
        rw [one_div_pow, mul_one_div, le_div_iff₀ h3, mul_comm, hR]
        norm_cast
        convert this

/-! ### Pointwise count for a fixed word -/

/-- Inside a retained block the endpoint is `δ_k`-far from the earlier block vertices. -/
lemma dist_blockW_lt (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n s k i : ℕ)
    (hk : 1 ≤ k) (h : s + k ≤ n) (hret : F.BlockRetainedW B J r x w n (s + k) k)
    (hi1 : s ≤ i) (hi2 : i < s + k) :
    treeDelta B J r k < dist (F.wpos x w n (s + k)) (F.wpos x w n i) := by
  rw [blockRetainedW_iff] at hret
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := hret (j + 1) le_rfl
  have h2 := hret (i - s) (by omega)
  rw [Nat.sub_self, List.drop_zero] at h1
  have := F.dist_retained_older B J r _ j (by omega : i - s ≤ j) h1 h2
  have e3 := (wpos_add F x w n s (i - s) (by omega)).symm
  rw [blockW_drop w n s (j + 1) (i - s) (by omega) h, ← wpos_add F x w n s (j + 1) h] at this
  simp only [blockW] at e3
  rw [e3, show s + (i - s) = i by omega] at this
  exact this

open Classical in
lemma card_nonmarksW_le (B : ℝ) (J r : ℕ) (x : Torus) (w : List (Bool × Bool)) (n k : ℕ)
    (τ : ℝ) (hτ : 0 < τ) (hk : 1 ≤ k) (hδ : 4 * τ ≤ treeDelta B J r k) :
    (((Finset.range n).filter fun t => ¬ F.IsMarkW B J r x w n k τ t).card : ℝ) ≤
      2 * (k + ∑ s ∈ Finset.range (n + 1 - k),
        ((if ¬ F.BlockRetainedW B J r x w n (s + k) k then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.range (s + 1),
            if F.BlockRetainedW B J r x w n (s + k) k ∧
              dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ then (1 : ℝ) else 0)) := by
  have h1 := card_nonmarksT_le_two_mul (F.wpos x w n) (fun t => F.BlockRetainedW B J r x w n t k)
    n k τ hτ
  have h2 := card_notGoodT_le (F.wpos x w n) (fun t => F.BlockRetainedW B J r x w n t k) n k τ
    fun s hs hret i hi1 hi2 => lt_of_le_of_lt hδ (F.dist_blockW_lt B J r x w n s k i hk hs hret hi1 hi2)
  have h3 := h1.trans (Nat.mul_le_mul_left 2 h2)
  have e : ((Finset.range n).filter fun t => ¬ F.IsMarkW B J r x w n k τ t) =
      (Finset.range n).filter fun t => ¬ (k ≤ t ∧ F.BlockRetainedW B J r x w n t k ∧
        ∀ i ≤ n, i ≠ t → τ < dist (F.wpos x w n t) (F.wpos x w n i)) :=
    Finset.filter_congr fun t _ => Iff.rfl
  rw [e]
  exact_mod_cast h3

/-! ### The events at a fixed word, transported to the root `y = X_s` or `y = X_i` -/

lemma measureReal_not_blockRetainedW (ν : Measure Torus) (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (B : ℝ) (J r : ℕ) (w : List (Bool × Bool)) (n s k : ℕ) :
    ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} =
      ν.real {y | ¬ F.RetL B J r k y (blockW w n (s + k) k)} := by
  have e : {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} =
      F.wordLoc (w.drop (n - s)) ⁻¹' {y | ¬ F.RetL B J r k y (blockW w n (s + k) k)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, blockRetainedW_iff]
    rfl
  rw [e]
  exact F.measure_wordLoc_preimage ν hν₁ hν₂ _ (F.measurableSet_retL B J r k _).compl

lemma measurableSet_hitP (B : ℝ) (J r k s i : ℕ) (ρ : ℝ) (p : List (Bool × Bool)) :
    MeasurableSet {y | F.HitP B J r k s i ρ y p} := by
  show MeasurableSet ({y | F.RetL B J r k (F.wordLoc ((p.drop k).take (s - i)) y) (p.take k)} ∩
    {y | dist (F.wordLoc (p.take k) (F.wordLoc ((p.drop k).take (s - i)) y)) y ≤ ρ})
  refine MeasurableSet.inter ?_ ?_
  · exact (F.measurableSet_retL B J r k _).preimage (F.continuous_wordLoc _).measurable
  · exact measurableSet_le (((F.continuous_wordLoc _).comp (F.continuous_wordLoc _)).dist
      continuous_id).measurable measurable_const

lemma measureReal_hitW (ν : Measure Torus) (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (B : ℝ) (J r : ℕ) (w : List (Bool × Bool)) (n s k i : ℕ)
    (ρ : ℝ) (hi : i ≤ s) (h : s + k ≤ n) :
    ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
      dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ ρ} =
      ν.real {y | F.HitP B J r k s i ρ y (w.drop (n - (s + k)))} := by
  have e : {x | F.BlockRetainedW B J r x w n (s + k) k ∧
      dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ ρ} =
      F.wordLoc (w.drop (n - i)) ⁻¹' {y | F.HitP B J r k s i ρ y (w.drop (n - (s + k)))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact F.hitW_iff B J r x w n s k i ρ hi h
  rw [e, F.measure_wordLoc_preimage ν hν₁ hν₂ _ (F.measurableSet_hitP B J r k s i ρ _)]

/-! ### The expectation at a fixed scale -/

lemma measurableSet_blockRetainedW (B : ℝ) (J r : ℕ) (w : List (Bool × Bool)) (n t k : ℕ) :
    MeasurableSet {x | F.BlockRetainedW B J r x w n t k} :=
  measurableSet_setOfPred.mpr (Measurable.forall fun m => Measurable.imp measurable_const
    ((F.measurable_mem_retained B J r m _).comp (F.continuous_wordLoc _).measurable))

lemma measurableSet_hitW (B : ℝ) (J r : ℕ) (w : List (Bool × Bool)) (n t i k : ℕ) (ρ : ℝ) :
    MeasurableSet {x | F.BlockRetainedW B J r x w n t k ∧
      dist (F.wpos x w n t) (F.wpos x w n i) ≤ ρ} :=
  measurableSet_setOfPred.mpr ((measurableSet_setOfPred.mp
    (F.measurableSet_blockRetainedW B J r w n t k)).and (measurableSet_setOfPred.mp
      (measurableSet_le ((F.continuous_wordLoc _).dist (F.continuous_wordLoc _)).measurable
        measurable_const)))

lemma card_reducedWords_pos (n : ℕ) : 0 < (reducedWords n).card := by
  have := pow_mul_card_reducedWords_le (Nat.zero_le n)
  rw [card_reducedWords_zero] at this
  have : 0 < 3 ^ (n - 0) * 1 := by positivity
  omega

open Classical in
/-- Hits: `∑_w ν{hit} ≤ |R_n| 3^{-k}` (L756–762). -/
lemma sum_hit_le (ν : Measure Torus) [IsProbabilityMeasure ν] (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (B : ℝ) (J r n s k i : ℕ) (hk : 1 ≤ k) (h : s + k ≤ n)
    (hi : i ≤ s) (ρ : ℝ) (hρ : 2 * ρ < treeDelta B J r k) :
    ∑ w ∈ reducedWords n, ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
      dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ ρ} ≤
      (reducedWords n).card * (1 / 3 : ℝ) ^ k := by
  rw [Finset.sum_congr rfl fun w _ => F.measureReal_hitW ν hν₁ hν₂ B J r w n s k i ρ hi h]
  have := sum_measureReal_le ν (reducedWords n)
    (fun w => {y | F.HitP B J r k s i ρ y (w.drop (n - (s + k)))})
    (fun w => F.measurableSet_hitP B J r k s i ρ _)
    (fun _ => (reducedWords n).card * (1 / 3 : ℝ) ^ k) (integrable_const _) (fun y => ?_)
  · simpa using this
  · have h3 := F.card_hit_le B J r k s i n hk h ρ hρ y
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    norm_cast

open Classical in
/-- **The expected number of non-marks at a fixed scale**, given bounds `Λ` on the averaged
block loss and `η` on the averaged hit probability. -/
lemma integral_nonmarksW_le (ν : Measure Torus) [IsProbabilityMeasure ν]
    (B : ℝ) (J r n k : ℕ) (τ : ℝ) (hτ : 0 < τ) (hk : 1 ≤ k) (hδ : 4 * τ ≤ treeDelta B J r k)
    (Λ η : ℝ) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η)
    (hloss : ∀ s, s + k ≤ n → ∑ w ∈ reducedWords n,
      ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} ≤ (reducedWords n).card * Λ)
    (hhit : ∀ s i, s + k ≤ n → i ≤ s → ∑ w ∈ reducedWords n,
      ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
        dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ} ≤ (reducedWords n).card * η) :
    ∫ x, (1 / ((reducedWords n).card : ℝ)) * ∑ w ∈ reducedWords n,
        (((Finset.range n).filter fun t => ¬ F.IsMarkW B J r x w n k τ t).card : ℝ) ∂ν ≤
      2 * (k + (n + 1) * Λ + (n + 1) ^ 2 * η) := by
  set R := reducedWords n with hR
  set N : ℝ := (R.card : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast card_reducedWords_pos n
  let f1 : List (Bool × Bool) → ℕ → Torus → ℝ := fun w s x =>
    if ¬ F.BlockRetainedW B J r x w n (s + k) k then 1 else 0
  let f2 : List (Bool × Bool) → ℕ → ℕ → Torus → ℝ := fun w s i x =>
    if F.BlockRetainedW B J r x w n (s + k) k ∧
      dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ then 1 else 0
  have hf1 : ∀ w s, Integrable (f1 w s) ν ∧ ∫ x, f1 w s x ∂ν =
      ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} :=
    fun w s => integrable_ite_one ν _ (F.measurableSet_blockRetainedW B J r w n (s + k) k).compl
  have hf2 : ∀ w s i, Integrable (f2 w s i) ν ∧ ∫ x, f2 w s i x ∂ν =
      ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
        dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ} :=
    fun w s i => integrable_ite_one ν _ (F.measurableSet_hitW B J r w n (s + k) i k (4 * τ))
  let G : List (Bool × Bool) → Torus → ℝ := fun w x =>
    2 * (k + ∑ s ∈ Finset.range (n + 1 - k), (f1 w s x + ∑ i ∈ Finset.range (s + 1), f2 w s i x))
  have hint_s : ∀ w s, Integrable (fun x => f1 w s x + ∑ i ∈ Finset.range (s + 1), f2 w s i x) ν :=
    fun w s => (hf1 w s).1.add (integrable_finsetSum _ fun i _ => (hf2 w s i).1)
  have hint_all : ∀ w, Integrable (fun x => ∑ s ∈ Finset.range (n + 1 - k),
      (f1 w s x + ∑ i ∈ Finset.range (s + 1), f2 w s i x)) ν :=
    fun w => integrable_finsetSum _ fun s _ => hint_s w s
  have hGint : ∀ w, Integrable (G w) ν :=
    fun w => ((integrable_const (k : ℝ)).add (hint_all w)).const_mul 2
  have hGeq : ∀ w, ∫ x, G w x ∂ν = 2 * (k + ∑ s ∈ Finset.range (n + 1 - k),
      (ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} +
        ∑ i ∈ Finset.range (s + 1), ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
          dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ})) := by
    intro w
    have e_inner : ∀ s, ∫ x, (f1 w s x + ∑ i ∈ Finset.range (s + 1), f2 w s i x) ∂ν =
        ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} +
        ∑ i ∈ Finset.range (s + 1), ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
          dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ} := by
      intro s
      rw [integral_add (hf1 w s).1 (integrable_finsetSum _ fun i _ => (hf2 w s i).1),
        integral_finsetSum _ fun i _ => (hf2 w s i).1, (hf1 w s).2]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => (hf2 w s i).2)
    simp only [G]
    rw [integral_const_mul, integral_add (integrable_const (k : ℝ)) (hint_all w),
      integral_finsetSum _ fun s _ => hint_s w s]
    simp only [e_inner, integral_const, probReal_univ, one_smul]
  have hle : ∀ x, (1 / N) * ∑ w ∈ R,
      (((Finset.range n).filter fun t => ¬ F.IsMarkW B J r x w n k τ t).card : ℝ) ≤
      (1 / N) * ∑ w ∈ R, G w x := by
    intro x
    gcongr with w hw
    exact F.card_nonmarksW_le B J r x w n k τ hτ hk hδ
  have hsumint : Integrable (fun x => (1 / N) * ∑ w ∈ R, G w x) ν :=
    (integrable_finsetSum _ fun w _ => hGint w).const_mul _
  calc _ ≤ ∫ x, (1 / N) * ∑ w ∈ R, G w x ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hsumint (ae_of_all _ hle)
        simp only [Pi.zero_apply]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Nat.cast_nonneg _)
    _ = (1 / N) * ∑ w ∈ R, ∫ x, G w x ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun w _ => hGint w]
    _ ≤ (1 / N) * (N * (2 * (k + (n + 1) * Λ + (n + 1) ^ 2 * η))) := by
        gcongr
        simp only [hGeq]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_comm]
        have hs : ∀ s ∈ Finset.range (n + 1 - k), ∑ w ∈ R,
            (ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} +
              ∑ i ∈ Finset.range (s + 1), ν.real {x | F.BlockRetainedW B J r x w n (s + k) k ∧
                dist (F.wpos x w n (s + k)) (F.wpos x w n i) ≤ 4 * τ}) ≤
            N * Λ + (n + 1) * (N * η) := by
          intro s hs
          have hsk : s + k ≤ n := by simp at hs; omega
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          refine add_le_add (hloss s hsk) ?_
          calc _ ≤ ∑ i ∈ Finset.range (s + 1), N * η :=
                Finset.sum_le_sum fun i hi => hhit s i hsk (by simp at hi; omega)
            _ = (s + 1) * (N * η) := by simp
            _ ≤ _ := by
                gcongr
                exact_mod_cast (by omega : s ≤ n)
        have hsum := Finset.sum_le_card_nsmul _ _ _ hs
        rw [Finset.card_range, nsmul_eq_mul] at hsum
        have hcard : ((n + 1 - k : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : n + 1 - k ≤ n + 1)
        have hpos : 0 ≤ N * Λ + (n + 1) * (N * η) := by positivity
        have := mul_le_mul_of_nonneg_right hcard hpos
        nlinarith
    _ = _ := by field_simp

/-! ### Block loss tends to zero (L748–755) -/

/-- Separation of the reduced words through depth `j₀` at scale `r` (the hypothesis of
`discarded_eq_empty`). -/
def SepAt (r j₀ : ℕ) (y : Torus) : Prop :=
  ∀ u v : List (Bool × Bool), IsReducedWord u → IsReducedWord v → u.length ≤ j₀ →
    v.length ≤ j₀ → u ≠ v → Real.exp (-(r : ℝ)) < dist (F.wordLoc u y) (F.wordLoc v y)

lemma measurableSet_sepAt (r j₀ : ℕ) : MeasurableSet {y | F.SepAt r j₀ y} :=
  measurableSet_setOfPred.mpr (Measurable.forall fun u => Measurable.forall fun v =>
    Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp
      measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const
        (measurableSet_setOfPred.mp (measurableSet_lt measurable_const
          ((F.continuous_wordLoc u).dist (F.continuous_wordLoc v)).measurable)))))))

lemma sum_Ico_half_pow_le (a k : ℕ) :
    ∑ m ∈ Finset.Ico a (a + k), (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2) ^ a := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  exact sum_geometric_two_le k

open Classical in
lemma card_lost_le_sep (B : ℝ) (J r k s n : ℕ) (h : s + k ≤ n) (y : Torus) (j₀ C : ℕ)
    (hdisc : ∀ m, m ≤ j₀ → F.discarded B J r y m = ∅)
    (hC : ∀ m ≥ 1, (F.discarded B J r y m).card ≤ C) :
    (((reducedWords n).filter fun w => ¬ F.RetL B J r k y (blockW w n (s + k) k)).card : ℝ) ≤
      (reducedWords n).card * (C * (1 / 2) ^ j₀) := by
  set N : ℝ := ((reducedWords n).card : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine (F.card_lost_le B J r k s n h y).trans ?_
  calc ∑ m ∈ Finset.Icc 1 k, ((F.discarded B J r y m).card : ℝ) * (N * (1 / 3 : ℝ) ^ m)
      ≤ ∑ m ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + k), N * C * (1 / 2 : ℝ) ^ m := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun m => j₀ < m)]
        have h1 : ∑ m ∈ (Finset.Icc 1 k).filter (fun m => ¬ j₀ < m),
            ((F.discarded B J r y m).card : ℝ) * (N * (1 / 3 : ℝ) ^ m) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          simp only [Finset.mem_filter, not_lt] at hm
          rw [hdisc m hm.2]
          simp
        rw [h1, add_zero]
        calc _ ≤ ∑ m ∈ (Finset.Icc 1 k).filter (fun m => j₀ < m), N * C * (1 / 2 : ℝ) ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm
              have hc : ((F.discarded B J r y m).card : ℝ) ≤ C := by exact_mod_cast hC m hm.1.1
              have h32 : (1 / 3 : ℝ) ^ m ≤ (1 / 2) ^ m := by gcongr; norm_num
              calc ((F.discarded B J r y m).card : ℝ) * (N * (1 / 3 : ℝ) ^ m)
                  ≤ C * (N * (1 / 2 : ℝ) ^ m) := by gcongr
                _ = _ := by ring
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
                (fun _ _ _ => by positivity)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm
              simp only [Finset.mem_Ico]
              omega
    _ = N * C * ∑ m ∈ Finset.Ico (j₀ + 1) (j₀ + 1 + k), (1 / 2 : ℝ) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ N * C * (2 * (1 / 2) ^ (j₀ + 1)) := by gcongr; exact sum_Ico_half_pow_le _ _
    _ = _ := by ring

open Classical in
/-- Block loss: `∑_w ν{loss at s} ≤ |R_n| (ν{not separated} + C 2^{-j₀})`. -/
lemma sum_loss_le (ν : Measure Torus) [IsProbabilityMeasure ν] (hν₁ : ν.map F.1.torusMap = ν)
    (hν₂ : ν.map F.2.torusMap = ν) (B : ℝ) (hB : 1 ≤ B) (J r n s k : ℕ) (h : s + k ≤ n)
    (j₀ C : ℕ) (hC : ∀ y : Torus, ∀ m ≥ 1, (F.discarded B J r y m).card ≤ C) :
    ∑ w ∈ reducedWords n, ν.real {x | ¬ F.BlockRetainedW B J r x w n (s + k) k} ≤
      (reducedWords n).card * (ν.real {y | ¬ F.SepAt r j₀ y} + C * (1 / 2) ^ j₀) := by
  set N : ℝ := ((reducedWords n).card : ℝ) with hN
  rw [Finset.sum_congr rfl fun w _ => F.measureReal_not_blockRetainedW ν hν₁ hν₂ B J r w n s k]
  have hP := integrable_ite_one ν (fun y => ¬ F.SepAt r j₀ y) (F.measurableSet_sepAt r j₀).compl
  have := sum_measureReal_le ν (reducedWords n)
    (fun w => {y | ¬ F.RetL B J r k y (blockW w n (s + k) k)})
    (fun w => (F.measurableSet_retL B J r k _).compl)
    (fun y => N * ((if ¬ F.SepAt r j₀ y then (1 : ℝ) else 0) + C * (1 / 2) ^ j₀))
    ((hP.1.add (integrable_const _)).const_mul N) (fun y => ?_)
  · refine this.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add hP.1 (integrable_const _), hP.2]
    simp
  · by_cases hs : F.SepAt r j₀ y
    · have hd := F.discarded_eq_empty B hB J r y j₀ hs
      have := F.card_lost_le_sep B J r k s n h y j₀ C hd (hC y)
      simp only [hs, not_true_eq_false, ite_false, zero_add]
      convert this
    · simp only [hs, not_false_eq_true, ite_true]
      have : 0 ≤ N * (C * (1 / 2 : ℝ) ^ j₀) := by positivity
      refine le_trans ?_ (le_of_sub_nonneg (by nlinarith : 0 ≤ N * (1 + C * (1 / 2 : ℝ) ^ j₀) - N))
      rw [hN]
      exact Nat.cast_le.mpr (by
        convert Finset.card_filter_le (reducedWords n)
          (fun w => ¬ F.RetL B J r k y (blockW w n (s + k) k)))

lemma tendsto_not_sepAt (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hfree : ∀ᵐ x ∂ν, F.IsFree x) (j₀ : ℕ) :
    Tendsto (fun r : ℕ => ν.real {y | ¬ F.SepAt r j₀ y}) atTop (nhds 0) := by
  classical
  have hP := fun r : ℕ =>
    integrable_ite_one ν (fun y => ¬ F.SepAt r j₀ y) (F.measurableSet_sepAt r j₀).compl
  have heq : (fun r : ℕ => ν.real {y | ¬ F.SepAt r j₀ y}) =
      fun r => ∫ y, (if ¬ F.SepAt r j₀ y then (1 : ℝ) else 0) ∂ν :=
    funext fun r => (hP r).2.symm
  rw [heq]
  have key : Tendsto (fun r : ℕ => ∫ y, (if ¬ F.SepAt r j₀ y then (1 : ℝ) else 0) ∂ν) atTop
      (nhds (∫ _y : Torus, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => (hP r).1.aestronglyMeasurable) (integrable_const _)
      (fun r => ae_of_all _ fun y => ?_) ?_
    · split_ifs <;> simp
    · filter_upwards [hfree] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [F.eventually_sep y hy j₀] with r hr
      have : F.SepAt r j₀ y := hr
      simp [this]
  rwa [integral_zero] at key

/-! ### `lem:marks` for the signed law -/

open Classical in
/-- **`lem:marks`** (signed law `𝐏_n`, uniform on reduced words of length `n = 3^r`, root law `ν`
invariant under both generators): the expected number of non-marks among `0 ≤ t < n` is
`o(n)`, with `k = K r` and `τ = δ_k/16`. -/
theorem tendsto_nonmarks_signed (B : ℝ) (hB : 1 < B) (J K : ℕ) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J) (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν]
    (hν₁ : ν.map F.1.torusMap = ν) (hν₂ : ν.map F.2.torusMap = ν)
    (hfree : ∀ᵐ x ∂ν, F.IsFree x) :
    Filter.Tendsto (fun r : ℕ => (1 / (3 ^ r : ℝ)) * ∫ x, (1 / ((reducedWords (3 ^ r)).card : ℝ)) *
        ∑ w ∈ reducedWords (3 ^ r), (((Finset.range (3 ^ r)).filter fun t =>
          ¬ F.IsMarkW B J r x w (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ) ∂ν)
      Filter.atTop (nhds 0) := by
  obtain ⟨r₀, C, hC⟩ := htree
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun r => lt_of_lt_of_le ha ?_, fun a ha => ?_⟩
  · exact mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun w _ => Nat.cast_nonneg _))
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (show 0 < a / (16 * (C + 1)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hCj : (C : ℝ) * (1 / 2) ^ j₀ < a / 16 := by
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ j₀ := by positivity
    have e : (C + 1 : ℝ) * (a / (16 * (C + 1))) = a / 16 := by field_simp
    calc (C : ℝ) * (1 / 2) ^ j₀ ≤ (C + 1) * (1 / 2) ^ j₀ := by nlinarith
      _ < (C + 1) * (a / (16 * (C + 1))) := by gcongr
      _ = a / 16 := e
  have h1 : Tendsto (fun r : ℕ => 2 * K * ((r : ℝ) ^ 1 / 3 ^ r)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)).const_mul
      (2 * (K : ℝ))
  have h2 : Tendsto (fun r : ℕ => 8 * (1 / 27 : ℝ) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 27)
      (by norm_num : (1 / 27 : ℝ) < 1)).const_mul 8
  have h3 := F.tendsto_not_sepAt ν hfree j₀
  filter_upwards [eventually_ge_atTop (max r₀ 1),
    h1.eventually (gt_mem_nhds (show (0 : ℝ) < a / 4 by positivity)),
    h2.eventually (gt_mem_nhds (show (0 : ℝ) < a / 4 by positivity)),
    h3.eventually (gt_mem_nhds (show (0 : ℝ) < a / 16 by positivity))] with r hr hr1 hr2 hr3
  have hr0 : r₀ ≤ r := le_of_max_le_left hr
  have hr1' : 1 ≤ r := le_of_max_le_right hr
  have hk : 1 ≤ K * r := by nlinarith
  have hδ0 : 0 < treeDelta B J r (K * r) := by unfold treeDelta; positivity
  have hτ : 0 < treeDelta B J r (K * r) / 16 := by positivity
  set Λ : ℝ := ν.real {y | ¬ F.SepAt r j₀ y} + C * (1 / 2 : ℝ) ^ j₀ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hI := F.integral_nonmarksW_le ν B J r (3 ^ r) (K * r) _ hτ hk (by linarith) Λ
    ((1 / 3 : ℝ) ^ (K * r)) hΛ0 (by positivity)
    (fun s hs => F.sum_loss_le ν hν₁ hν₂ B hB.le J r (3 ^ r) s (K * r) hs j₀ C
      (fun y m hm => hC r hr0 y m hm))
    (fun s i hs hi => F.sum_hit_le ν hν₁ hν₂ B J r (3 ^ r) s (K * r) i hk hs hi _ (by linarith))
  have hcast : ((3 ^ r : ℕ) : ℝ) = (3 : ℝ) ^ r := by push_cast; ring
  have hkc : ((K * r : ℕ) : ℝ) = K * r := by push_cast; ring
  rw [hcast, hkc] at hI
  set N : ℝ := (3 : ℝ) ^ r with hN
  set u : ℝ := 1 / N with hu_def
  set η : ℝ := (1 / 3 : ℝ) ^ (K * r) with hη_def
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hu : N * u = 1 := by rw [hu_def]; field_simp
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu_def, div_le_one (by positivity)]; exact hN1
  have hη0 : 0 ≤ η := by positivity
  have hNη : N * η ≤ (1 / 27 : ℝ) ^ r := by
    have : η ≤ (1 / 81 : ℝ) ^ r := by
      calc η ≤ (1 / 3 : ℝ) ^ (4 * r) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
        _ = (1 / 81 : ℝ) ^ r := by rw [pow_mul]; norm_num
    calc N * η ≤ (3 : ℝ) ^ r * (1 / 81 : ℝ) ^ r := by rw [hN]; gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  have hΛa : Λ < a / 8 := by rw [hΛ]; linarith
  have he : u * (2 * ((K * r : ℝ) + (N + 1) * Λ + (N + 1) ^ 2 * η)) =
      2 * (K * r) * u + 2 * (1 + u) * Λ + 2 * (N + 2 + u) * η := by
    linear_combination (2 * Λ + 2 * η * (N + 2)) * hu
  have hr1'' : 2 * (K * r) * u < a / 4 := by
    have : 2 * (K * r) * u = 2 * K * ((r : ℝ) ^ 1 / 3 ^ r) := by
      rw [hu_def, hN]; ring
    rw [this]; exact hr1
  calc 1 / (3 ^ r : ℝ) * _ = u * _ := rfl
    _ ≤ u * (2 * ((K * r : ℝ) + (N + 1) * Λ + (N + 1) ^ 2 * η)) :=
        mul_le_mul_of_nonneg_left hI hu0.le
    _ = _ := he
    _ ≤ 2 * (K * r) * u + 4 * Λ + 8 * (N * η) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hu1) hΛ0,
          mul_nonneg (show (0 : ℝ) ≤ 6 * N - 4 - 2 * u by linarith) hη0]
    _ < a := by nlinarith

end ConservativePair

end TorusEoA

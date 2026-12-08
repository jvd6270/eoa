import TorusEoA.PackReturn
import TorusEoA.Freeness
import Mathlib.Combinatorics.Pigeonhole

/-!
# Selecting the first step after a separated level (`lem:select`, L640–700)

Deterministic part of `prop:tree`. At depth `j ≥ 1` put `a = J⌊(j−1)/J⌋` (`selA`),
`δ = δ_a`, `u = δ_j`.

* `SelectTest` / `SelectWitness`: the output, stated for four formal words `c₁, e₁, c₂, e₂`
  from the root (candidates and competitors), the letter `h` and the designated steps `a` of
  `c₁, c₂`, so that the probabilistic part can test it at net points with relaxed constants.
  Sites relative to `h` (`IsSiteRel`): a use of `h` at step `k` has site `X_k`, a use of `h⁻¹`
  has site `X_{k+1}` (L536–541, L802).
* `sel_exists_return`: cancellation with distances (eq:shortreturn).
* `sel_exists_no_arrow`: the arrow-graph pigeonhole `binom(m₀,2) > (2J+1) m₀`.
* `exists_selectWitness_of_nearReturnBound`, `exists_selectWitness`: **`lem:select`**.
* `treeLossBound_of_noSelect`: if no witness exists from some scale on, `TreeLossBound B J`.

The letters are assumed `L`-Lipschitz (`LetterLipschitz`), as in eq:shortreturn.
-/

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- Position after `s` steps on the path of the tree word `w` (head = last letter) from `x`. -/
noncomputable def pathPos (w : List (Bool × Bool)) (x : Torus) (s : ℕ) : Torus :=
  F.wordLoc (w.drop (w.length - s)) x

/-- `z` is the site relative to `h` of step `k` (`0 ≤ k < |w|`, chronological) on the path of
`w` from `x`: the input `X_k` if the letter is `h`, the output `X_{k+1}` if it is `h⁻¹`. -/
def IsSiteRel (h : Bool × Bool) (w : List (Bool × Bool)) (x : Torus) (k : ℕ) (z : Torus) :
    Prop :=
  (w.reverse[k]? = some h ∧ z = F.pathPos w x k) ∨
    (w.reverse[k]? = some (letterInv h) ∧ z = F.pathPos w x (k + 1))

lemma sel_isReduced_iff (w : List (Bool × Bool)) : IsReducedWord w ↔ StoppedWord.IsReduced w :=
  Iff.rfl

lemma sel_retained_succ (B : ℝ) (J r : ℕ) (x : Torus) (n : ℕ) {v : List (Bool × Bool)}
    (hv : v ∈ F.retained B J r x (n + 1)) : v.tail ∈ F.retained B J r x n := by
  classical
  rw [mem_retained_succ_iff] at hv
  obtain ⟨hc, -⟩ := hv
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and] at hc
  obtain ⟨⟨u, hu, a, rfl⟩, -⟩ := hc
  exact hu

lemma sel_retained_drop (B : ℝ) (J r : ℕ) (x : Torus) :
    ∀ k m (v : List (Bool × Bool)), v ∈ F.retained B J r x (m + k) →
      v.drop k ∈ F.retained B J r x m := by
  intro k
  induction k with
  | zero => intro m v hv; simpa using hv
  | succ k ih =>
    intro m v hv
    have := ih (m + 1) v (by rwa [show m + 1 + k = m + (k + 1) by omega])
    have h2 := F.sel_retained_succ B J r x m this
    rwa [List.tail_drop] at h2

lemma sel_older (B : ℝ) (J r : ℕ) (x : Torus) :
    ∀ n (v : List (Bool × Bool)), v ∈ (F.treeData B J r x n).1 →
      ∃ m < n, v ∈ F.retained B J r x m := by
  intro n
  induction n with
  | zero => intro v hv; simp [treeData] at hv
  | succ n ih =>
    intro v hv
    rw [treeData_succ, Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨m, hm, h⟩ := ih v hv
      exact ⟨m, by omega, h⟩
    · exact ⟨n, by omega, hv⟩

lemma sel_cand (B : ℝ) (J r : ℕ) (x : Torus) (n : ℕ) {u : List (Bool × Bool)}
    (hu : u ∈ F.retained B J r x n) (a : Bool × Bool) (_hred : IsReducedWord (a :: u)) :
    (a :: u).length = n + 1 ∧
      ∀ s ≤ n, (a :: u).drop ((a :: u).length - s) ∈ F.retained B J r x s := by
  have hl : u.length = n := ((F.treeData_words B J r x n).2 u hu).2
  refine ⟨by simp [hl], fun s hs => ?_⟩
  have h1 : (a :: u).length - s = (n - s) + 1 := by simp [hl]; omega
  rw [h1, List.drop_succ_cons]
  exact F.sel_retained_drop B J r x (n - s) s u (by rwa [show s + (n - s) = n by omega])

/-- A discarded candidate at depth `n + 1`, its retained prefixes, and one competitor. -/
lemma sel_discarded (B : ℝ) (J r : ℕ) (x : Torus) (n : ℕ) {c : List (Bool × Bool)}
    (hc : c ∈ F.discarded B J r x (n + 1)) :
    IsReducedWord c ∧ c.length = n + 1 ∧
    (∀ s ≤ n, c.drop (c.length - s) ∈ F.retained B J r x s) ∧
    ∃ e : List (Bool × Bool), e ≠ c ∧ IsReducedWord e ∧ e.length ≤ n + 1 ∧
      dist (F.wordLoc c x) (F.wordLoc e x) ≤ treeDelta B J r (n + 1) ∧
      ∀ s ≤ e.length, s ≤ n → e.drop (e.length - s) ∈ F.retained B J r x s := by
  classical
  rw [mem_discarded_succ_iff] at hc
  obtain ⟨hcand, hclose⟩ := hc
  have hcand' : ∀ c ∈ (((F.retained B J r x n).biUnion fun v =>
      (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
        fun c => IsReducedWord c), IsReducedWord c ∧ c.length = n + 1 ∧
        ∀ s ≤ n, c.drop (c.length - s) ∈ F.retained B J r x s := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at hc
    obtain ⟨⟨u, hu, a, rfl⟩, hred⟩ := hc
    exact ⟨hred, F.sel_cand B J r x n hu a hred⟩
  obtain ⟨hcr, hcl, hcp⟩ := hcand' c hcand
  refine ⟨hcr, hcl, hcp, ?_⟩
  rcases hclose with ⟨u, hu, hd⟩ | ⟨c', hc', hne, hd⟩
  · have hm : ∃ m ≤ n, u ∈ F.retained B J r x m := by
      simp only [Finset.mem_union] at hu
      rcases hu with (hu | hu) | hu
      · obtain ⟨m, hm, h⟩ := F.sel_older B J r x n u hu
        exact ⟨m, hm.le, h⟩
      · exact ⟨n, le_rfl, hu⟩
      · exact ⟨n, le_rfl, hu⟩
    obtain ⟨m, hm, hu⟩ := hm
    obtain ⟨hur, hul⟩ := (F.treeData_words B J r x m).2 u hu
    refine ⟨u, fun h => by subst h; omega, hur, by omega, hd, fun s hs _ => ?_⟩
    exact F.sel_retained_drop B J r x (u.length - s) s u
      (by rwa [show s + (u.length - s) = m by omega])
  · obtain ⟨hr', hl', hp'⟩ := hcand' c' hc'
    exact ⟨c', hne, hr', hl'.le, hd, fun s _ hs => hp' s hs⟩

lemma treeDelta_antitone (B : ℝ) (hB : 1 ≤ B) (J r : ℕ) {m a : ℕ} (h : m ≤ a) :
    treeDelta B J r a ≤ treeDelta B J r m := by
  unfold treeDelta
  apply Real.exp_le_exp.mpr
  have h1 : B ^ ((m + J - 1) / J) ≤ B ^ ((a + J - 1) / J) :=
    pow_le_pow_right₀ hB (Nat.div_le_div_right (by omega))
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

lemma treeDelta_pos (B : ℝ) (J r j : ℕ) : 0 < treeDelta B J r j := Real.exp_pos _

/-- Retained vertices through depth `a` are `δ_a`-separated. -/
lemma sel_sep (B : ℝ) (hB : 1 ≤ B) (J r : ℕ) (x : Torus) {a m m' : ℕ} (hm : m ≤ a)
    (hm' : m' ≤ a) {v v' : List (Bool × Bool)} (hv : v ∈ F.retained B J r x m)
    (hv' : v' ∈ F.retained B J r x m') (hne : v ≠ v') :
    treeDelta B J r a < dist (F.wordLoc v x) (F.wordLoc v' x) := by
  rcases lt_trichotomy m m' with h | rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
    have := F.dist_retained_older B J r x n (by omega : m ≤ n) hv' hv
    rw [dist_comm] at this
    exact (treeDelta_antitone B hB J r hm').trans_lt this
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [retained_zero, Finset.mem_singleton] at hv hv'
      exact absurd (hv.trans hv'.symm) hne
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact (treeDelta_antitone B hB J r hm).trans_lt (F.dist_retained_sibling B J r x n hv hv' hne)
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have := F.dist_retained_older B J r x n (by omega : m' ≤ n) hv hv'
    exact (treeDelta_antitone B hB J r hm).trans_lt this

/-- The ancestor depth `a = J ⌊(j − 1)/J⌋` (eq:group). -/
def selA (J j : ℕ) : ℕ := J * ((j - 1) / J)

lemma selA_lt (J j : ℕ) (hJ : 1 ≤ J) (hj : 1 ≤ j) : selA J j < j ∧ j - selA J j ≤ J := by
  unfold selA
  have h1 := Nat.div_add_mod (j - 1) J
  have h2 := Nat.mod_lt (j - 1) (show 0 < J by omega)
  constructor <;> omega

/-- `δ_j = δ_a^B ≤ δ_a e^{-r(B-1)}`. -/
lemma treeDelta_selA (B : ℝ) (hB : 1 ≤ B) (J r j : ℕ) (hJ : 1 ≤ J) (hj : 1 ≤ j) :
    treeDelta B J r j ≤ treeDelta B J r (selA J j) * Real.exp (-(r : ℝ) * (B - 1)) := by
  unfold treeDelta selA
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set q := (j - 1) / J
  have hq1 : (J * q + J - 1) / J = q := by
    rcases J with _ | J
    · omega
    · rw [show (J + 1) * q + (J + 1) - 1 = J + (J + 1) * q by
        rw [Nat.add_sub_assoc (by omega)]; omega]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      simp
  have hq2 : (j + J - 1) / J = q + 1 := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [q, Nat.add_sub_cancel]
    rw [show j' + 1 + J - 1 = j' + J by omega, Nat.add_div_right _ (by omega)]
  rw [hq1, hq2, pow_succ]
  have hBq : 1 ≤ B ^ q := one_le_pow₀ hB
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have : (r : ℝ) * (B - 1) ≤ r * (B - 1) * B ^ q :=
    le_mul_of_one_le_right (mul_nonneg h0 (by linarith)) hBq
  nlinarith

/-! ### Short returns from close comparisons (eq:shortreturn) -/

/-- Each signed letter `f^{±1}, g^{±1}` is `L`-Lipschitz on the torus. -/
def LetterLipschitz (L : ℝ) : Prop :=
  ∀ (a : Bool × Bool) (y y' : Torus),
    dist ((F.letterCM a).torusMap y) ((F.letterCM a).torusMap y') ≤ L * dist y y'

lemma sel_wordLoc_lip {L : ℝ} (hL0 : 0 ≤ L) (hL : F.LetterLipschitz L) :
    ∀ (w : List (Bool × Bool)) (y y' : Torus),
      dist (F.wordLoc w y) (F.wordLoc w y') ≤ L ^ w.length * dist y y'
  | [], y, y' => by simp [wordLoc_nil]
  | a :: w, y, y' => by
    rw [wordLoc_cons, wordLoc_cons, List.length_cons, pow_succ']
    calc _ ≤ L * dist (F.wordLoc w y) (F.wordLoc w y') := hL a _ _
      _ ≤ L * (L ^ w.length * dist y y') :=
        mul_le_mul_of_nonneg_left (sel_wordLoc_lip hL0 hL w y y') hL0
      _ = _ := by ring

/-- **Cancellation with distances** (eq:shortreturn): two distinct reduced words `U`, `V` with
`|V| ≤ |U|` give a nonempty reduced `W` with `|W| ≤ |U| + |V|` and
`dist(W y, z) ≤ L^{|V|} dist(U y, V z)` (`W` is the reduction of `V⁻¹U`). -/
lemma sel_exists_return {L : ℝ} (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) :
    ∀ (U V : List (Bool × Bool)), IsReducedWord U → IsReducedWord V → V.length ≤ U.length →
      U ≠ V → ∀ y z : Torus, ∃ W, W ≠ [] ∧ IsReducedWord W ∧
        W.length ≤ U.length + V.length ∧
        dist (F.wordLoc W y) z ≤ L ^ V.length * dist (F.wordLoc U y) (F.wordLoc V z) := by
  have hL0 : 0 ≤ L := by linarith
  intro U
  induction U with
  | nil =>
    intro V _ _ hl hne
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hl
    exact absurd hl.symm hne
  | cons a U ih =>
    intro V hU hV hl hne y z
    cases V with
    | nil =>
      refine ⟨a :: U, List.cons_ne_nil _ _, hU, by simp, ?_⟩
      simp [wordLoc_nil]
    | cons b V =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨W, hW0, hWr, hWl, hWd⟩ := ih V hU.tail hV.tail
          (by simpa using hl) (fun h => hne (by rw [h])) y z
        refine ⟨W, hW0, hWr, by simp only [List.length_cons]; omega, ?_⟩
        have hinv : dist (F.wordLoc U y) (F.wordLoc V z) ≤
            L * dist (F.wordLoc (a :: U) y) (F.wordLoc (a :: V) z) := by
          rw [wordLoc_cons, wordLoc_cons]
          have := hL (letterInv a) ((F.letterCM a).torusMap (F.wordLoc U y))
            ((F.letterCM a).torusMap (F.wordLoc V z))
          rwa [F.letterCM_letterInv_torusMap, F.letterCM_letterInv_torusMap] at this
        calc _ ≤ _ := hWd
          _ ≤ L ^ V.length * (L * dist (F.wordLoc (a :: U) y) (F.wordLoc (a :: V) z)) :=
            mul_le_mul_of_nonneg_left hinv (pow_nonneg hL0 _)
          _ = _ := by rw [List.length_cons, pow_succ]; ring
      · refine ⟨wordInvF (b :: V) ++ a :: U, by simp, ?_, ?_, ?_⟩
        · refine List.IsChain.append (isReducedWord_wordInvF hV) hU ?_
          intro c hc d hd
          simp only [wordInvF, List.reverse_cons, List.map_append, List.map_singleton,
            List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
            Option.some.injEq] at hc
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          subst hc hd
          intro h'
          apply hab
          rw [h', letterInv_letterInv_F]
        · simp [wordInvF]; omega
        · rw [F.wordLoc_append]
          have hz := F.wordLoc_wordInvF (b :: V) z
          conv_lhs => rw [← hz]
          have := F.sel_wordLoc_lip hL0 hL (wordInvF (b :: V)) (F.wordLoc (a :: U) y)
            (F.wordLoc (b :: V) z)
          simpa [wordInvF] using this

/-! ### The output of `lem:select` -/

/-- All sites relative to `h` on the path of `w` from `x`, except the use at step `skip` (if
any), are at distance `≥ τ` from both `y₁` and `y₂`. -/
def SitesFar (h : Bool × Bool) (w : List (Bool × Bool)) (x : Torus) (skip : Option ℕ)
    (y₁ y₂ : Torus) (τ : ℝ) : Prop :=
  ∀ k z, F.IsSiteRel h w x k z → some k ≠ skip → τ ≤ dist z y₁ ∧ τ ≤ dist z y₂

/-- **The tests of `lem:select`** for the formal words `c₁, e₁, c₂, e₂` from the root `x`, the
ancestor depth `a` and the signed letter `h`. The ancestors are `y_b = X_a(c_b)`
(`pathPos c_b x a`); the designated use is step `a` of `c_b`.
* both continuations start with `h` (step `a` of `c_b` applies `h`);
* collision: `dist(c_b(x), e_b(x)) ≤ ρ`;
* the ancestors are `σ`-separated (strictly);
* every site relative to `h` on the four paths, except the two designated uses, is at distance
  `≥ τ` from both ancestors.
The exact output of `lem:select` is `ρ = δ_j`, `σ = δ_a`, `τ = δ_a/5`; the relaxed tests of the
proof of `prop:tree` (L708–711) are other values of `(ρ, σ, τ)` at a net point. -/
def SelectTest (x : Torus) (a : ℕ) (h : Bool × Bool) (c₁ e₁ c₂ e₂ : List (Bool × Bool))
    (ρ σ τ : ℝ) : Prop :=
  c₁.reverse[a]? = some h ∧ c₂.reverse[a]? = some h ∧
  dist (F.wordLoc c₁ x) (F.wordLoc e₁ x) ≤ ρ ∧ dist (F.wordLoc c₂ x) (F.wordLoc e₂ x) ≤ ρ ∧
  σ < dist (F.pathPos c₁ x a) (F.pathPos c₂ x a) ∧
  F.SitesFar h c₁ x (some a) (F.pathPos c₁ x a) (F.pathPos c₂ x a) τ ∧
  F.SitesFar h c₂ x (some a) (F.pathPos c₁ x a) (F.pathPos c₂ x a) τ ∧
  F.SitesFar h e₁ x none (F.pathPos c₁ x a) (F.pathPos c₂ x a) τ ∧
  F.SitesFar h e₂ x none (F.pathPos c₁ x a) (F.pathPos c₂ x a) τ

/-- Formal shape of the four words: reduced, candidates of length `j`, competitors of length
`≤ j` and distinct from their candidates. -/
def SelectShape (j : ℕ) (c₁ e₁ c₂ e₂ : List (Bool × Bool)) : Prop :=
  IsReducedWord c₁ ∧ IsReducedWord e₁ ∧ IsReducedWord c₂ ∧ IsReducedWord e₂ ∧
  c₁.length = j ∧ c₂.length = j ∧ e₁.length ≤ j ∧ e₂.length ≤ j ∧ e₁ ≠ c₁ ∧ e₂ ≠ c₂

/-- **The output of `lem:select`** at scale `r`, root `x` and depth `j`: a signed letter and
four formal words passing the exact tests with `a = J⌊(j−1)/J⌋`, `ρ = δ_j`, `σ = δ_a`,
`τ = δ_a/5`. It mentions only words and their locations under `F`, not the tree. -/
def SelectWitness (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) : Prop :=
  ∃ (h : Bool × Bool) (c₁ e₁ c₂ e₂ : List (Bool × Bool)), SelectShape j c₁ e₁ c₂ e₂ ∧
    F.SelectTest x (selA J j) h c₁ e₁ c₂ e₂ (treeDelta B J r j) (treeDelta B J r (selA J j))
      (treeDelta B J r (selA J j) / 5)

open Classical in
/-- The bound of `lem:packreturn` for length `D`, `c = 1` and constant `C`. -/
def NearReturnBound (D C : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ S : Finset Torus,
    (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') →
    (S.filter fun y => ∃ w : List (Bool × Bool), w ≠ [] ∧ IsReducedWord w ∧ w.length ≤ D ∧
      dist (F.wordLoc w y) y ≤ 1 * δ).card ≤ C

/-! ### The arrow-graph pigeonhole -/

/-- If every out-degree is `≤ d` and there are more than `2d + 1` vertices, two distinct
vertices have no arrow between them (`binom(m₀,2) > d m₀`). -/
lemma sel_exists_no_arrow {α : Type*} [DecidableEq α] (R : Finset α) (A : α → α → Prop)
    [DecidableRel A] (d : ℕ) (hout : ∀ t ∈ R, (R.filter (A t)).card ≤ d)
    (hR : 2 * d + 1 < R.card) : ∃ t ∈ R, ∃ t' ∈ R, t ≠ t' ∧ ¬ A t t' ∧ ¬ A t' t := by
  by_contra H
  push Not at H
  have hsub : ∀ t ∈ R, (R.erase t) ⊆ R.filter (A t) ∪ R.filter (fun t' => A t' t) := by
    intro t ht t' ht'
    rw [Finset.mem_erase] at ht'
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : A t t'
    · exact Or.inl ⟨ht'.2, h⟩
    · exact Or.inr ⟨ht'.2, H t ht t' ht'.2 (Ne.symm ht'.1) h⟩
  have hswap : ∑ t ∈ R, (R.filter (fun t' => A t' t)).card = ∑ t ∈ R, (R.filter (A t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : R.card * (R.card - 1) ≤ R.card * (2 * d) := by
    calc R.card * (R.card - 1) = ∑ t ∈ R, (R.erase t).card := by
          rw [Finset.sum_congr rfl fun t ht => Finset.card_erase_of_mem ht, Finset.sum_const,
            smul_eq_mul]
      _ ≤ ∑ t ∈ R, ((R.filter (A t)).card + (R.filter (fun t' => A t' t)).card) :=
          Finset.sum_le_sum fun t ht => (Finset.card_le_card (hsub t ht)).trans
            (Finset.card_union_le _ _)
      _ = 2 * ∑ t ∈ R, (R.filter (A t)).card := by rw [Finset.sum_add_distrib, hswap]; ring
      _ ≤ 2 * ∑ t ∈ R, d := Nat.mul_le_mul_left _ (Finset.sum_le_sum hout)
      _ = R.card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]; ring
  have := Nat.le_of_mul_le_mul_left hsum (by omega)
  omega

/-! ### Sites on a path -/

lemma sel_lt_of_getElem? {w : List (Bool × Bool)} {k : ℕ} {b : Bool × Bool}
    (h : w.reverse[k]? = some b) : k < w.length := by
  have := (List.getElem?_eq_some_iff.mp h).1
  simpa using this

/-- Sites on a competitor path: those of index `< a` are controlled by `hold`, the others lie
in the list `Lst`. -/
lemma sel_sitesFar_comp (h : Bool × Bool) (P : List (Bool × Bool)) (x : Torus) (a : ℕ)
    (y₁ y₂ : Torus) (τ : ℝ) (Lst : Finset Torus)
    (hLst : ∀ z ∈ Lst, τ ≤ dist z y₁ ∧ τ ≤ dist z y₂)
    (hold : ∀ s < a, s ≤ P.length → τ ≤ dist (F.pathPos P x s) y₁ ∧
      τ ≤ dist (F.pathPos P x s) y₂)
    (hnew : ∀ s, a ≤ s → s ≤ P.length → F.pathPos P x s ∈ Lst) :
    F.SitesFar h P x none y₁ y₂ τ := by
  intro k z hs _
  have key : ∀ s, s ≤ P.length → z = F.pathPos P x s → τ ≤ dist z y₁ ∧ τ ≤ dist z y₂ := by
    intro s hsl hz
    rw [hz]
    rcases lt_or_ge s a with h1 | h1
    · exact hold s h1 hsl
    · exact hLst _ (hnew s h1 hsl)
  rcases hs with ⟨hk, hz⟩ | ⟨hk, hz⟩
  · exact key k (sel_lt_of_getElem? hk).le hz
  · exact key (k + 1) (sel_lt_of_getElem? hk) hz

/-- Sites on a candidate path: the use at step `a` is designated; the output of a step `a − 1`
cannot be the ancestor since `h⁻¹ h` does not occur in a reduced word. -/
lemma sel_sitesFar_cand (h : Bool × Bool) (P : List (Bool × Bool)) (x : Torus) (a : ℕ)
    (y₁ y₂ : Torus) (τ : ℝ) (Lst : Finset Torus) (hred : IsReducedWord P)
    (hh : P.reverse[a]? = some h)
    (hLst : ∀ z ∈ Lst, τ ≤ dist z y₁ ∧ τ ≤ dist z y₂)
    (hold : ∀ s < a, τ ≤ dist (F.pathPos P x s) y₁ ∧ τ ≤ dist (F.pathPos P x s) y₂)
    (hnew : ∀ s, a < s → s ≤ P.length → F.pathPos P x s ∈ Lst) :
    F.SitesFar h P x (some a) y₁ y₂ τ := by
  intro k z hs hka
  have hka' : k ≠ a := fun h' => hka (by rw [h'])
  have ha := sel_lt_of_getElem? hh
  rcases hs with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · have hkl := sel_lt_of_getElem? hk
    rcases lt_or_gt_of_ne hka' with h1 | h1
    · exact hold k h1
    · exact hLst _ (hnew k h1 hkl.le)
  · have hkl := sel_lt_of_getElem? hk
    rcases lt_trichotomy (k + 1) a with h1 | h1 | h1
    · exact hold _ h1
    · exfalso
      rw [List.getElem?_reverse hkl] at hk
      rw [List.getElem?_reverse ha] at hh
      have hc := List.isChain_iff_getElem.mp hred (P.length - 1 - a) (by omega)
      have e1 : P[P.length - 1 - a]? = some h := hh
      have e2 : P[P.length - 1 - a + 1]? = some (letterInv h) := by
        rw [show P.length - 1 - a + 1 = P.length - 1 - k by omega]; exact hk
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at e1 e2
      exact hc (by rw [e1, e2])
    · exact hLst _ (hnew _ h1 hkl)

lemma sitesFar_swap {h : Bool × Bool} {w : List (Bool × Bool)} {x : Torus} {skip : Option ℕ}
    {y₁ y₂ : Torus} {τ : ℝ} (H : F.SitesFar h w x skip y₁ y₂ τ) :
    F.SitesFar h w x skip y₂ y₁ τ :=
  fun k z hs hk => (H k z hs hk).symm

/-! ### `lem:select` -/

open Classical in
/-- **`lem:select`** (L652–733), given the packing constant `C = C(F, 2J, 1)` of
`lem:packreturn` and a Lipschitz constant `L ≥ 1` of the four letters. -/
theorem exists_selectWitness_of_nearReturnBound (B : ℝ) (hB : 1 < B) (J : ℕ) (hJ : 1 ≤ J)
    (L : ℝ) (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) (C : ℕ)
    (hC : F.NearReturnBound (2 * J) C) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (x : Torus) (j : ℕ), 1 ≤ j →
      4 * (4 * 3 ^ (J - 1)) * (C + 4 * J + 3) < (F.discarded B J r x j).card →
      F.SelectWitness B J r x j := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (5 * L ^ J / 4) / (B - 1))
  refine ⟨N + 1, fun r hr x j hj hcard => ?_⟩
  have hB1 : 0 < B - 1 := by linarith
  have hLJ : 0 < L ^ J := pow_pos (by linarith) _
  have hsmall : L ^ J * Real.exp (-(r : ℝ) * (B - 1)) ≤ 4 / 5 := by
    have h1 : Real.log (5 * L ^ J / 4) < r * (B - 1) := by
      rw [div_lt_iff₀ hB1] at hN
      have : (N : ℝ) ≤ r := by exact_mod_cast (by omega : N ≤ r)
      nlinarith
    have h2 : Real.exp (-(r : ℝ) * (B - 1)) ≤ (5 * L ^ J / 4)⁻¹ := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 5 * L ^ J / 4), ← Real.exp_neg]
      apply Real.exp_le_exp.mpr; linarith
    calc _ ≤ L ^ J * (5 * L ^ J / 4)⁻¹ := mul_le_mul_of_nonneg_left h2 hLJ.le
      _ = 4 / 5 := by field_simp
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨haj, hiJ⟩ := selA_lt J (n + 1) hJ hj
  set a := selA J (n + 1) with ha_def
  set δ := treeDelta B J r a with hδ_def
  set u := treeDelta B J r (n + 1) with hu_def
  have hδpos : 0 < δ := treeDelta_pos _ _ _ _
  have hδ1 : δ < 1 := by
    calc δ ≤ Real.exp (-(r : ℝ)) := treeDelta_le_exp B hB.le J r a
      _ < 1 := by
        rw [← Real.exp_zero]
        have : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        exact Real.exp_lt_exp.mpr (by linarith)
  have hLu : L ^ J * u ≤ 4 / 5 * δ := by
    have := treeDelta_selA B hB.le J r (n + 1) hJ hj
    calc L ^ J * u ≤ L ^ J * (δ * Real.exp (-(r : ℝ) * (B - 1))) :=
          mul_le_mul_of_nonneg_left this hLJ.le
      _ = δ * (L ^ J * Real.exp (-(r : ℝ) * (B - 1))) := by ring
      _ ≤ δ * (4 / 5) := mul_le_mul_of_nonneg_left hsmall hδpos.le
      _ = _ := by ring
  set i := n + 1 - a with hi_def
  set Dj := F.discarded B J r x (n + 1) with hDj_def
  have hDj := fun c (hc : c ∈ Dj) => F.sel_discarded B J r x n hc
  have hcompEx : ∀ c ∈ Dj, ∃ e : List (Bool × Bool), e ≠ c ∧ IsReducedWord e ∧
      e.length ≤ n + 1 ∧ dist (F.wordLoc c x) (F.wordLoc e x) ≤ u ∧
      ∀ s ≤ e.length, s ≤ n → e.drop (e.length - s) ∈ F.retained B J r x s :=
    fun c hc => (hDj c hc).2.2.2
  choose! ef hef using hcompEx
  have hsepA : ∀ v ∈ F.retained B J r x a, ∀ v' ∈ F.retained B J r x a, v ≠ v' →
      δ < dist (F.wordLoc v x) (F.wordLoc v' x) :=
    fun v hv v' hv' hne => F.sel_sep B hB.le J r x le_rfl le_rfl hv hv' hne
  -- one candidate per (first letter, ancestor)
  set T := Dj.image fun c => c.drop (i - 1) with hT_def
  have hT : Dj.card ≤ 3 ^ (J - 1) * T.card := by
    refine Finset.card_le_mul_card_image _ _ fun t _ => ?_
    have hsub : Dj.filter (fun c => c.drop (i - 1) = t) ⊆
        (reducedWords (n + 1)).filter fun w => w.drop ((n + 1) - (a + 1)) = t := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hr, hl, -⟩ := hDj c hc.1
      refine ⟨mem_reducedWords.2 ⟨hl, hr⟩, ?_⟩
      rw [show n + 1 - (a + 1) = i - 1 by omega]; exact hc.2
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 3 ^ ((n + 1) - (a + 1)) * ((reducedWords (a + 1)).filter (· = t)).card := by
          convert card_filter_drop_reducedWords' (· = t) (by omega : 1 ≤ a + 1)
            (by omega : a + 1 ≤ n + 1)
      _ ≤ 3 ^ (J - 1) * 1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Finset.card_le_one.2 fun p hp q hq => by
            rw [Finset.mem_filter] at hp hq; rw [hp.2, hq.2])
      _ = _ := mul_one _
  have hTcard : 16 * (C + 4 * J + 3) < T.card := by
    have : 3 ^ (J - 1) * (16 * (C + 4 * J + 3)) < 3 ^ (J - 1) * T.card := by
      calc _ = 4 * (4 * 3 ^ (J - 1)) * (C + 4 * J + 3) := by ring
        _ < _ := hcard
        _ ≤ _ := hT
    exact Nat.lt_of_mul_lt_mul_left this
  have hTw : ∀ t ∈ T, ∃ c ∈ Dj, c.drop (i - 1) = t := fun t ht => Finset.mem_image.1 ht
  choose! cf hcf using hTw
  -- facts about the chosen candidate of `t ∈ T`
  have hTfacts : ∀ t ∈ T, IsReducedWord (cf t) ∧ (cf t).length = n + 1 ∧
      t = t.headI :: t.tail ∧ t.tail = (cf t).drop i ∧ t.tail ∈ F.retained B J r x a ∧
      F.pathPos (cf t) x a = F.wordLoc t.tail x ∧ (cf t).reverse[a]? = some t.headI := by
    intro t ht
    obtain ⟨hc, hct⟩ := hcf t ht
    obtain ⟨hr, hl, hp, -⟩ := hDj _ hc
    have htail : t.tail = (cf t).drop i := by
      calc t.tail = ((cf t).drop (i - 1)).tail := by rw [hct]
        _ = _ := by rw [List.tail_drop]; congr 1; omega
    have hlen : t.length = a + 1 := by rw [← hct, List.length_drop, hl]; omega
    have hcons : t = t.headI :: t.tail := by
      cases t with
      | nil => simp at hlen
      | cons b v => rfl
    have hpos : F.pathPos (cf t) x a = F.wordLoc t.tail x := by
      rw [pathPos, htail, hl]
    refine ⟨hr, hl, hcons, htail, ?_, hpos, ?_⟩
    · have := hp a (by omega)
      rwa [hl, show n + 1 - a = i from rfl, ← htail] at this
    · rw [List.getElem?_reverse (by omega), hl]
      have h0 : t[0]? = some t.headI := by rw [hcons]; rfl
      have h1 : (cf t)[i - 1 + 0]? = some t.headI := by rw [← List.getElem?_drop, hct]; exact h0
      rw [show n + 1 - 1 - a = i - 1 + 0 by omega, h1]
  -- the most frequent first letter
  obtain ⟨h, -, hh⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T) (t := Finset.univ) (f := List.headI) (n := C + 4 * J + 3)
    (fun _ _ => Finset.mem_univ _) (by
      rw [Finset.card_univ, show Fintype.card (Bool × Bool) = 4 from rfl]; omega)
  set Th := T.filter fun t => t.headI = h with hTh_def
  -- ancestors with a short return near them
  set Bad := (F.retained B J r x a).filter fun v => ∃ w : List (Bool × Bool), w ≠ [] ∧
    IsReducedWord w ∧ w.length ≤ 2 * J ∧
    dist (F.wordLoc w (F.wordLoc v x)) (F.wordLoc v x) ≤ 1 * δ with hBad_def
  have hBad : Bad.card ≤ C := by
    set S := (F.retained B J r x a).image fun v => F.wordLoc v x
    have hS : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y' := by
      intro y hy y' hy' hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hy'
      exact hsepA v hv v' hv' (fun h => hne (by rw [h]))
    refine le_trans ?_ (hC δ hδpos hδ1 S hS)
    refine Finset.card_le_card_of_injOn (fun v => F.wordLoc v x) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_image_of_mem _ hv.1, hv.2⟩
    · intro v hv v' hv' heq
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_filter] at hv hv'
      have := hsepA v hv.1 v' hv'.1 hne
      simp only at heq
      rw [heq, dist_self] at this
      linarith
  have hinj : ∀ t ∈ Th, ∀ t' ∈ Th, t.tail = t'.tail → t = t' := by
    intro t ht t' ht' heq
    rw [Finset.mem_filter] at ht ht'
    rw [(hTfacts t ht.1).2.2.1, (hTfacts t' ht'.1).2.2.1, ht.2, ht'.2, heq]
  set R := Th.filter fun t => t.tail ∉ Bad with hR_def
  have hR : 4 * J + 3 < R.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Th) (fun t => t.tail ∈ Bad)
    have h2 : (Th.filter fun t => t.tail ∈ Bad).card ≤ C := by
      refine le_trans (Finset.card_le_card_of_injOn List.tail ?_ ?_) hBad
      · intro t ht; rw [Finset.mem_coe, Finset.mem_filter] at ht; exact ht.2
      · intro t ht t' ht' heq
        rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
        exact hinj t ht.1 t' ht'.1 heq
    have h3 : (Th.filter fun t => ¬ t.tail ∈ Bad).card = R.card := by
      rw [hR_def]
    have h4 : C + 4 * J + 3 < Th.card := hh
    omega
  have hRT : ∀ t ∈ R, t ∈ T ∧ t.headI = h ∧ t.tail ∉ Bad := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  -- the lists of remaining possible sites
  set Lst : List (Bool × Bool) → Finset Torus := fun t =>
    ((Finset.Ioc a (n + 1)).image (F.pathPos (cf t) x)) ∪
      ((Finset.Icc a (ef (cf t)).length).image (F.pathPos (ef (cf t)) x)) with hLst_def
  have hLcard : ∀ t ∈ T, (Lst t).card ≤ 2 * J + 1 := by
    intro t ht
    have he := (hef _ (hcf t ht).1).2.2.1
    calc (Lst t).card ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.Ioc a (n + 1)).card + (Finset.Icc a (ef (cf t)).length).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by rw [Nat.card_Ioc, Nat.card_Icc]; omega
  -- proximity to the same ancestor
  have hself : ∀ t ∈ R, ∀ z ∈ Lst t, δ / 5 ≤ dist z (F.wordLoc t.tail x) := by
    intro t ht z hz
    obtain ⟨hT', -, hBad'⟩ := hRT t ht
    obtain ⟨hcr, hcl, -, htail, hret, -, -⟩ := hTfacts t hT'
    obtain ⟨hcD, -⟩ := hcf t hT'
    obtain ⟨hne, her, hel, hed, hep⟩ := hef _ hcD
    by_contra hlt
    push Not at hlt
    apply hBad'
    rw [hBad_def, Finset.mem_filter]
    refine ⟨hret, ?_⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_Ioc] at hs
      set l := (cf t).drop (n + 1 - s) with hl_def
      have hll : l.length = s := by rw [hl_def, List.length_drop, hcl]; omega
      have hdrop : l.drop (s - a) = t.tail := by
        rw [hl_def, List.drop_drop, htail]; congr 1; omega
      have hpos : F.pathPos (cf t) x s = F.wordLoc (l.take (s - a)) (F.wordLoc t.tail x) := by
        rw [pathPos, hcl, ← F.wordLoc_append, ← hdrop, List.take_append_drop]
      refine ⟨l.take (s - a), ?_, (hcr.drop _).take _, ?_, ?_⟩
      · apply List.ne_nil_of_length_pos
        rw [List.length_take, hll]; omega
      · rw [List.length_take]; omega
      · rw [← hpos]; linarith
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_Icc] at hs
      set e := ef (cf t) with he_def
      set U := (cf t).take i
      set V := e.take (e.length - s)
      have hU : F.wordLoc (cf t) x = F.wordLoc U (F.wordLoc t.tail x) := by
        rw [← F.wordLoc_append, htail, List.take_append_drop]
      have hV : F.wordLoc e x = F.wordLoc V (F.pathPos e x s) := by
        rw [pathPos, ← F.wordLoc_append, List.take_append_drop]
      have hUl : U.length = i := by rw [List.length_take, hcl]; omega
      have hVl : V.length = e.length - s := by rw [List.length_take]; omega
      have hUV : U ≠ V := by
        intro hUV
        have hVi : V.length = i := by rw [← hUV, hUl]
        have hea : e.length = n + 1 ∧ s = a := by omega
        have hret' := hep a (by omega) (by omega)
        have hsame : e.drop (e.length - a) = t.tail := by
          by_contra hne'
          have := hsepA _ hret' _ hret hne'
          have hz' : F.pathPos e x s = F.wordLoc (e.drop (e.length - a)) x := by
            rw [pathPos, hea.2]
          rw [← hz'] at this
          linarith
        apply hne
        rw [← List.take_append_drop (e.length - s) e, ← List.take_append_drop i (cf t)]
        show V ++ _ = U ++ _
        rw [← hUV, ← htail, ← hsame, hea.2]
      obtain ⟨W, hW0, hWr, hWl, hWd⟩ := F.sel_exists_return hL1 hL U V
        (hcr.take _) (her.take _) (by omega) hUV (F.wordLoc t.tail x) (F.pathPos e x s)
      refine ⟨W, hW0, hWr, by omega, ?_⟩
      rw [← hU, ← hV] at hWd
      have hpow : L ^ V.length ≤ L ^ J := pow_le_pow_right₀ hL1 (by omega)
      have h1 : dist (F.wordLoc W (F.wordLoc t.tail x)) (F.pathPos e x s) ≤ L ^ J * u :=
        hWd.trans (mul_le_mul hpow hed dist_nonneg hLJ.le)
      have h2 := dist_triangle (F.wordLoc W (F.wordLoc t.tail x)) (F.pathPos e x s)
        (F.wordLoc t.tail x)
      linarith
  -- arrows between comparisons
  set A : List (Bool × Bool) → List (Bool × Bool) → Prop := fun t t' =>
    ∃ z ∈ Lst t, dist z (F.wordLoc t'.tail x) < δ / 5 with hA_def
  have hout : ∀ t ∈ R, (R.filter (A t)).card ≤ 2 * J + 1 := by
    intro t ht
    have hsub : R.filter (A t) ⊆ (Lst t).biUnion fun z =>
        R.filter fun t' => dist z (F.wordLoc t'.tail x) < δ / 5 := by
      intro t' ht'
      rw [Finset.mem_filter] at ht'
      obtain ⟨z, hz, hd⟩ := ht'.2
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨ht'.1, hd⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ z ∈ Lst t, (R.filter fun t' => dist z (F.wordLoc t'.tail x) < δ / 5).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Lst t, 1 := Finset.sum_le_sum fun z _ => Finset.card_le_one.2 fun p hp q hq => by
          rw [Finset.mem_filter] at hp hq
          obtain ⟨hpT, hph, -⟩ := hRT p hp.1
          obtain ⟨hqT, hqh, -⟩ := hRT q hq.1
          have hpq : p.tail = q.tail := by
            by_contra hne
            have := hsepA _ (hTfacts p hpT).2.2.2.2.1 _ (hTfacts q hqT).2.2.2.2.1 hne
            have h3 := dist_triangle_left (F.wordLoc p.tail x) (F.wordLoc q.tail x) z
            linarith [hp.2, hq.2]
          have hpTh : p ∈ Th := Finset.mem_filter.2 ⟨hpT, hph⟩
          have hqTh : q ∈ Th := Finset.mem_filter.2 ⟨hqT, hqh⟩
          exact hinj p hpTh q hqTh hpq
      _ = (Lst t).card := by simp
      _ ≤ _ := hLcard t (hRT t ht).1
  obtain ⟨t₁, ht₁, t₂, ht₂, hne12, hA12, hA21⟩ :=
    sel_exists_no_arrow R A (2 * J + 1) hout (by omega)
  -- sites on the old parts and in the lists
  have hold : ∀ (v : List (Bool × Bool)) (s : ℕ), s < a → v ∈ F.retained B J r x s →
      ∀ t ∈ T, δ / 5 ≤ dist (F.wordLoc v x) (F.wordLoc t.tail x) := by
    intro v s hs hv t ht
    have hret := (hTfacts t ht).2.2.2.2.1
    have hne : v ≠ t.tail := by
      intro h'
      have h1 := ((F.treeData_words B J r x s).2 v hv).2
      have h2 := ((F.treeData_words B J r x a).2 _ hret).2
      rw [h'] at h1; omega
    have := F.sel_sep B hB.le J r x hs.le le_rfl hv hret hne
    linarith
  have hfar : ∀ t ∈ R, ∀ t' ∈ R, ¬ A t t' →
      F.SitesFar h (cf t) x (some a) (F.pathPos (cf t) x a) (F.pathPos (cf t') x a) (δ / 5) ∧
      F.SitesFar h (ef (cf t)) x none (F.pathPos (cf t) x a) (F.pathPos (cf t') x a) (δ / 5) := by
    intro t ht t' ht' hA
    obtain ⟨hT, hth, -⟩ := hRT t ht
    obtain ⟨hT', -, -⟩ := hRT t' ht'
    obtain ⟨hcr, hcl, -, -, -, hpos, hrev⟩ := hTfacts t hT
    have hpos' := (hTfacts t' hT').2.2.2.2.2.1
    obtain ⟨hcD, -⟩ := hcf t hT
    obtain ⟨-, -, hcp, -⟩ := hDj _ hcD
    obtain ⟨-, -, hel, -, hep⟩ := hef _ hcD
    rw [hpos, hpos']
    have hLst : ∀ z ∈ Lst t, δ / 5 ≤ dist z (F.wordLoc t.tail x) ∧
        δ / 5 ≤ dist z (F.wordLoc t'.tail x) := by
      intro z hz
      refine ⟨hself t ht z hz, ?_⟩
      by_contra hlt
      push Not at hlt
      exact hA ⟨z, hz, hlt⟩
    constructor
    · refine F.sel_sitesFar_cand h (cf t) x a _ _ _ (Lst t) hcr (by rw [hrev, hth]) hLst
        (fun s hs => ?_) (fun s hs hs' => ?_)
      · have hv := hcp s (by omega)
        exact ⟨hold _ s hs hv t hT, hold _ s hs hv t' hT'⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_Ioc.2 ⟨hs, by rw [hcl] at hs'; exact hs'⟩))
    · refine F.sel_sitesFar_comp h (ef (cf t)) x a _ _ _ (Lst t) hLst
        (fun s hs hs' => ?_) (fun s hs hs' => ?_)
      · have hv := hep s hs' (by omega)
        exact ⟨hold _ s hs hv t hT, hold _ s hs hv t' hT'⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hs, hs'⟩))
  obtain ⟨hT1, hh1, -⟩ := hRT t₁ ht₁
  obtain ⟨hT2, hh2, -⟩ := hRT t₂ ht₂
  obtain ⟨hc1r, hc1l, -, -, hret1, hpos1, hrev1⟩ := hTfacts t₁ hT1
  obtain ⟨hc2r, hc2l, -, -, hret2, hpos2, hrev2⟩ := hTfacts t₂ hT2
  obtain ⟨hne1, he1r, he1l, he1d, -⟩ := hef _ (hcf t₁ hT1).1
  obtain ⟨hne2, he2r, he2l, he2d, -⟩ := hef _ (hcf t₂ hT2).1
  obtain ⟨hf1c, hf1e⟩ := hfar t₁ ht₁ t₂ ht₂ hA12
  obtain ⟨hf2c, hf2e⟩ := hfar t₂ ht₂ t₁ ht₁ hA21
  refine ⟨h, cf t₁, ef (cf t₁), cf t₂, ef (cf t₂),
    ⟨hc1r, he1r, hc2r, he2r, hc1l, hc2l, he1l, he2l, hne1, hne2⟩,
    by rw [hrev1, hh1], by rw [hrev2, hh2], he1d, he2d, ?_, hf1c, F.sitesFar_swap hf2c, hf1e,
    F.sitesFar_swap hf2e⟩
  rw [hpos1, hpos2]
  refine hsepA _ hret1 _ hret2 fun h' => hne12 ?_
  exact hinj t₁ (Finset.mem_filter.2 ⟨hT1, hh1⟩) t₂ (Finset.mem_filter.2 ⟨hT2, hh2⟩) h'

/-- **`lem:select`** with `C_* = C(F, 2J, 1)` from `lem:packreturn`. -/
theorem exists_selectWitness (hF : F.FixNondegenerate) (B : ℝ) (hB : 1 < B) (J : ℕ)
    (hJ : 1 ≤ J) (L : ℝ) (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) :
    ∃ C : ℕ, F.NearReturnBound (2 * J) C ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (x : Torus) (j : ℕ), 1 ≤ j →
      4 * (4 * 3 ^ (J - 1)) * (C + 4 * J + 3) < (F.discarded B J r x j).card →
      F.SelectWitness B J r x j := by
  obtain ⟨C, hC⟩ := F.exists_card_nearReturn_le hF (2 * J) 1 one_pos
  exact ⟨C, hC, F.exists_selectWitness_of_nearReturnBound B hB J hJ L hL1 hL C hC⟩

/-- **Item 3: the last step of `prop:tree`.** If, from some scale on, no root and depth admit
a `SelectWitness`, then at most `4 D_J (C_* + 4J + 3)` candidates are lost per depth. -/
theorem treeLossBound_of_not_selectWitness (hF : F.FixNondegenerate) (B : ℝ) (hB : 1 < B)
    (J : ℕ) (hJ : 1 ≤ J) (L : ℝ) (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L)
    (hno : ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ (x : Torus) (j : ℕ), 1 ≤ j → ¬ F.SelectWitness B J r x j) :
    ∃ C : ℕ, F.NearReturnBound (2 * J) C ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x : Torus, ∀ j ≥ 1,
      (F.discarded B J r x j).card ≤ 4 * (4 * 3 ^ (J - 1)) * (C + 4 * J + 3) := by
  obtain ⟨C, hC, r₀, hr₀⟩ := F.exists_selectWitness hF B hB J hJ L hL1 hL
  obtain ⟨r₁, hr₁⟩ := hno
  refine ⟨C, hC, max r₀ r₁, fun r hr x j hj => ?_⟩
  by_contra hlt
  exact hr₁ r (le_of_max_le_right hr) x j hj
    (hr₀ r (le_of_max_le_left hr) x j hj (not_le.mp hlt))

/-- **Item 3 in the form of `prop:tree`**: `TreeLossBound B J`. -/
theorem treeLossBound_of_noSelect (hF : F.FixNondegenerate) (B : ℝ) (hB : 1 < B)
    (J : ℕ) (hJ : 1 ≤ J) (L : ℝ) (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L)
    (hno : ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ (x : Torus) (j : ℕ), 1 ≤ j → ¬ F.SelectWitness B J r x j) :
    F.TreeLossBound B J := by
  obtain ⟨C, -, r₀, hr₀⟩ := F.treeLossBound_of_not_selectWitness hF B hB J hJ L hL1 hL hno
  exact ⟨r₀, _, hr₀⟩

end ConservativePair

end TorusEoA

import TorusEoA.FreeWalk
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Symmetry of the stopped reduced word

Torus paper L966: "The stopped reduced word has law `𝐏_n` by the symmetry of the regular tree
about its root."

The event `stopsAt n m u` (the reduced walk first reaches length `n` at a time `≤ m`, at the
word `u`) depends only on the first `m` letters, so its probability is `4^{-m}` times the number
of letter strings of length `m` realizing it. A tree automorphism mapping `u` to `u'` is realized
by an adapted relabeling of letters `Φ` (the `j`-th letter is permuted by a permutation depending
on the current reduced word); `Φ` is injective on strings of length `m` and maps the strings
stopping at `u` to strings stopping at `u'`. By symmetry the two counts agree.

The walk (`letterLaw`, `freeWalk`, `invLetter`, `stepReduce`, `redWord`) is defined in
`TorusEoA/FreeWalk.lean`. `IsReduced` uses `List.IsChain`.
-/

open MeasureTheory

namespace TorusEoA.StoppedWord


/-- Reduced words: no letter is followed (towards the tail) by its inverse. -/
def IsReduced (w : List (Bool × Bool)) : Prop := List.IsChain (fun a b => b ≠ invLetter a) w

/-- The event that the reduced walk first reaches length `n` at a time `≤ m`, at the word `u`. -/
def stopsAt (n m : ℕ) (u : List (Bool × Bool)) : Set (ℕ → Bool × Bool) :=
  {ω | ∃ j ≤ m, redWord ω j = u ∧ ∀ i < j, (redWord ω i).length < n}

/-! ### Tree automorphisms as adapted letter relabelings -/

/-- A reference letter. -/
def e0 : Bool × Bool := (false, false)

/-- An involution sending the backward letter `invLetter b` to `e0`. -/
def kap (b : Bool × Bool) : Equiv.Perm (Bool × Bool) := Equiv.swap (invLetter b) e0

lemma kap_apply_inv (b : Bool × Bool) : kap b (invLetter b) = e0 := Equiv.swap_apply_left _ _

lemma kap_apply_e0 (c : Bool × Bool) : kap c e0 = invLetter c := Equiv.swap_apply_right _ _

lemma kap_kap (c a : Bool × Bool) : kap c (kap c a) = a := Equiv.swap_apply_self _ _ _

lemma kap_ne_e0 {a b : Bool × Bool} (h : b ≠ invLetter a) : kap b a ≠ e0 := by
  revert a b; decide

/-- The permutation applied at the vertex `v` whose image vertex is `t`: at the root `θ 0`,
elsewhere `θ |v|` conjugated so that the backward letter of `v` goes to that of `t`. -/
def piv (θ : ℕ → Equiv.Perm (Bool × Bool)) :
    List (Bool × Bool) → List (Bool × Bool) → Equiv.Perm (Bool × Bool)
  | [], _ => θ 0
  | _ :: rest, [] => θ (rest.length + 1)
  | b :: rest, c :: _ => kap c * θ (rest.length + 1) * kap b

/-- The tree map induced by `θ`. -/
def Tw (θ : ℕ → Equiv.Perm (Bool × Bool)) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | a :: v => piv θ v (Tw θ v) a :: Tw θ v

/-- Admissible `θ`: off the root, `θ k` fixes `e0`. -/
def Good (θ : ℕ → Equiv.Perm (Bool × Bool)) : Prop := ∀ k, θ (k + 1) e0 = e0

lemma length_Tw (θ : ℕ → Equiv.Perm (Bool × Bool)) (v : List (Bool × Bool)) :
    (Tw θ v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [Tw, ih]

lemma piv_congr {θ θ' : ℕ → Equiv.Perm (Bool × Bool)} (v t : List (Bool × Bool))
    (h : θ v.length = θ' v.length) : piv θ v t = piv θ' v t := by
  cases v with
  | nil => exact h
  | cons b rest => cases t <;> simp only [piv] <;> simp only [List.length_cons] at h <;> rw [h]

lemma Tw_congr {θ θ' : ℕ → Equiv.Perm (Bool × Bool)} (v : List (Bool × Bool))
    (h : ∀ k < v.length, θ k = θ' k) : Tw θ v = Tw θ' v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ih' := ih (fun k hk => h k (by simp; omega))
    simp only [Tw, ih', piv_congr v (Tw θ' v) (h v.length (by simp))]

/-- The tree map commutes with one step of the reduced walk. -/
lemma stepReduce_Tw (θ : ℕ → Equiv.Perm (Bool × Bool)) (hθ : Good θ)
    (v : List (Bool × Bool)) (a : Bool × Bool) :
    stepReduce (Tw θ v) (piv θ v (Tw θ v) a) = Tw θ (stepReduce v a) := by
  cases v with
  | nil => rfl
  | cons b rest =>
    have hT : Tw θ (b :: rest) = piv θ rest (Tw θ rest) b :: Tw θ rest := rfl
    rw [hT]
    set c := piv θ rest (Tw θ rest) b
    have key : piv θ (b :: rest) (c :: Tw θ rest) (invLetter b) = invLetter c := by
      simp only [piv, Equiv.Perm.mul_apply, kap_apply_inv]
      rw [hθ rest.length, kap_apply_e0]
    have hiff : piv θ (b :: rest) (c :: Tw θ rest) a = invLetter c ↔ a = invLetter b := by
      rw [← key]; exact (Equiv.apply_eq_iff_eq _)
    by_cases h : a = invLetter b
    · subst h
      simp only [stepReduce, key, ↓reduceIte]
    · simp only [stepReduce, h, ↓reduceIte]
      have h' : ¬ piv θ (b :: rest) (c :: Tw θ rest) a = invLetter c := fun h' => h (hiff.mp h')
      simp only [h', ↓reduceIte]
      rfl

/-- Existence of an admissible `θ` whose tree map sends `u` to `u'`. -/
lemma exists_theta : ∀ (u u' : List (Bool × Bool)), IsReduced u → IsReduced u' →
    u.length = u'.length → ∃ θ, Good θ ∧ Tw θ u = u'
  | [], [], _, _, _ => ⟨fun _ => 1, fun _ => rfl, rfl⟩
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: v, a' :: v', hu, hu', h => by
    obtain ⟨θ, hθ, hT⟩ := exists_theta v v' (List.IsChain.tail hu) (List.IsChain.tail hu')
      (by simpa using h)
    cases v with
    | nil =>
      cases v' with
      | nil =>
        refine ⟨Function.update θ 0 (Equiv.swap a a'), fun k => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hθ k
        · simp [Tw, piv]
      | cons _ _ => simp at h
    | cons b rest =>
      cases v' with
      | nil => simp at h
      | cons b' rest' =>
        have hab : kap b a ≠ e0 := kap_ne_e0 (List.isChain_cons_cons.mp hu).1
        have hab' : kap b' a' ≠ e0 := kap_ne_e0 (List.isChain_cons_cons.mp hu').1
        let σ := Equiv.swap (kap b a) (kap b' a')
        refine ⟨Function.update θ (rest.length + 1) σ, fun k => ?_, ?_⟩
        · by_cases hk : k + 1 = rest.length + 1
          · rw [hk, Function.update_self]
            exact Equiv.swap_apply_of_ne_of_ne hab.symm hab'.symm
          · rw [Function.update_of_ne hk]; exact hθ k
        · have hT' : Tw (Function.update θ (rest.length + 1) σ) (b :: rest) = b' :: rest' := by
            rw [← hT]
            exact Tw_congr _ (fun k hk => Function.update_of_ne (by simp at hk; omega) _ _)
          show piv _ (b :: rest) (Tw _ (b :: rest)) a :: Tw _ (b :: rest) = a' :: b' :: rest'
          rw [hT']
          simp only [piv, Equiv.Perm.mul_apply, Function.update_self, σ, Equiv.swap_apply_left,
            kap_kap]

/-! ### The relabeling of letter strings -/

/-- The adapted relabeling: the `j`-th letter is permuted according to the current word. -/
def Phi (θ : ℕ → Equiv.Perm (Bool × Bool)) (ω : ℕ → Bool × Bool) : ℕ → Bool × Bool :=
  fun j => piv θ (redWord ω j) (Tw θ (redWord ω j)) (ω j)

lemma redWord_Phi (θ : ℕ → Equiv.Perm (Bool × Bool)) (hθ : Good θ) (ω : ℕ → Bool × Bool)
    (j : ℕ) : redWord (Phi θ ω) j = Tw θ (redWord ω j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show stepReduce (redWord (Phi θ ω) j) (Phi θ ω j) = Tw θ (stepReduce (redWord ω j) (ω j))
    rw [ih]
    exact stepReduce_Tw θ hθ _ _

/-- `redWord ω j` depends only on the letters before time `j`. -/
lemma redWord_congr {ω ω' : ℕ → Bool × Bool} {j : ℕ} (h : ∀ i < j, ω i = ω' i) :
    redWord ω j = redWord ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show stepReduce (redWord ω j) (ω j) = stepReduce (redWord ω' j) (ω' j)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h j (Nat.lt_succ_self j)]

/-- Extension of a string of length `m` by the reference letter. -/
def extend (m : ℕ) (x : Finset.range m → Bool × Bool) : ℕ → Bool × Bool :=
  fun i => if h : i ∈ Finset.range m then x ⟨i, h⟩ else e0

lemma redWord_extend (ω : ℕ → Bool × Bool) {j m : ℕ} (hj : j ≤ m) :
    redWord (extend m ((Finset.range m).restrict ω)) j = redWord ω j :=
  redWord_congr (fun i hi => by
    simp [extend, Finset.restrict, show i < m by omega])

/-- The strings of length `m` whose walk stops at `u`. -/
def strings (n m : ℕ) (u : List (Bool × Bool)) : Set (Finset.range m → Bool × Bool) :=
  {x | extend m x ∈ stopsAt n m u}

lemma stopsAt_eq (n m : ℕ) (u : List (Bool × Bool)) :
    stopsAt n m u = (Finset.range m).restrict ⁻¹' strings n m u := by
  ext ω
  simp only [Set.mem_preimage, strings, stopsAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, hj, by rw [redWord_extend ω hj]; exact h1,
      fun i hi => by rw [redWord_extend (j := i) (m := m) ω (by omega)]; exact h2 i hi⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, hj, by rw [← redWord_extend ω hj]; exact h1,
      fun i hi => by rw [← redWord_extend (j := i) (m := m) ω (by omega)]; exact h2 i hi⟩

lemma letterLaw_singleton (a : Bool × Bool) : letterLaw {a} = (4 : ENNReal)⁻¹ := by
  simp [letterLaw]

open Classical in
lemma freeWalk_restrict_preimage (m : ℕ) (A : Set (Finset.range m → Bool × Bool)) :
    freeWalk ((Finset.range m).restrict ⁻¹' A) = (A.toFinset.card : ENNReal) * (4 : ENNReal)⁻¹ ^ m := by
  rw [← Measure.map_apply (Finset.measurable_restrict _) (A.to_countable.measurableSet),
    freeWalk, Measure.infinitePi_map_restrict]
  conv_lhs => rw [← Set.coe_toFinset A, ← sum_measure_singleton]
  simp only [Measure.pi_singleton, letterLaw_singleton, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_range, Finset.sum_const, nsmul_eq_mul]

open Classical in
lemma card_strings_le (n m : ℕ) (u u' : List (Bool × Bool))
    (hu : IsReduced u) (hu' : IsReduced u') (hlen : u.length = n) (hlen' : u'.length = n) :
    (strings n m u).toFinset.card ≤ (strings n m u').toFinset.card := by
  obtain ⟨θ, hθ, hT⟩ := exists_theta u u' hu hu' (hlen.trans hlen'.symm)
  let Ψ : (Finset.range m → Bool × Bool) → (Finset.range m → Bool × Bool) :=
    fun x => (Finset.range m).restrict (Phi θ (extend m x))
  have hΨ : ∀ x {j}, j ≤ m →
      redWord (extend m (Ψ x)) j = Tw θ (redWord (extend m x) j) := fun x j hj => by
    rw [redWord_extend _ hj, redWord_Phi θ hθ]
  apply Finset.card_le_card_of_injOn Ψ
  · intro x hx
    have hx' : x ∈ strings n m u := by simpa using hx
    obtain ⟨j, hj, h1, h2⟩ := hx'
    have hy : Ψ x ∈ strings n m u' := ⟨j, hj, by rw [hΨ x hj, h1, hT],
      fun i hi => by rw [hΨ x (j := i) (by omega), length_Tw]; exact h2 i hi⟩
    simpa using hy
  · intro x _ y _ hxy
    have hP : ∀ i (hi : i < m), Phi θ (extend m x) i = Phi θ (extend m y) i := fun i hi => by
      have := congrFun hxy ⟨i, Finset.mem_range.mpr hi⟩
      simpa [Ψ, Finset.restrict] using this
    have hω : ∀ i, i < m → extend m x i = extend m y i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        intro hi
        have hrw : redWord (extend m x) i = redWord (extend m y) i :=
          redWord_congr (fun k hk => IH k hk (by omega))
        have := hP i hi
        simp only [Phi, hrw] at this
        exact (Equiv.injective _) this
    funext ⟨i, hi⟩
    have := hω i (Finset.mem_range.mp hi)
    simpa [extend, hi] using this

/-- **Symmetry of the stopped word** (L966): all reduced words of length `n` are equally likely. -/
theorem freeWalk_stopsAt_eq (n m : ℕ) (u u' : List (Bool × Bool))
    (hu : IsReduced u) (hu' : IsReduced u') (hlen : u.length = n) (hlen' : u'.length = n) :
    freeWalk (stopsAt n m u) = freeWalk (stopsAt n m u') := by
  classical
  rw [stopsAt_eq, stopsAt_eq, freeWalk_restrict_preimage, freeWalk_restrict_preimage,
    le_antisymm (card_strings_le n m u u' hu hu' hlen hlen')
      (card_strings_le n m u' u hu' hu hlen' hlen)]

end TorusEoA.StoppedWord

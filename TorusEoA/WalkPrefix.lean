import TorusEoA.FreeWalk
import TorusEoA.ReturnsIterate

/-!
# Prefixes of the reduced walk word (inside the proof of `prop:slow`)

Torus paper L966–968: "Each prefix of that word lies on the unique route to the stopped vertex
and was visited at some time ≤ σ. Formal cancellation preserves the actual diffeomorphism and
its derivative."

* `signedCM_redWord_toFun`, `signedCM_redWord_derT`: the reduced word `redWord ω j` (stored with
  the most recently applied letter at the head, hence reversed) and the full walk word
  `walkWord ω j` (in application order) have the same lift, hence the same torus map and
  derivative.
* `exists_redWord_eq_drop`: every ancestor of the current vertex of the free walk (the reduced
  word with its `k` most recently applied letters removed) was visited at some earlier time.
-/

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The free walk word through time `j`, in application order. -/
def walkWord (ω : ℕ → Bool × Bool) (j : ℕ) : List (Bool × Bool) := List.ofFn fun i : Fin j => ω i

lemma walkWord_succ (ω : ℕ → Bool × Bool) (j : ℕ) :
    walkWord ω (j + 1) = walkWord ω j ++ [ω j] := by
  rw [walkWord, walkWord, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- A letter followed by its inverse letter acts as the identity on `ℝ²`. -/
lemma letterCM_invLetter_comp (a : Bool × Bool) :
    (F.letterCM (invLetter a)).toFun ∘ (F.letterCM a).toFun = id := by
  funext x
  rcases a with ⟨b, s⟩
  cases s
  · exact (F.sel b).right_inv x
  · exact (F.sel b).left_inv x

/-- The lift of a one-letter word is the letter map. -/
lemma signedCM_singleton_toFun (a : Bool × Bool) :
    (F.signedCM [a]).toFun = (F.letterCM a).toFun := rfl

/-- One step of reduction: the lift of the (reversed) reduced word after appending `a` is the
letter map of `a` after the lift of the (reversed) previous word. -/
lemma signedCM_reverse_stepReduce_toFun (w : List (Bool × Bool)) (a : Bool × Bool) :
    (F.signedCM (stepReduce w a).reverse).toFun =
      (F.letterCM a).toFun ∘ (F.signedCM w.reverse).toFun := by
  cases w with
  | nil => rfl
  | cons b rest =>
    by_cases h : a = invLetter b
    · subst h
      rw [stepReduce, ite_eq_left rfl, List.reverse_cons, F.signedCM_append_toFun,
        signedCM_singleton_toFun, ← Function.comp_assoc, F.letterCM_invLetter_comp,
        Function.id_comp]
    · rw [stepReduce, ite_eq_right h, List.reverse_cons, F.signedCM_append_toFun,
        signedCM_singleton_toFun]

/-- **Formal cancellation preserves the map** (L967). -/
theorem signedCM_redWord_toFun (ω : ℕ → Bool × Bool) (j : ℕ) :
    (F.signedCM (redWord ω j).reverse).toFun = (F.signedCM (walkWord ω j)).toFun := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show redWord ω (j + 1) = stepReduce (redWord ω j) (ω j) from rfl,
      F.signedCM_reverse_stepReduce_toFun, ih, walkWord_succ, F.signedCM_append_toFun,
      signedCM_singleton_toFun]

/-- … and hence the torus map. -/
theorem signedCM_redWord_torusMap (ω : ℕ → Bool × Bool) (j : ℕ) :
    (F.signedCM (redWord ω j).reverse).torusMap = (F.signedCM (walkWord ω j)).torusMap := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rw [ConservativeMap.torusMap_tproj, ConservativeMap.torusMap_tproj,
      F.signedCM_redWord_toFun]

/-- … and hence the torus map and the derivative. -/
theorem signedCM_redWord_derT (ω : ℕ → Bool × Bool) (j : ℕ) :
    (F.signedCM (redWord ω j).reverse).derT = (F.signedCM (walkWord ω j)).derT := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rw [ConservativeMap.derT_tproj, ConservativeMap.derT_tproj, F.signedCM_redWord_toFun]

/-- A reduction step either extends the word by the new letter or removes its head. -/
lemma stepReduce_eq_cons_or_eq_drop (w : List (Bool × Bool)) (a : Bool × Bool) :
    stepReduce w a = a :: w ∨ stepReduce w a = w.drop 1 := by
  cases w with
  | nil => exact Or.inl rfl
  | cons b rest =>
    by_cases h : a = invLetter b
    · right; simp [stepReduce, h]
    · left; simp [stepReduce, h]

/-- **Ancestors are visited** (L966): every tail `(redWord ω m).drop k` (an ancestor of the
current vertex: the word with its `k` most recently applied letters removed) equals
`redWord ω i` for some `i ≤ m`. -/
theorem exists_redWord_eq_drop (ω : ℕ → Bool × Bool) (m k : ℕ) :
    ∃ i ≤ m, redWord ω i = (redWord ω m).drop k := by
  induction m generalizing k with
  | zero => exact ⟨0, le_rfl, by simp [redWord]⟩
  | succ m ih =>
    have hstep : redWord ω (m + 1) = stepReduce (redWord ω m) (ω m) := rfl
    rcases stepReduce_eq_cons_or_eq_drop (redWord ω m) (ω m) with h | h
    · cases k with
      | zero => exact ⟨m + 1, le_rfl, by simp⟩
      | succ k =>
        obtain ⟨i, hi, hik⟩ := ih k
        refine ⟨i, by omega, ?_⟩
        rw [hstep, h, List.drop_succ_cons, hik]
    · obtain ⟨i, hi, hik⟩ := ih (1 + k)
      refine ⟨i, by omega, ?_⟩
      rw [hstep, h, List.drop_drop, hik]

end ConservativePair

end TorusEoA

import TorusEoA.SignedWord

/-!
# The orbit tree and its retention rule (`prop:tree`, L593–606)

Vertices of the orbit tree are formal reduced signed words. A word is stored with its **last
applied letter at the head**, which is the convention of `FreeWalk.lean`. Its location at the
root `x` is `wordLoc F w x = (signedCM w.reverse).torusMap x`.

For a scale `r` and a grouping `J`, the separations are `δ_j = exp(−r B^{⌈j/J⌉})` (eq:delta).
* Depth 0 retains the root.
* At depth `j`, the candidates are the reduced children `a :: v` of retained `v`.
* A candidate is discarded if it lies within `δ_j` of an older retained vertex or of another
  candidate.
* The rest are retained.

`TreeLossBound` is the conclusion of `prop:tree`: from some scale on, at most `C` candidates are
discarded at each depth, for every root. T5 proves it for the sampled pairs; T4 (`lem:marks`)
takes it as a hypothesis.
-/

open MeasureTheory

namespace TorusEoA

/-- The inverse of a signed letter. -/
def letterInv (a : Bool × Bool) : Bool × Bool := (a.1, !a.2)

/-- Reduced words, head = last letter: the head is never followed by its inverse. -/
def IsReducedWord (w : List (Bool × Bool)) : Prop :=
  List.IsChain (fun a b => b ≠ letterInv a) w

namespace ConservativePair

variable (F : ConservativePair)

/-- The location `w(x)` of a tree vertex. -/
noncomputable def wordLoc (w : List (Bool × Bool)) (x : Torus) : Torus :=
  (F.signedCM w.reverse).torusMap x

/-- The separation scales `δ_j = exp(−r B^{⌈j/J⌉})` (eq:delta). -/
noncomputable def treeDelta (B : ℝ) (J r j : ℕ) : ℝ :=
  Real.exp (-(r : ℝ) * B ^ ((j + J - 1) / J))

open Classical in
/-- Retained vertices and discarded candidates through depth `j` for root `x`. Returns the
retained set at depth `j` together with all retained vertices of smaller depth. -/
noncomputable def treeStep (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ)
    (older : Finset (List (Bool × Bool))) (prev : Finset (List (Bool × Bool))) :
    Finset (List (Bool × Bool)) × Finset (List (Bool × Bool)) :=
  let cand : Finset (List (Bool × Bool)) :=
    (prev.biUnion fun v => (Finset.univ : Finset (Bool × Bool)).image fun a => a :: v).filter
      fun c => IsReducedWord c
  let close : List (Bool × Bool) → Prop := fun c =>
    (∃ u ∈ older ∪ prev, dist (F.wordLoc c x) (F.wordLoc u x) ≤ treeDelta B J r j) ∨
    (∃ c' ∈ cand, c' ≠ c ∧ dist (F.wordLoc c x) (F.wordLoc c' x) ≤ treeDelta B J r j)
  (cand.filter fun c => ¬ close c, cand.filter close)

open Classical in
/-- `(older, retained at depth j, discarded at depth j)`, by recursion on the depth. -/
noncomputable def treeData (B : ℝ) (J r : ℕ) (x : Torus) :
    ℕ → Finset (List (Bool × Bool)) × Finset (List (Bool × Bool)) × Finset (List (Bool × Bool))
  | 0 => (∅, {[]}, ∅)
  | j + 1 =>
    let d := treeData B J r x j
    let s := F.treeStep B J r x (j + 1) (d.1 ∪ d.2.1) d.2.1
    (d.1 ∪ d.2.1, s.1, s.2)

/-- Retained vertices at depth `j`. -/
noncomputable def retained (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) : Finset (List (Bool × Bool)) :=
  (F.treeData B J r x j).2.1

/-- Candidates discarded at depth `j`. -/
noncomputable def discarded (B : ℝ) (J r : ℕ) (x : Torus) (j : ℕ) :
    Finset (List (Bool × Bool)) :=
  (F.treeData B J r x j).2.2

/-- **The conclusion of `prop:tree`** (L608–611): from some scale on, every root loses at most
`C` candidates at every depth. -/
def TreeLossBound (B : ℝ) (J : ℕ) : Prop :=
  ∃ r₀ C : ℕ, ∀ r ≥ r₀, ∀ x : Torus, ∀ j ≥ 1, (F.discarded B J r x j).card ≤ C

end ConservativePair

end TorusEoA

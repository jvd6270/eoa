import TorusEoA.OrbitTree

/-!
# The orbit graph of a finite configuration (`lem:graph`, L567–603)

A finite orbit configuration is recorded as a directed labelled multigraph (L571–573).
* Its vertices are positions in a type `V` (for the torus, `V = Torus`).
* Its edges are the positive equations `h_b(y) = z`.

We encode the edges by two partial maps `σ : Bool → V → Option V`, where `σ b y = some z` is the
equation `h_b(y) = z`. An edge is identified with the pair `(b, y)` of its label and its source.
This is legitimate since, for a fixed label, the source determines the target. In particular,
distinct equations between the same vertices (opposite arrows, two labels) are distinct edges, and
a loop `h_b(y) = y` is a single edge with two traversal directions.

A walk along a signed word `w` (stored with its **last applied letter at the head**, as in
`OrbitTree.lean`) is a vertex sequence `x : ℕ → V`. At step `k < |w|` it applies the letter
`letterAt w k = w.reverse[k]` and moves from `x k` to `x (k+1)`.
* A forward letter `(b, true)` uses the edge `(b, x k)`, with `σ b (x k) = some (x (k+1))`.
* An inverse letter `(b, false)` uses the edge `(b, x (k+1))` backwards, with
  `σ b (x (k+1)) = some (x k)`.

## Main results

* `card_visited_le_card_usedEdges` (**e ≥ v**, L593–594): along a closed walk of a nonempty
  reduced word, the number of distinct edges used is at least the number of distinct vertices
  visited. No injectivity of `σ` is needed. The proof is by first entries: each newly visited
  vertex is entered through a new edge. If there were no further edge, the walk would have to
  reverse its last step out of the last new vertex.
* `card_vertices_le_card_edgeSet`: the same for a finite graph all of whose vertices and edges
  are used by the walk.
* `card_edgeSet_of_total` and `card_edgeSet_configGraph_of_invariant` (**finite joint orbit**,
  L592): if every vertex is the source of an `f`-edge and a `g`-edge, then `e = 2v`.
* `exists_cancel`, `exists_cancel_of_isReducedWord` (L596–598): cancelling inverse initial and
  terminal steps leaves a nonempty closed walk with no reversal across its junction.
* `exists_cancel_stepProd` (L600–601): for a group-valued step labelling with inverse letters
  labelled by inverses, the product along the walk is `P⁻¹ · M · P`, where `P` is the product
  along the cancelled path and `M` the product along the remaining closed walk.
* `stepProd_mul_eq_pow`: a product over `k` periods of a periodic labelling is `C ^ k`.

* `exists_period_of_card_le` (L598–599): a periodic walk with no reversal whose graph has
  `e' ≤ v'` has two half-edges at each vertex, so each step determines the next and the walk is
  periodic with a period `L ≥ 1` dividing its length.
* `card_inner_le` (L595): if `e ≤ v` for the whole walk, then `e' ≤ v'` for the walk left after
  cancellation.
* `exists_cancel_winding` (L595–599): for `e = v`, the walk left after cancellation is periodic
  with period `L ≥ 1`, and its length is `k L` with `k ≥ 1`.
* `exists_cancel_winding_stepProd` (L600–601): the product along the walk is `P⁻¹ · C ^ k · P`.

* `exists_period_edges_of_card_le`, `exists_cancel_winding_edges`: the steps of one minimal
  period use pairwise distinct edges, and every step of the remaining walk uses one of them. So
  `C`, the product over one period, contains each cycle edge exactly once.
-/

namespace TorusEoA

namespace OrbitGraph

variable {V : Type*}

/-- One step along the signed letter `a`, from `y` to `z`. -/
def GStep (σ : Bool → V → Option V) (a : Bool × Bool) (y z : V) : Prop :=
  if a.2 then σ a.1 y = some z else σ a.1 z = some y

/-- The edge `(label, source)` traversed by a step along `a` from `y` to `z`. -/
def stepEdge (a : Bool × Bool) (y z : V) : Bool × V :=
  if a.2 then (a.1, y) else (a.1, z)

/-- The letter applied at step `k` of a word stored with its last applied letter at the head. -/
def letterAt (w : List (Bool × Bool)) (k : ℕ) : Bool × Bool :=
  w.reverse.getD k (true, true)

/-- `x` is a walk along `w`: step `k` applies `letterAt w k` from `x k` to `x (k+1)`. -/
def IsWalk (σ : Bool → V → Option V) (w : List (Bool × Bool)) (x : ℕ → V) : Prop :=
  ∀ k < w.length, GStep σ (letterAt w k) (x k) (x (k + 1))

variable [DecidableEq V] in
/-- The distinct vertices visited by the walk `x` along `w`. -/
def visited (w : List (Bool × Bool)) (x : ℕ → V) : Finset V :=
  (Finset.range (w.length + 1)).image x

variable [DecidableEq V] in
/-- The distinct edges used by the walk `x` along `w`. -/
def usedEdges (w : List (Bool × Bool)) (x : ℕ → V) : Finset (Bool × V) :=
  (Finset.range w.length).image fun k => stepEdge (letterAt w k) (x k) (x (k + 1))

/-- Both endpoints of a step are endpoints of any step along the same edge. -/
lemma ends_of_stepEdge_eq {σ : Bool → V → Option V} {a a' : Bool × Bool} {y z y' z' : V}
    (h : GStep σ a y z) (h' : GStep σ a' y' z')
    (he : stepEdge a' y' z' = stepEdge a y z) :
    (y' = y ∨ y' = z) ∧ (z' = y ∨ z' = z) := by
  obtain ⟨b, s⟩ := a
  obtain ⟨b', s'⟩ := a'
  cases s <;> cases s' <;> simp only [GStep, stepEdge, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at h h' he <;> obtain ⟨rfl, rfl⟩ := he <;> rw [h] at h' <;> cases h' <;> simp

/-- **An immediate reversal.** Two consecutive steps along the same non-loop edge use inverse
letters. -/
lemma eq_letterInv_of_stepEdge_eq {σ : Bool → V → Option V} {a a' : Bool × Bool} {y z u : V}
    (h : GStep σ a y z) (h' : GStep σ a' z u) (hyz : y ≠ z)
    (he : stepEdge a' z u = stepEdge a y z) : a' = letterInv a := by
  obtain ⟨b, s⟩ := a
  obtain ⟨b', s'⟩ := a'
  cases s <;> cases s' <;> simp only [GStep, stepEdge, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at h h' he <;> simp only [letterInv, Prod.mk.injEq]
  · obtain ⟨rfl, rfl⟩ := he
    rw [h'] at h
    cases h
    exact absurd rfl hyz
  · exact ⟨he.1, rfl⟩
  · exact ⟨he.1, rfl⟩
  · exact absurd he.2.symm hyz

variable [DecidableEq V]

/-- **`e ≥ v` for sequences.** A closed walk of positive length `n` along letters `a` with no
immediate reversal uses at least as many distinct edges as it visits distinct vertices. -/
theorem card_image_le_card_edges (σ : Bool → V → Option V) (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0) :
    ((Finset.range (n + 1)).image x).card ≤
      ((Finset.range n).image fun k => stepEdge (a k) (x k) (x (k + 1))).card := by
  classical
  set E : ℕ → Bool × V := fun k => stepEdge (a k) (x k) (x (k + 1)) with hE
  set used := (Finset.range n).image E with hused
  -- the steps entering a new vertex
  set N := (Finset.range n).filter (fun k => ∀ j ≤ k, x j ≠ x (k + 1)) with hN
  have hmemN : ∀ k, k ∈ N ↔ k < n ∧ ∀ j ≤ k, x j ≠ x (k + 1) := by
    intro k
    simp [hN]
  -- (A) every visited vertex is the start or is entered for the first time at a step in `N`
  have hA : (Finset.range (n + 1)).image x ⊆ insert (x 0) (N.image fun k => x (k + 1)) := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
    have hex : ∃ m', x m' = x m := ⟨m, rfl⟩
    have hmin := Nat.find_min' hex rfl
    have hspec := Nat.find_spec hex
    rcases hfind : Nat.find hex with _ | k
    · rw [hfind] at hspec
      exact Finset.mem_insert.2 (Or.inl hspec.symm)
    · rw [hfind] at hspec hmin
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, (hmemN k).2 ⟨?_, ?_⟩, hspec⟩)
      · have := Finset.mem_range.1 hm
        omega
      · intro j hj hxj
        have := Nat.find_min hex (show j < Nat.find hex by omega)
        exact this (hxj.trans hspec)
  have hcardA : ((Finset.range (n + 1)).image x).card ≤ N.card + 1 :=
    (Finset.card_le_card hA).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  -- (B) the entering edges are distinct
  have hinj : Set.InjOn E N := by
    have key : ∀ k ∈ N, ∀ k' ∈ N, k < k' → E k' = E k → False := by
      intro k hk k' hk' hlt heq
      obtain ⟨hk1, -⟩ := (hmemN k).1 hk
      obtain ⟨hk'1, hk'2⟩ := (hmemN k').1 hk'
      have hends := (ends_of_stepEdge_eq (hstep k hk1) (hstep k' hk'1) heq).2
      rcases hends with h | h
      · exact hk'2 k hlt.le h.symm
      · exact hk'2 (k + 1) hlt h.symm
    intro k hk k' hk' heq
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact (key k hk k' hk' hlt heq.symm).elim
    · rfl
    · exact (key k' hk' k hk hlt heq).elim
  have hsub : N.image E ⊆ used := by
    apply Finset.image_subset_image
    intro k hk
    exact Finset.mem_range.2 ((hmemN k).1 hk).1
  have hcardB : N.card ≤ used.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  by_contra hlt
  push Not at hlt
  have hcardN : used.card ≤ N.card := by omega
  have heqU : N.image E = used :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj]; exact hcardN)
  -- (D) the last new vertex
  have hNne : N.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : E 0 ∈ used := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩
    rw [← heqU, hne, Finset.image_empty] at h0
    exact Finset.notMem_empty _ h0
  set t := N.max' hNne with ht
  have htN : t ∈ N := N.max'_mem hNne
  obtain ⟨htn, htnew⟩ := (hmemN t).1 htN
  have ht1 : t + 1 < n := by
    rcases Nat.lt_or_ge (t + 1) n with h | h
    · exact h
    · exfalso
      have : t + 1 = n := by omega
      exact htnew 0 (Nat.zero_le _) (by rw [this, hclosed])
  have hEt1 : E (t + 1) ∈ N.image E := by
    rw [heqU]
    exact Finset.mem_image.2 ⟨t + 1, Finset.mem_range.2 ht1, rfl⟩
  obtain ⟨k, hkN, hk⟩ := Finset.mem_image.1 hEt1
  have hkt : k ≤ t := N.le_max' k hkN
  have hk1 : k < n := ((hmemN k).1 hkN).1
  have hends := (ends_of_stepEdge_eq (hstep k hk1) (hstep (t + 1) ht1) hk.symm).1
  have hkt' : k = t := by
    rcases hends with h | h
    · exact (htnew k hkt h.symm).elim
    · by_contra hne
      exact htnew (k + 1) (by omega) h.symm
  rw [hkt'] at hk
  have hne : x t ≠ x (t + 1) := htnew t le_rfl
  exact hred t ht1 (eq_letterInv_of_stepEdge_eq (hstep t htn) (hstep (t + 1) ht1) hne hk.symm)

/-- A reduced word has no immediate reversal in application order. -/
lemma letterAt_succ_ne_of_isReducedWord {w : List (Bool × Bool)} (hw : IsReducedWord w)
    (k : ℕ) (hk : k + 1 < w.length) :
    letterAt w (k + 1) ≠ letterInv (letterAt w k) := by
  have hrev : w.reverse.IsChain (fun a b => b ≠ letterInv a) := by
    rw [List.isChain_reverse]
    refine hw.imp fun a b hab hba => hab ?_
    rw [hba]
    simp [letterInv]
  rw [List.isChain_iff_getElem] at hrev
  have hk' : k + 1 < w.reverse.length := by simpa using hk
  have := hrev k hk'
  simp only [letterAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
    List.getElem?_eq_getElem (by omega : k < w.reverse.length), Option.getD_some]
  exact this

/-- **`e ≥ v`** (L593–594). The closed walk of a nonempty reduced word never immediately
reverses an edge, so its graph is not a tree. It uses at least as many distinct edges as it
visits distinct vertices. -/
theorem card_visited_le_card_usedEdges (σ : Bool → V → Option V) {w : List (Bool × Bool)}
    (hw : IsReducedWord w) (hne : w ≠ []) {x : ℕ → V} (hwalk : IsWalk σ w x)
    (hclosed : x w.length = x 0) :
    (visited w x).card ≤ (usedEdges w x).card :=
  card_image_le_card_edges σ w.length (List.length_pos_iff.2 hne) (letterAt w) x hwalk
    (letterAt_succ_ne_of_isReducedWord hw) hclosed

/-- The edge set `{(b, y) : σ b y ≠ none}` of a finite graph. -/
def edgeSet [Fintype V] (σ : Bool → V → Option V) : Finset (Bool × V) :=
  Finset.univ.filter fun p => (σ p.1 p.2).isSome

/-- Every edge used by a walk is an edge of the graph. -/
lemma usedEdges_subset_edgeSet [Fintype V] (σ : Bool → V → Option V) {w : List (Bool × Bool)}
    {x : ℕ → V} (hwalk : IsWalk σ w x) : usedEdges w x ⊆ edgeSet σ := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  have h := hwalk k (Finset.mem_range.1 hk)
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold GStep at h
  unfold stepEdge
  split_ifs at h ⊢ <;> simp [h]

/-- **`e ≥ v` for the graph of a return** (L593–594). If a closed walk of a nonempty reduced
word visits every vertex and uses every edge of a finite graph, then `v ≤ e`. -/
theorem card_vertices_le_card_edgeSet [Fintype V] (σ : Bool → V → Option V)
    {w : List (Bool × Bool)} (hw : IsReducedWord w) (hne : w ≠ []) {x : ℕ → V}
    (hwalk : IsWalk σ w x) (hclosed : x w.length = x 0)
    (hvert : ∀ y : V, y ∈ visited w x) (hedge : ∀ p ∈ edgeSet σ, p ∈ usedEdges w x) :
    Fintype.card V ≤ (edgeSet σ).card := by
  have h1 : visited w x = Finset.univ := Finset.eq_univ_of_forall hvert
  have h2 : usedEdges w x = edgeSet σ :=
    Finset.Subset.antisymm (usedEdges_subset_edgeSet σ hwalk) hedge
  have := card_visited_le_card_usedEdges σ hw hne hwalk hclosed
  rwa [h1, h2, Finset.card_univ] at this

omit [DecidableEq V] in
/-- **Finite joint orbit** (L592). If every vertex is the source of an edge of each label, then
`e = 2v`. -/
theorem card_edgeSet_of_total [Fintype V] (σ : Bool → V → Option V)
    (htot : ∀ b y, (σ b y).isSome) : (edgeSet σ).card = 2 * Fintype.card V := by
  have : edgeSet σ = Finset.univ := Finset.eq_univ_of_forall fun p => by
    simp [edgeSet, htot]
  rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]

/-- The configuration graph of a finite set `S` of positions under two maps `h b`. Its edges are
the equations `h b y = z` with `y, z ∈ S`. -/
def configGraph {X : Type*} [DecidableEq X] (S : Finset X) (h : Bool → X → X) :
    Bool → S → Option S :=
  fun b y => if hy : h b y ∈ S then some ⟨h b y, hy⟩ else none

/-- The configuration graph is a pair of partial injections when the maps are injective. -/
lemma configGraph_inj {X : Type*} [DecidableEq X] (S : Finset X) (h : Bool → X → X)
    (hinj : ∀ b, Function.Injective (h b)) (b : Bool) (y y' z : S)
    (hy : configGraph S h b y = some z) (hy' : configGraph S h b y' = some z) : y = y' := by
  unfold configGraph at hy hy'
  split_ifs at hy hy' with h1 h2
  simp only [Option.some.injEq] at hy hy'
  have := congrArg Subtype.val (hy.trans hy'.symm)
  exact Subtype.ext (hinj b this)

/-- **A finite joint orbit has `e = 2v`** (L592). If `S` is invariant under both maps, its
configuration graph has `2 |S|` edges. -/
theorem card_edgeSet_configGraph_of_invariant {X : Type*} [DecidableEq X] (S : Finset X)
    (h : Bool → X → X) (hS : ∀ b, ∀ y ∈ S, h b y ∈ S) :
    (edgeSet (configGraph S h)).card = 2 * S.card := by
  rw [card_edgeSet_of_total, Fintype.card_coe]
  intro b y
  simp [configGraph, hS b y y.2]

/-! ### Cancelling inverse initial and terminal steps (L596–597) -/

omit [DecidableEq V] in
lemma ne_letterInv_self (a : Bool × Bool) : a ≠ letterInv a := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp [letterInv]

omit [DecidableEq V] in
lemma gStep_letterInv {σ : Bool → V → Option V} {a : Bool × Bool} {y z : V} :
    GStep σ (letterInv a) y z ↔ GStep σ a z y := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp [GStep, letterInv]

omit [DecidableEq V] in
/-- For partial injections, a step is determined by its start and its letter. -/
lemma gStep_unique {σ : Bool → V → Option V}
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y')
    {a : Bool × Bool} {y z z' : V} (h : GStep σ a y z) (h' : GStep σ a y z') : z = z' := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp only [GStep, Bool.false_eq_true, ite_false, ite_true] at h h'
  · exact hinj b z z' y h h'
  · rw [h] at h'
    exact Option.some.inj h'

omit [DecidableEq V] in
/-- **Cancellation** (L596–598). Cancel inverse initial and terminal steps of a closed walk with
no immediate reversal for as long as possible. There is `c` with `2c < n` such that:
* the last `c` letters are the inverses of the first `c`, in reverse order;
* the walk returns along its first `c` steps: `x (n - i) = x i` for `i ≤ c`;
* the remaining closed walk from `x c` to `x (n - c)` (nonempty since `2c < n`) has no reversal
  across the junction of its last and first steps. -/
theorem exists_cancel (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0) :
    ∃ c, 2 * c < n ∧ (∀ i < c, a (n - 1 - i) = letterInv (a i)) ∧
      (∀ i ≤ c, x (n - i) = x i) ∧ a (n - 1 - c) ≠ letterInv (a c) := by
  classical
  have hP : ∃ c, n ≤ 2 * c + 1 ∨ a (n - 1 - c) ≠ letterInv (a c) := ⟨n, Or.inl (by omega)⟩
  have hlt : ∀ i < Nat.find hP, 2 * i + 1 < n ∧ a (n - 1 - i) = letterInv (a i) := by
    intro i hi
    have := Nat.find_min hP hi
    push Not at this
    exact this
  have h2c : 2 * Nat.find hP < n := by
    rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
    · omega
    · obtain ⟨h1, h2⟩ := hlt (Nat.find hP - 1) (by omega)
      by_contra hge
      apply hred (Nat.find hP - 1) (by omega)
      have : n - 1 - (Nat.find hP - 1) = Nat.find hP - 1 + 1 := by omega
      rw [this] at h2
      exact h2
  refine ⟨Nat.find hP, h2c, fun i hi => (hlt i hi).2, ?_, ?_⟩
  · intro i
    induction i with
    | zero => intro _; simpa using hclosed
    | succ i ih =>
      intro hi
      have h1 := hlt i (by omega)
      have hs1 := hstep i (by omega)
      have hs2 := hstep (n - 1 - i) (by omega)
      rw [h1.2, gStep_letterInv] at hs2
      have e1 : n - 1 - i + 1 = n - i := by omega
      rw [e1, ih (by omega)] at hs2
      have e2 : n - (i + 1) = n - 1 - i := by omega
      rw [e2]
      exact (gStep_unique hinj hs1 hs2).symm
  · rcases Nat.find_spec hP with h | h
    · have : n - 1 - Nat.find hP = Nat.find hP := by omega
      rw [this]
      exact ne_letterInv_self _
    · exact h

omit [DecidableEq V] in
/-- **Cancellation for a reduced word** (L596–598): `exists_cancel` for the closed walk of a
nonempty reduced word `w`. -/
theorem exists_cancel_of_isReducedWord (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') {w : List (Bool × Bool)}
    (hw : IsReducedWord w) (hne : w ≠ []) {x : ℕ → V} (hwalk : IsWalk σ w x)
    (hclosed : x w.length = x 0) :
    ∃ c, 2 * c < w.length ∧ (∀ i < c, letterAt w (w.length - 1 - i) = letterInv (letterAt w i)) ∧
      (∀ i ≤ c, x (w.length - i) = x i) ∧
      letterAt w (w.length - 1 - c) ≠ letterInv (letterAt w c) :=
  exists_cancel σ hinj w.length (List.length_pos_iff.2 hne) (letterAt w) x hwalk
    (letterAt_succ_ne_of_isReducedWord hw) hclosed

/-! ### Products along a walk -/

/-- The product `D (m + k - 1) * ⋯ * D m` of `k` consecutive factors, later factors on the left
(the order of the chain rule). -/
def stepProd {G : Type*} [Monoid G] (D : ℕ → G) (m : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => D (m + k) * stepProd D m k

omit [DecidableEq V] in
lemma stepProd_add {G : Type*} [Monoid G] (D : ℕ → G) (m k l : ℕ) :
    stepProd D m (k + l) = stepProd D (m + k) l * stepProd D m k := by
  induction l with
  | zero => simp [stepProd]
  | succ l ih =>
    rw [← add_assoc, stepProd, ih, stepProd, mul_assoc, add_assoc]

omit [DecidableEq V] in
/-- **Conjugation by the cancelled path.** If the last `c` factors are the inverses of the first
`c`, in reverse order, then the full product is the inner product conjugated by the product `P`
of the first `c` factors. -/
theorem stepProd_eq_conj {G : Type*} [Group G] (D : ℕ → G) (n c : ℕ) (hc : 2 * c ≤ n)
    (hinv : ∀ i < c, D (n - 1 - i) = (D i)⁻¹) :
    stepProd D 0 n = (stepProd D 0 c)⁻¹ * stepProd D c (n - 2 * c) * stepProd D 0 c := by
  have hend : ∀ j ≤ c, stepProd D (n - j) j = (stepProd D 0 j)⁻¹ := by
    intro j
    induction j with
    | zero => intro _; simp [stepProd]
    | succ j ih =>
      intro hj
      have e1 : n - (j + 1) = n - 1 - j := by omega
      have e2 : n - 1 - j + 1 = n - j := by omega
      have hsplit := stepProd_add D (n - 1 - j) 1 j
      rw [e2, ih (by omega)] at hsplit
      rw [e1, add_comm j 1, hsplit, add_comm 1 j]
      simp only [stepProd, add_zero, mul_one, zero_add]
      rw [hinv j (by omega), mul_inv_rev]
  have e : n = c + (n - 2 * c) + c := by omega
  conv_lhs => rw [e, stepProd_add, stepProd_add, zero_add,
    show c + (n - 2 * c) = n - c by omega, hend c le_rfl]
  simp only [zero_add, mul_assoc]

omit [DecidableEq V] in
/-- **Products along a cancelled walk.** Label each step by `L a y z` in a group, with inverse
letters labelled by inverses: `L (letterInv a) z y = (L a y z)⁻¹`. Along a closed walk with no
immediate reversal, after cancellation the product is a conjugate of the product along the
remaining cyclically reduced closed walk. This is the form used for the derivative
`D_x w = P⁻¹ · M · P`. -/
theorem exists_cancel_stepProd {G : Type*} [Group G] (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0) (L : Bool × Bool → V → V → G)
    (hL : ∀ a y z, L (letterInv a) z y = (L a y z)⁻¹) :
    ∃ c, 2 * c < n ∧ x (n - c) = x c ∧ a (n - 1 - c) ≠ letterInv (a c) ∧
      stepProd (fun k => L (a k) (x k) (x (k + 1))) 0 n =
        (stepProd (fun k => L (a k) (x k) (x (k + 1))) 0 c)⁻¹ *
          stepProd (fun k => L (a k) (x k) (x (k + 1))) c (n - 2 * c) *
          stepProd (fun k => L (a k) (x k) (x (k + 1))) 0 c := by
  obtain ⟨c, hc, hinv, hx, hcyc⟩ := exists_cancel σ hinj n hn a x hstep hred hclosed
  refine ⟨c, hc, hx c le_rfl, hcyc, stepProd_eq_conj _ n c hc.le fun i hi => ?_⟩
  have e : n - 1 - i + 1 = n - i := by omega
  rw [e, hinv i hi, hx i hi.le, show n - 1 - i = n - (i + 1) by omega, hx (i + 1) (by omega), hL]

omit [DecidableEq V] in
lemma stepProd_congr {G : Type*} [Monoid G] (D : ℕ → G) (m m' l : ℕ)
    (h : ∀ i < l, D (m' + i) = D (m + i)) : stepProd D m' l = stepProd D m l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [stepProd, stepProd, h l (by omega), ih fun i hi => h i (by omega)]

omit [DecidableEq V] in
/-- **Winding.** If the factors from `m` on are periodic with period `L`, the product over `k`
periods is the `k`-th power of the product `C` over one period. With the walk winding `k` times
around the cycle, this gives `M = C^k` in `exists_cancel_stepProd`. -/
theorem stepProd_mul_eq_pow {G : Type*} [Monoid G] (D : ℕ → G) (m L : ℕ)
    (hper : ∀ i, D (m + L + i) = D (m + i)) (k : ℕ) :
    stepProd D m (k * L) = stepProd D m L ^ k := by
  have hshift : ∀ j i, D (m + j * L + i) = D (m + i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro i
      rw [show m + (j + 1) * L + i = m + L + (j * L + i) by ring, hper, ← add_assoc, ih]
  induction k with
  | zero => simp [stepProd]
  | succ k ih =>
    rw [add_mul, one_mul, stepProd_add, ih, pow_succ',
      stepProd_congr D m (m + k * L) L fun i _ => hshift k i]

/-! ### Winding on a single cycle (L595, L598–599)

A *half-edge* is a pair `(edge, side)`, with `side = true` the source end. A step departs through
`outHalf` and arrives through `inHalf`. A reversal is exactly a departure through the half-edge of
arrival. -/

/-- The half-edge through which a step departs. -/
def outHalf (a : Bool × Bool) (y z : V) : (Bool × V) × Bool := (stepEdge a y z, a.2)

/-- The half-edge through which a step arrives. -/
def inHalf (a : Bool × Bool) (y z : V) : (Bool × V) × Bool := (stepEdge a y z, !a.2)

/-- The vertex at a half-edge (`none` if the edge does not exist). -/
def halfVert (σ : Bool → V → Option V) (h : (Bool × V) × Bool) : Option V :=
  if h.2 then some h.1.2 else σ h.1.1 h.1.2

omit [DecidableEq V] in
lemma halfVert_outHalf {σ : Bool → V → Option V} {a : Bool × Bool} {y z : V}
    (h : GStep σ a y z) : halfVert σ (outHalf a y z) = some y := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp_all [GStep, outHalf, halfVert, stepEdge]

omit [DecidableEq V] in
lemma halfVert_inHalf {σ : Bool → V → Option V} {a : Bool × Bool} {y z : V}
    (h : GStep σ a y z) : halfVert σ (inHalf a y z) = some z := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp_all [GStep, inHalf, halfVert, stepEdge]

omit [DecidableEq V] in
lemma stepEdge_fst (a : Bool × Bool) (y z : V) : (stepEdge a y z).1 = a.1 := by
  unfold stepEdge
  split_ifs <;> rfl

omit [DecidableEq V] in
/-- Without a reversal, the departure half-edge differs from the arrival half-edge. -/
lemma outHalf_ne_inHalf {a a' : Bool × Bool} {y z u : V} (hne : a' ≠ letterInv a) :
    outHalf a' z u ≠ inHalf a y z := by
  obtain ⟨b, s⟩ := a
  obtain ⟨b', s'⟩ := a'
  intro heq
  cases s <;> cases s' <;>
    simp_all [outHalf, inHalf, stepEdge, letterInv]

omit [DecidableEq V] in
/-- **Winding for a periodic walk.** Let a bi-infinite periodic walk (period `m ≥ 1`) never
reverse a step, even across the period. If its graph has at most as many edges as vertices, then
every vertex has exactly two half-edges, so each step determines the next. Hence the walk is
periodic with a period `L ≥ 1` dividing `m`, and it repeats `k = m / L ≥ 1` times.

The steps `0 ≤ j < L` of one minimal period use pairwise distinct edges, and every step uses one
of them. So one period runs once around the cycle. Two steps along the same edge in the same
direction would give a shorter period. Two steps along the same edge in opposite directions
would, by the determinism of the half-edges, run towards each other and force a reversal. -/
theorem exists_period_edges_of_card_le (σ : Bool → V → Option V) [DecidableEq V] (m : ℕ)
    (hm : 0 < m)
    (b : ℕ → Bool × Bool) (y : ℕ → V) (hb : Function.Periodic b m)
    (hy : Function.Periodic y m) (hstep : ∀ j, GStep σ (b j) (y j) (y (j + 1)))
    (hred : ∀ j, b (j + 1) ≠ letterInv (b j))
    (hev : ((Finset.range m).image fun j => stepEdge (b j) (y j) (y (j + 1))).card ≤
      ((Finset.range m).image y).card) :
    ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ m = k * L ∧ Function.Periodic b L ∧ Function.Periodic y L ∧
      (∀ i j, i < j → j < L →
        stepEdge (b i) (y i) (y (i + 1)) ≠ stepEdge (b j) (y j) (y (j + 1))) ∧
      (∀ j, ∃ i < L, stepEdge (b j) (y j) (y (j + 1)) = stepEdge (b i) (y i) (y (i + 1))) := by
  classical
  set S : ℕ → (Bool × V) × Bool := fun j => outHalf (b j) (y j) (y (j + 1)) with hSdef
  set I : ℕ → (Bool × V) × Bool := fun j => inHalf (b j) (y j) (y (j + 1)) with hIdef
  set E' := (Finset.range m).image fun j => stepEdge (b j) (y j) (y (j + 1)) with hE'
  set V' := (Finset.range m).image y with hV'
  set A := (Finset.range m).image S ∪ (Finset.range m).image I with hA
  have hSper : Function.Periodic S m := by
    intro j
    simp only [hSdef]
    rw [hb j, hy j, show j + m + 1 = j + 1 + m by omega, hy (j + 1)]
  have hIper : Function.Periodic I m := by
    intro j
    simp only [hIdef]
    rw [hb j, hy j, show j + m + 1 = j + 1 + m by omega, hy (j + 1)]
  have hSmem : ∀ j, S j ∈ A := by
    intro j
    rw [← hSper.map_mod_nat j]
    exact Finset.mem_union_left _
      (Finset.mem_image.2 ⟨j % m, Finset.mem_range.2 (Nat.mod_lt _ hm), rfl⟩)
  have hImem : ∀ j, I j ∈ A := by
    intro j
    rw [← hIper.map_mod_nat j]
    exact Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j % m, Finset.mem_range.2 (Nat.mod_lt _ hm), rfl⟩)
  have hymem : ∀ j, y j ∈ V' := by
    intro j
    rw [← hy.map_mod_nat j]
    exact Finset.mem_image.2 ⟨j % m, Finset.mem_range.2 (Nat.mod_lt _ hm), rfl⟩
  have hAcard : A.card ≤ 2 * E'.card := by
    have hsub : A ⊆ E' ×ˢ (Finset.univ : Finset Bool) := by
      intro h hh
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.1 hh with hh | hh <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hh
        <;> exact Finset.mem_image.2 ⟨j, hj, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
    omega
  -- the half-edges at a vertex
  set F : V → Finset ((Bool × V) × Bool) := fun z => A.filter fun h => halfVert σ h = some z
    with hF
  have hF2 : ∀ z ∈ V', 2 ≤ (F z).card := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    have e : y j = y (j + m - 1 + 1) := by
      rw [show j + m - 1 + 1 = j + m by omega, hy j]
    rw [e]
    have h1 : I (j + m - 1) ∈ F (y (j + m - 1 + 1)) :=
      Finset.mem_filter.2 ⟨hImem _, halfVert_inHalf (hstep _)⟩
    have h2 : S (j + m - 1 + 1) ∈ F (y (j + m - 1 + 1)) :=
      Finset.mem_filter.2 ⟨hSmem _, halfVert_outHalf (hstep _)⟩
    have hne : S (j + m - 1 + 1) ≠ I (j + m - 1) := outHalf_ne_inHalf (hred _)
    exact Finset.one_lt_card_iff.2 ⟨_, _, h1, h2, hne.symm⟩
  have hsum : ∑ z ∈ V', (F z).card ≤ A.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro h hh
      obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hh
      exact (Finset.mem_filter.1 hz).1
    · intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro h hh₁ hh₂
      have := (Finset.mem_filter.1 hh₁).2.symm.trans (Finset.mem_filter.1 hh₂).2
      exact hne (Option.some.inj this)
  have hle2 : ∀ z ∈ V', (F z).card ≤ 2 := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have : ∑ z ∈ V', 2 < ∑ z ∈ V', (F z).card :=
      Finset.sum_lt_sum hF2 ⟨z, hz, hlt⟩
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  -- determinism
  have hdet : ∀ i j, S i = S j → S (i + 1) = S (j + 1) := by
    intro i j hij
    have hIij : I i = I j := by
      simp only [hIdef, inHalf]
      simp only [hSdef, outHalf, Prod.mk.injEq] at hij
      rw [hij.1, hij.2]
    have hz : y (i + 1) = y (j + 1) := by
      have h1 := halfVert_inHalf (hstep i)
      have h2 := halfVert_inHalf (hstep j)
      change halfVert σ (I i) = _ at h1
      change halfVert σ (I j) = _ at h2
      rw [hIij, h2] at h1
      exact (Option.some.inj h1).symm
    have hmem : ∀ q ∈ ({I i, S (i + 1), S (j + 1)} : Finset _), q ∈ F (y (i + 1)) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hImem _, halfVert_inHalf (hstep _)⟩
      · exact Finset.mem_filter.2 ⟨hSmem _, halfVert_outHalf (hstep _)⟩
      · rw [hz]
        exact Finset.mem_filter.2 ⟨hSmem _, halfVert_outHalf (hstep _)⟩
    by_contra hne
    have hn1 : I i ≠ S (i + 1) := (outHalf_ne_inHalf (hred i)).symm
    have hn2 : I i ≠ S (j + 1) := by
      rw [hIij]
      exact (outHalf_ne_inHalf (hred j)).symm
    have h3 : 2 < (F (y (i + 1))).card :=
      Finset.two_lt_card_iff.2 ⟨_, _, _, hmem _ (by simp), hmem _ (by simp), hmem _ (by simp),
        hn1, hn2, hne⟩
    have := hle2 _ (hymem (i + 1))
    omega
  have hdet' : ∀ i j t, S i = S j → S (i + t) = S (j + t) := by
    intro i j t hij
    induction t with
    | zero => simpa using hij
    | succ t ih => exact hdet _ _ ih
  have hSby : ∀ i j, S i = S j → b i = b j ∧ y i = y j := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun h => h.1.1) hij
      have h2 := congrArg (fun h => h.2) hij
      simp only [hSdef, outHalf, stepEdge_fst] at h1 h2
      exact Prod.ext h1 h2
    · have h1 := halfVert_outHalf (hstep i)
      have h2 := halfVert_outHalf (hstep j)
      change halfVert σ (S i) = _ at h1
      change halfVert σ (S j) = _ at h2
      rw [hij, h2] at h1
      exact (Option.some.inj h1).symm
  -- the minimal period
  have hex : ∃ L, 0 < L ∧ S L = S 0 := ⟨m, hm, by simpa using hSper 0⟩
  set L := Nat.find hex with hL
  obtain ⟨hLpos, hLS⟩ := Nat.find_spec hex
  have hSL : Function.Periodic S L := by
    intro t
    have := hdet' L 0 t hLS
    rwa [zero_add, add_comm] at this
  have hmod : m % L = 0 := by
    by_contra hne
    have h1 : S (m % L) = S 0 := by
      rw [hSL.map_mod_nat m]
      simpa using hSper 0
    exact Nat.find_min hex (Nat.mod_lt m hLpos) ⟨Nat.pos_of_ne_zero hne, h1⟩
  have hLm : L ≤ m := Nat.find_min' hex ⟨hm, by simpa using hSper 0⟩
  -- two half-edges at each vertex
  have hSI : ∀ r, S r ≠ I r := by
    intro r h
    have := congrArg Prod.snd h
    simp [hSdef, hIdef, outHalf, inHalf] at this
  have hflip : ∀ p q, S p = I q → I p = S q := by
    intro p q h
    simp only [hSdef, hIdef, outHalf, inHalf, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2, Bool.not_not]⟩
  have huniq : ∀ z ∈ V', ∀ h0 h1 h2, h0 ∈ F z → h1 ∈ F z → h2 ∈ F z → h1 ≠ h0 → h2 ≠ h0 →
      h1 = h2 := by
    intro z hz h0 h1 h2 m0 m1 m2 n1 n2
    by_contra hne
    have h3 : 2 < (F z).card :=
      Finset.two_lt_card_iff.2 ⟨h0, h1, h2, m0, m1, m2, n1.symm, n2.symm, hne⟩
    have := hle2 z hz
    omega
  have hSF : ∀ j, S j ∈ F (y j) := fun j =>
    Finset.mem_filter.2 ⟨hSmem j, halfVert_outHalf (hstep j)⟩
  have hIF : ∀ j, I j ∈ F (y (j + 1)) := fun j =>
    Finset.mem_filter.2 ⟨hImem j, halfVert_inHalf (hstep j)⟩
  have hvert : ∀ h z z', h ∈ F z → h ∈ F z' → z = z' := fun h z z' h1 h2 =>
    Option.some.inj ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  -- no edge is traversed in both directions
  have hnoopp : ∀ i j, j ≤ m → I j = S i → False := by
    intro i j hj hij
    have Q : ∀ t, t ≤ i + m → I (j + t) = S (i + m - t) := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [add_zero, Nat.sub_zero, hSper i]
        exact hij
      | succ t ih =>
        intro ht
        have h0 := ih (by omega)
        have hz : y (j + t + 1) = y (i + m - t) :=
          hvert _ _ _ (hIF (j + t)) (by rw [h0]; exact hSF _)
        have hmemI : I (i + m - t - 1) ∈ F (y (j + t + 1)) := by
          rw [hz]
          have := hIF (i + m - t - 1)
          rwa [show i + m - t - 1 + 1 = i + m - t by omega] at this
        have hS1 : S (j + t + 1) ≠ I (j + t) := outHalf_ne_inHalf (hred _)
        have hI1 : I (i + m - t - 1) ≠ I (j + t) := by
          rw [h0]
          have : S (i + m - t - 1 + 1) ≠ I (i + m - t - 1) := outHalf_ne_inHalf (hred _)
          rw [show i + m - t - 1 + 1 = i + m - t by omega] at this
          exact this.symm
        have := huniq _ (hymem _) _ _ _ (hIF (j + t)) (hSF (j + t + 1)) hmemI hS1 hI1
        rw [show j + (t + 1) = j + t + 1 by ring, show i + m - (t + 1) = i + m - t - 1 by omega]
        exact hflip _ _ this
    obtain ⟨t, ht⟩ | ⟨t, ht⟩ := Nat.even_or_odd (i + m - j)
    · have := Q t (by omega)
      rw [show i + m - t = j + t by omega] at this
      exact hSI _ this.symm
    · have := Q t (by omega)
      rw [show i + m - t = j + t + 1 by omega] at this
      exact (outHalf_ne_inHalf (hred (j + t)) : S (j + t + 1) ≠ I (j + t)) this.symm
  have hdist : ∀ i j, i < j → j < L →
      stepEdge (b i) (y i) (y (i + 1)) ≠ stepEdge (b j) (y j) (y (j + 1)) := by
    intro i j hij hjL heq
    by_cases hs : (b i).2 = (b j).2
    · have hSij : S i = S j := by
        simp only [hSdef, outHalf, Prod.mk.injEq]
        exact ⟨heq, hs⟩
      have := hdet' i j (m - i) hSij
      rw [show i + (m - i) = m by omega, show j + (m - i) = j - i + m by omega,
        hSper (j - i)] at this
      have hm' : S m = S 0 := by simpa using hSper 0
      exact Nat.find_min hex (show j - i < L by omega) ⟨by omega, this.symm.trans hm'⟩
    · apply hnoopp i j (by omega)
      simp only [hSdef, hIdef, outHalf, inHalf, Prod.mk.injEq]
      refine ⟨heq.symm, ?_⟩
      revert hs
      cases (b i).2 <;> cases (b j).2 <;> simp
  have hcover : ∀ j, ∃ i < L,
      stepEdge (b j) (y j) (y (j + 1)) = stepEdge (b i) (y i) (y (i + 1)) := by
    intro j
    refine ⟨j % L, Nat.mod_lt j hLpos, ?_⟩
    have := congrArg Prod.fst (hSL.map_mod_nat j)
    exact this.symm
  refine ⟨L, m / L, hLpos, Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)) hLpos,
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm, fun t => (hSby _ _ (hSL t)).1,
    fun t => (hSby _ _ (hSL t)).2, hdist, hcover⟩

omit [DecidableEq V] in
/-- **Winding for a periodic walk**, without the statement on edges
(`exists_period_edges_of_card_le`). -/
theorem exists_period_of_card_le (σ : Bool → V → Option V) [DecidableEq V] (m : ℕ) (hm : 0 < m)
    (b : ℕ → Bool × Bool) (y : ℕ → V) (hb : Function.Periodic b m)
    (hy : Function.Periodic y m) (hstep : ∀ j, GStep σ (b j) (y j) (y (j + 1)))
    (hred : ∀ j, b (j + 1) ≠ letterInv (b j))
    (hev : ((Finset.range m).image fun j => stepEdge (b j) (y j) (y (j + 1))).card ≤
      ((Finset.range m).image y).card) :
    ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ m = k * L ∧ Function.Periodic b L ∧ Function.Periodic y L := by
  obtain ⟨L, k, h1, h2, h3, h4, h5, -, -⟩ :=
    exists_period_edges_of_card_le σ m hm b y hb hy hstep hred hev
  exact ⟨L, k, h1, h2, h3, h4, h5⟩

omit [DecidableEq V] in
/-- **The cancelled path adds at least as many edges as vertices** (L595). Let a closed walk
satisfy the conclusions of `exists_cancel` for `c`. If the whole walk uses at most as many edges
as vertices, so does the inner closed walk from `x c` to `x (n - c)`. Each vertex of the cancelled
path outside the inner walk is entered, walking back from `x c`, through its own edge, which is
not an edge of the inner walk. -/
theorem card_inner_le [DecidableEq V] (σ : Bool → V → Option V) (n c : ℕ) (h2c : 2 * c < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hx : ∀ i ≤ c, x (n - i) = x i)
    (hev : ((Finset.range n).image fun k => stepEdge (a k) (x k) (x (k + 1))).card ≤
      ((Finset.range (n + 1)).image x).card) :
    ((Finset.range (n - 2 * c)).image fun j => stepEdge (a (c + j)) (x (c + j))
        (x (c + j + 1))).card ≤
      ((Finset.range (n - 2 * c)).image fun j => x (c + j)).card := by
  classical
  set E : ℕ → Bool × V := fun k => stepEdge (a k) (x k) (x (k + 1)) with hE
  set m := n - 2 * c with hm
  set E' := (Finset.range m).image fun j => E (c + j) with hE'
  set V' := (Finset.range m).image fun j => x (c + j) with hV'
  set Vo := ((Finset.range (c + 1)).image x) \ V' with hVo
  have hxc : x (c + m) = x c := by
    rw [show c + m = n - c by omega]
    exact hx c le_rfl
  have hxV' : ∀ j ≤ m, x (c + j) ∈ V' := by
    intro j hj
    rcases Nat.lt_or_ge j m with h | h
    · exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 h, rfl⟩
    · rw [show j = m by omega, hxc]
      exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  -- the last visit to a vertex of the cancelled path
  have hexi : ∀ u ∈ Vo, ∃ i ≤ c, x i = u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hu).1
    exact ⟨i, by have := Finset.mem_range.1 hi; omega, rfl⟩
  let last : V → ℕ := fun u =>
    if h : ∃ i ≤ c, x i = u then Nat.findGreatest (fun i => x i = u) c else 0
  have hlast : ∀ u ∈ Vo, last u < c ∧ x (last u) = u ∧ ∀ i ≤ c, x i = u → i ≤ last u := by
    intro u hu
    have hex := hexi u hu
    simp only [last, hex, ↓reduceDIte]
    obtain ⟨i, hic, hiu⟩ := hex
    have hspec : x (Nat.findGreatest (fun i => x i = u) c) = u :=
      Nat.findGreatest_spec (P := fun i => x i = u) hic hiu
    refine ⟨?_, hspec, fun i hi hiu => Nat.le_findGreatest hi hiu⟩
    have hle : Nat.findGreatest (fun i => x i = u) c ≤ c := Nat.findGreatest_le c
    rcases Nat.lt_or_ge (Nat.findGreatest (fun i => x i = u) c) c with h | h
    · exact h
    · exfalso
      have : Nat.findGreatest (fun i => x i = u) c = c := by omega
      rw [this] at hspec
      have := (Finset.mem_sdiff.1 hu).2
      exact this (hspec ▸ hxV' 0 (Nat.zero_le _))
  have hinj : Set.InjOn (fun u => E (last u)) Vo := by
    intro u hu w hw heq
    simp only at heq
    obtain ⟨hu1, hu2, hu3⟩ := hlast u hu
    obtain ⟨hw1, hw2, hw3⟩ := hlast w hw
    by_contra hne
    have key : ∀ u w, u ∈ Vo → w ∈ Vo → last u < last w → E (last u) = E (last w) → False := by
      intro u w hu hw hlt heq
      obtain ⟨hu1, hu2, hu3⟩ := hlast u hu
      obtain ⟨hw1, hw2, hw3⟩ := hlast w hw
      have hends := (ends_of_stepEdge_eq (hstep (last w) (by omega))
        (hstep (last u) (by omega)) heq).1
      rcases hends with h | h
      · have := hu3 (last w) hw1.le (by rw [← h, hu2])
        omega
      · have := hu3 (last w + 1) hw1 (by rw [← h, hu2])
        omega
    have hne' : last u ≠ last w := fun h => hne (by rw [← hu2, ← hw2, h])
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact key u w hu hw h heq
    · exact key w u hw hu h heq.symm
  have hdisj : Disjoint E' (Vo.image fun u => E (last u)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨u, hu, hEu⟩ := Finset.mem_image.1 hp'
    obtain ⟨hu1, hu2, -⟩ := hlast u hu
    have hj' := Finset.mem_range.1 hj
    have hends := (ends_of_stepEdge_eq (hstep (c + j) (by omega)) (hstep (last u) (by omega))
      hEu).1
    have : u ∈ V' := by
      rw [← hu2]
      rcases hends with h | h
      · rw [h]; exact hxV' j hj'.le
      · rw [h]; exact hxV' (j + 1) (by omega)
    exact (Finset.mem_sdiff.1 hu).2 this
  have hsubE : E' ∪ Vo.image (fun u => E (last u)) ⊆ (Finset.range n).image E := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨c + j, Finset.mem_range.2 (by
        have := Finset.mem_range.1 hj; omega), rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨last u, Finset.mem_range.2 (by
        have := (hlast u hu).1; omega), rfl⟩
  have hsubV : (Finset.range (n + 1)).image x ⊆ V' ∪ Vo := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    have hk' := Finset.mem_range.1 hk
    by_cases hV : x k ∈ V'
    · exact Finset.mem_union_left _ hV
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, hV⟩)
      rcases Nat.lt_or_ge k (c + 1) with h | h
      · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 h, rfl⟩
      · rcases Nat.lt_or_ge k (c + m) with h' | h'
        · exact absurd (hxV' (k - c) (by omega)) (by rw [show c + (k - c) = k by omega]; exact hV)
        · refine Finset.mem_image.2 ⟨n - k, Finset.mem_range.2 (by omega), ?_⟩
          have := hx (n - k) (by omega)
          rw [show n - (n - k) = k by omega] at this
          exact this.symm
  have h1 := Finset.card_le_card hsubE
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at h1
  have h2 := (Finset.card_le_card hsubV).trans (Finset.card_union_le _ _)
  omega

omit [DecidableEq V] in
lemma letterInv_letterInv (a : Bool × Bool) : letterInv (letterInv a) = a := by
  obtain ⟨b, s⟩ := a
  simp [letterInv]

omit [DecidableEq V] in
/-- **Winding after cancellation** (L595–599). Let a closed walk of positive length `n` with no
immediate reversal use at most as many distinct edges as it visits distinct vertices (`e = v`,
given `e ≥ v`). Cancel the inverse initial and terminal steps as in `exists_cancel`. The remaining
closed walk, of length `n − 2c`, is periodic with a period `L ≥ 1` in its letters and its vertices,
and `n − 2c = k L` with `k ≥ 1`.

The steps `c ≤ c + j < c + L` of one minimal period use pairwise distinct edges, and every step
of the remaining walk uses one of them. So the product `C` over one period contains each cycle
edge exactly once. -/
theorem exists_cancel_winding_edges [DecidableEq V] (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0)
    (hev : ((Finset.range n).image fun k => stepEdge (a k) (x k) (x (k + 1))).card ≤
      ((Finset.range (n + 1)).image x).card) :
    ∃ c L k, 2 * c < n ∧ (∀ i < c, a (n - 1 - i) = letterInv (a i)) ∧
      (∀ i ≤ c, x (n - i) = x i) ∧ 0 < L ∧ 0 < k ∧ n - 2 * c = k * L ∧
      (∀ i, L + i < n - 2 * c → a (c + L + i) = a (c + i)) ∧
      (∀ i, L + i ≤ n - 2 * c → x (c + L + i) = x (c + i)) ∧
      (∀ i j, i < j → j < L →
        stepEdge (a (c + i)) (x (c + i)) (x (c + i + 1)) ≠
          stepEdge (a (c + j)) (x (c + j)) (x (c + j + 1))) ∧
      (∀ j < n - 2 * c, ∃ i < L,
        stepEdge (a (c + j)) (x (c + j)) (x (c + j + 1)) =
          stepEdge (a (c + i)) (x (c + i)) (x (c + i + 1))) := by
  classical
  obtain ⟨c, h2c, hinv, hx, hcyc⟩ := exists_cancel σ hinj n hn a x hstep hred hclosed
  set m := n - 2 * c with hm
  have hm0 : 0 < m := by omega
  set b : ℕ → Bool × Bool := fun j => a (c + j % m) with hbdef
  set y : ℕ → V := fun j => x (c + j % m) with hydef
  have hb : Function.Periodic b m := fun j => by simp [hbdef]
  have hy : Function.Periodic y m := fun j => by simp [hydef]
  have hxc : x (c + m) = x c := by
    rw [show c + m = n - c by omega]
    exact hx c le_rfl
  have hyx : ∀ j ≤ m, y j = x (c + j) := by
    intro j hj
    rcases Nat.lt_or_ge j m with h | h
    · simp [hydef, Nat.mod_eq_of_lt h]
    · rw [show j = m by omega, hxc]
      simp [hydef]
  have hbx : ∀ j < m, b j = a (c + j) := fun j hj => by simp [hbdef, Nat.mod_eq_of_lt hj]
  have hmod1 : ∀ j, y (j + 1) = y (j % m + 1) ∧ b (j + 1) = b (j % m + 1) := by
    intro j
    have e : j + 1 = j % m + 1 + j / m * m := by
      have := Nat.mod_add_div j m
      rw [mul_comm] at this
      omega
    rw [e]
    exact ⟨by simpa using (hy.nat_mul (j / m)) (j % m + 1),
      by simpa using (hb.nat_mul (j / m)) (j % m + 1)⟩
  have hstep' : ∀ j, GStep σ (b j) (y j) (y (j + 1)) := by
    intro j
    obtain ⟨h1, -⟩ := hmod1 j
    have hr := Nat.mod_lt j hm0
    rw [h1, ← hb.map_mod_nat j, ← hy.map_mod_nat j, hbx _ hr, hyx _ hr.le, hyx _ (by omega),
      ← add_assoc]
    exact hstep _ (by omega)
  have hred' : ∀ j, b (j + 1) ≠ letterInv (b j) := by
    intro j
    obtain ⟨-, h1⟩ := hmod1 j
    have hr := Nat.mod_lt j hm0
    rw [h1, ← hb.map_mod_nat j]
    rcases Nat.lt_or_ge (j % m + 1) m with h | h
    · rw [hbx _ h, hbx _ hr, ← add_assoc]
      exact hred _ (by omega)
    · have e : j % m + 1 = m := by omega
      rw [e, show b m = b 0 by simpa using hb 0, hbx 0 hm0, hbx _ hr,
        show c + j % m = n - 1 - c by omega, add_zero]
      intro h'
      apply hcyc
      rw [h', letterInv_letterInv]
  have hE : ((Finset.range m).image fun j => stepEdge (b j) (y j) (y (j + 1))) =
      (Finset.range m).image fun j => stepEdge (a (c + j)) (x (c + j)) (x (c + j + 1)) := by
    apply Finset.image_congr
    intro j hj
    have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    simp only
    rw [hbx j this, hyx j this.le, hyx (j + 1) this, ← add_assoc]
  have hV : (Finset.range m).image y = (Finset.range m).image fun j => x (c + j) := by
    apply Finset.image_congr
    intro j hj
    exact hyx j (Finset.mem_range.1 (Finset.mem_coe.1 hj)).le
  have hin := card_inner_le σ n c h2c a x hstep hx hev
  obtain ⟨L, k, hL, hk, hmk, hbL, hyL, hdist, hcover⟩ := exists_period_edges_of_card_le σ m
    hm0 b y hb hy hstep' hred' (by rw [hE, hV]; exact hin)
  have hLm : L ≤ m := by
    rw [hmk]
    exact Nat.le_mul_of_pos_left L hk
  have hEbx : ∀ j < m, stepEdge (b j) (y j) (y (j + 1)) =
      stepEdge (a (c + j)) (x (c + j)) (x (c + j + 1)) := by
    intro j hj
    rw [hbx j hj, hyx j hj.le, hyx (j + 1) hj, ← add_assoc]
  refine ⟨c, L, k, h2c, hinv, hx, hL, hk, hmk, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hbx (L + i) hi
    have h2 := hbx i (by omega)
    rw [add_assoc, ← h1, ← h2, show L + i = i + L from add_comm _ _]
    exact hbL i
  · intro i hi
    have h1 := hyx (L + i) hi
    have h2 := hyx i (by omega)
    rw [add_assoc, ← h1, ← h2, show L + i = i + L from add_comm _ _]
    exact hyL i
  · intro i j hij hjL
    rw [← hEbx i (by omega), ← hEbx j (by omega)]
    exact hdist i j hij hjL
  · intro j hj
    obtain ⟨i, hi, he⟩ := hcover j
    refine ⟨i, hi, ?_⟩
    rw [← hEbx j hj, ← hEbx i (by omega)]
    exact he

omit [DecidableEq V] in
/-- **Winding after cancellation** (L595–599), without the statement on edges
(`exists_cancel_winding_edges`). -/
theorem exists_cancel_winding [DecidableEq V] (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0)
    (hev : ((Finset.range n).image fun k => stepEdge (a k) (x k) (x (k + 1))).card ≤
      ((Finset.range (n + 1)).image x).card) :
    ∃ c L k, 2 * c < n ∧ (∀ i < c, a (n - 1 - i) = letterInv (a i)) ∧
      (∀ i ≤ c, x (n - i) = x i) ∧ 0 < L ∧ 0 < k ∧ n - 2 * c = k * L ∧
      (∀ i, L + i < n - 2 * c → a (c + L + i) = a (c + i)) ∧
      (∀ i, L + i ≤ n - 2 * c → x (c + L + i) = x (c + i)) := by
  obtain ⟨c, L, k, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ :=
    exists_cancel_winding_edges σ hinj n hn a x hstep hred hclosed hev
  exact ⟨c, L, k, h1, h2, h3, h4, h5, h6, h7, h8⟩

omit [DecidableEq V] in
/-- `stepProd_mul_eq_pow` with periodicity required only inside the `k` periods. -/
theorem stepProd_mul_eq_pow_of_lt {G : Type*} [Monoid G] (D : ℕ → G) (m L k : ℕ)
    (hper : ∀ i, L + i < k * L → D (m + L + i) = D (m + i)) :
    stepProd D m (k * L) = stepProd D m L ^ k := by
  have hshift : ∀ j i, j * L + i < k * L → D (m + j * L + i) = D (m + i) := by
    intro j
    induction j with
    | zero => intro i _; simp
    | succ j ih =>
      intro i hi
      rw [add_mul, one_mul] at hi
      rw [show m + (j + 1) * L + i = m + L + (j * L + i) by ring, hper _ (by omega),
        ← add_assoc, ih _ (by omega)]
  have main : ∀ k', k' ≤ k → stepProd D m (k' * L) = stepProd D m L ^ k' := by
    intro k'
    induction k' with
    | zero => intro _; simp [stepProd]
    | succ k' ih =>
      intro hk'
      have hkL := Nat.mul_le_mul_right L hk'
      rw [add_mul, one_mul] at hkL
      have hC : stepProd D (m + k' * L) L = stepProd D m L :=
        stepProd_congr D m (m + k' * L) L fun i hi => hshift k' i (by omega)
      rw [add_mul, one_mul, stepProd_add, ih (by omega), pow_succ', hC]
  exact main k le_rfl

omit [DecidableEq V] in
/-- **The derivative of a return with `e = v`** (L600–601). For a group-valued step labelling with
inverse letters labelled by inverses, the product along the walk is `P⁻¹ · C ^ k · P` with
`k ≥ 1`. Here `P` is the product along the cancelled path and `C` the product along one period of
the remaining closed walk. -/
theorem exists_cancel_winding_stepProd {G : Type*} [Group G] [DecidableEq V]
    (σ : Bool → V → Option V)
    (hinj : ∀ b y y' z, σ b y = some z → σ b y' = some z → y = y') (n : ℕ) (hn : 0 < n)
    (a : ℕ → Bool × Bool) (x : ℕ → V)
    (hstep : ∀ k < n, GStep σ (a k) (x k) (x (k + 1)))
    (hred : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k))
    (hclosed : x n = x 0)
    (hev : ((Finset.range n).image fun k => stepEdge (a k) (x k) (x (k + 1))).card ≤
      ((Finset.range (n + 1)).image x).card)
    (Lab : Bool × Bool → V → V → G) (hLab : ∀ a y z, Lab (letterInv a) z y = (Lab a y z)⁻¹) :
    ∃ c L k, 2 * c < n ∧ 0 < L ∧ 0 < k ∧ n - 2 * c = k * L ∧
      stepProd (fun j => Lab (a j) (x j) (x (j + 1))) 0 n =
        (stepProd (fun j => Lab (a j) (x j) (x (j + 1))) 0 c)⁻¹ *
          stepProd (fun j => Lab (a j) (x j) (x (j + 1))) c L ^ k *
          stepProd (fun j => Lab (a j) (x j) (x (j + 1))) 0 c := by
  obtain ⟨c, L, k, hc, hinv, hx, hL, hk, hmk, ha, hxL⟩ :=
    exists_cancel_winding σ hinj n hn a x hstep hred hclosed hev
  refine ⟨c, L, k, hc, hL, hk, hmk, ?_⟩
  rw [stepProd_eq_conj _ n c hc.le fun i hi => ?_, hmk]
  · rw [stepProd_mul_eq_pow_of_lt]
    intro i hi
    rw [← hmk] at hi
    rw [ha i hi, hxL i hi.le, show c + L + i + 1 = c + L + (i + 1) by ring, hxL (i + 1) (by omega),
      add_assoc]
  · have e : n - 1 - i + 1 = n - i := by omega
    rw [e, hinv i hi, hx i hi.le, show n - 1 - i = n - (i + 1) by omega, hx (i + 1) (by omega),
      hLab]

end OrbitGraph

end TorusEoA

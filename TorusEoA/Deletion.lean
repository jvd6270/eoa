import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Comparison by deletion (`lem:delete`)

Port of the coauthor's `SurfaceHyperbolicity/Comparison.lean` and
`SurfaceHyperbolicity/Probability.lean` (Lean 4.19) to the present Mathlib.

This is the abstract content of `lem:delete` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (§`s:deletion`,
L503–525), split into a pointwise part and an integration part.

## Pointwise part (the first two paragraphs of the lemma, and the first three sentences of its
proof)

* A `Step X T` is one map applied along a path: a base map `x ↦ base x` together with its
  derivative `tangent x : T x → T (base x)`. The tangent type may depend on the point.
* A `Jet X T B` is the pair (current endpoint, accumulated derivative from the fixed source
  tangent space `B` to the endpoint); `Step.act` is the chain rule.
* A path is a `Marked X T`, the list of its steps in chronological order. The Boolean is `true`
  for steps retained in the comparison: the frozen factors (making up the fixed conservative
  `U_i`, `V_i` of `eq:del`) and the designated occurrence of a chosen factor `K_i^{±1}`.
  It is `false` for the other uses of chosen factors, which the proof deletes.
* `run j path` is the actual value and derivative; `compareRun j path` is the comparison
  obtained by deleting the `false` steps.
* `Safe j path` is the hypothesis of the lemma on the event `A`: every deleted occurrence acts
  as the identity, value and derivative, at its *actual* input (computed along the actual
  run, not the comparison run).
* `delete_eq` is "induction through the finitely many deleted uses preserves the values and
  derivatives", and `isolated_occurrence` with `compare_split` is the conclusion that the
  designated path has the same value and derivative as `V_i K_i^{±1} U_i` (`eq:del`) with
  `U_i = compareRun · a`, `V_i = compareRun · b` depending only on frozen steps.
* `delete_eq_filter` / `delete_eq_kept` are the multi-occurrence form: a path may contain
  several designated occurrences and arbitrary undesignated ones; if every undesignated one
  is `Safe`, the run equals the run of the kept steps alone. `delete_eq_family` applies this
  simultaneously to a finite list of paths.

## Integration part (the last paragraph of the lemma and the end of its proof)

`product_comparison`: given the frozen variables, the unfrozen coefficients `z i` of the
chosen factors are independent with laws `μ i`. On the event `A` each `z i` lies in the
`good i` region (the affine region, input within `2s` of the centre) and the joint terminal
data `J z` equals the comparison `fun i ↦ f i (z i)`, i.e. the pointwise identity
`1_A 1_T ≤ 1_{T'}`. Then the probability of `A` and the test `T` is at most the mass of `T`
under the product of the push-forwards of the restricted (not renormalized) laws. Paths
without a designated factor have fixed jets and are absorbed into the test by taking a section.
-/

open Set MeasureTheory

namespace TorusEoA.Deletion

universe u v w

/-- One step of a path: a map on the base and its derivative. -/
structure Step (X : Type u) (T : X → Type v) where
  base : X → X
  tangent : (x : X) → T x → T (base x)

/-- With `B` the fixed source tangent space, the second component is the
accumulated derivative, regarded as a function. -/
abbrev Jet (X : Type u) (T : X → Type v) (B : Type w) := Σ x : X, B → T x

variable {X : Type u} {T : X → Type v} {B : Type w}

/-- The chain rule: apply a step to a jet. -/
def Step.act (s : Step X T) (j : Jet X T B) : Jet X T B :=
  ⟨s.base j.1, s.tangent j.1 ∘ j.2⟩

/-- Composition of steps, `a` after `b`. -/
def Step.comp (a b : Step X T) : Step X T :=
  ⟨a.base ∘ b.base, fun x => a.tangent (b.base x) ∘ b.tangent x⟩

theorem comp_act (a b : Step X T) (j : Jet X T B) :
    (a.comp b).act j = a.act (b.act j) := rfl

/-- The identity step. -/
def Step.one : Step X T := ⟨id, fun _ => id⟩

@[simp] theorem one_act (j : Jet X T B) : (Step.one : Step X T).act j = j := by
  cases j; rfl

/-- Chronological order. The Boolean marks an occurrence to retain. -/
abbrev Marked (X : Type u) (T : X → Type v) := List (Bool × Step X T)

/-- The actual run: every step is applied. -/
def run (j : Jet X T B) : Marked X T → Jet X T B
  | [] => j
  | (_, s) :: rest => run (s.act j) rest

/-- The comparison run: only the retained steps are applied. -/
def compareRun (j : Jet X T B) : Marked X T → Jet X T B
  | [] => j
  | (keep, s) :: rest => compareRun (if keep then s.act j else j) rest

/-- Each omission is checked on the actual orbit, including its derivative. -/
def Safe (j : Jet X T B) : Marked X T → Prop
  | [] => True
  | (keep, s) :: rest =>
    (keep = false → s.act j = j) ∧ Safe (s.act j) rest

/-- Deleting safe occurrences does not change the value or the derivative. -/
theorem delete_eq (j : Jet X T B) (path : Marked X T) (h : Safe j path) :
    run j path = compareRun j path := by
  induction path generalizing j with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨k, s⟩ := item
    obtain ⟨hs, hr⟩ := h
    cases k
    · simpa [run, compareRun, hs rfl] using ih (s.act j) hr
    · exact ih (s.act j) hr

theorem run_append (j : Jet X T B) (a b : Marked X T) :
    run j (a ++ b) = run (run j a) b := by
  induction a generalizing j with
  | nil => rfl
  | cons item rest ih => exact ih (item.2.act j)

/-- The surviving factor really occurs between the frozen prefix and suffix. -/
theorem compare_split (j : Jet X T B) (a b : Marked X T) (k : Step X T) :
    compareRun j (a ++ (true, k) :: b) =
      compareRun (k.act (compareRun j a)) b := by
  induction a generalizing j with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨keep, s⟩ := item
    exact ih (if keep then s.act j else j)

/-- `eq:del` for one designated occurrence `k` with frozen prefix `a` and suffix `b`. -/
theorem isolated_occurrence (j : Jet X T B) (a b : Marked X T) (k : Step X T)
    (h : Safe j (a ++ (true, k) :: b)) :
    run j (a ++ (true, k) :: b) =
      compareRun (k.act (compareRun j a)) b :=
  (delete_eq _ _ h).trans (compare_split _ _ _ _)

/-! ### Several designated occurrences -/

theorem compareRun_append (j : Jet X T B) (a b : Marked X T) :
    compareRun j (a ++ b) = compareRun (compareRun j a) b := by
  induction a generalizing j with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨keep, s⟩ := item
    exact ih (if keep then s.act j else j)

/-- The comparison run is the actual run of the retained steps alone. -/
theorem compareRun_eq_run_filter (j : Jet X T B) (path : Marked X T) :
    compareRun j path = run j (path.filter (·.1)) := by
  induction path generalizing j with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨keep, s⟩ := item
    cases keep
    · simpa [compareRun] using ih j
    · simpa [compareRun, run] using ih (s.act j)

/-- The run of a list of steps, all applied. -/
theorem run_map_true (j : Jet X T B) (ks : List (Step X T)) :
    run j (ks.map ((true, ·))) = ks.foldl (fun j s => s.act j) j := by
  induction ks generalizing j with
  | nil => rfl
  | cons k rest ih => exact ih (k.act j)

/-- Multi-occurrence deletion: if every undesignated occurrence is safe, the run equals the
run of the designated (retained) occurrences alone. -/
theorem delete_eq_filter (j : Jet X T B) (path : Marked X T) (h : Safe j path) :
    run j path = run j (path.filter (·.1)) :=
  (delete_eq j path h).trans (compareRun_eq_run_filter j path)

/-- Multi-occurrence deletion with the retained steps `ks` listed in chronological order:
the run is `ks` applied successively to `j`. -/
theorem delete_eq_kept (j : Jet X T B) (path : Marked X T) (ks : List (Step X T))
    (hks : (path.filter (·.1)).map Prod.snd = ks) (h : Safe j path) :
    run j path = ks.foldl (fun j s => s.act j) j := by
  rw [delete_eq_filter j path h, ← hks, ← run_map_true, List.map_map]
  congr 1
  conv_lhs => rw [← List.map_id (path.filter (·.1))]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨keep, s⟩ := p
  cases keep
  · simp at hp
  · rfl

/-- A segment with no retained step is deleted entirely in the comparison. -/
theorem compareRun_of_forall_false (j : Jet X T B) (a : Marked X T)
    (ha : ∀ p ∈ a, p.1 = false) : compareRun j a = j := by
  rw [compareRun_eq_run_filter, List.filter_eq_nil_iff.2 (by simpa using ha)]
  rfl

/-- Deletion applied simultaneously to a family of paths (the finite list of words and
starts in `lem:delete`), each with its own initial jet. -/
theorem delete_eq_family {ι : Type*} (j : ι → Jet X T B) (path : ι → Marked X T)
    (h : ∀ i, Safe (j i) (path i)) :
    (fun i => run (j i) (path i)) = fun i => compareRun (j i) (path i) :=
  funext fun i => delete_eq (j i) (path i) (h i)

/-! ### Integration on a product measure -/

/-- The integration step of `lem:delete` (equation (4.4a) of the coauthor's surface notes)
on a slice with the exterior coefficients fixed. The
good event may depend on all coordinates. Distant undesignated paths have
fixed jets and can be absorbed in the test by taking a section. -/
theorem product_comparison {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (good : ∀ i, Set (X i))
    (f : ∀ i, X i → Y i) (hf : ∀ i, Measurable (f i))
    (J : (∀ i, X i) → (∀ i, Y i)) (A : Set (∀ i, X i)) (T : Set (∀ i, Y i))
    (hA : ∀ z ∈ A, (∀ i, z i ∈ good i) ∧ J z = fun i => f i (z i))
    (hT : MeasurableSet T) :
    Measure.pi μ (A ∩ J ⁻¹' T) ≤
      Measure.pi (fun i => ((μ i).restrict (good i)).map (f i)) T := by
  let R := Set.univ.pi good
  let proj := fun (z : ∀ i, X i) i => f i (z i)
  have hproj : Measurable proj :=
    Measurable.of_eval (fun i => (hf i).comp (measurable_pi_apply i))
  have hp := measurePreserving_pi (fun i => (μ i).restrict (good i))
    (fun i => ((μ i).restrict (good i)).map (f i))
    (fun i => (⟨hf i, rfl⟩ : MeasurePreserving (f i) _ _))
  calc
    _ ≤ Measure.pi μ (proj ⁻¹' T ∩ R) := by
      apply measure_mono
      intro z hz
      obtain ⟨hg', hj⟩ := hA z hz.1
      exact ⟨by simpa [Set.mem_preimage, proj, ← hj] using hz.2, fun i _ => hg' i⟩
    _ = (Measure.pi μ).restrict R (proj ⁻¹' T) :=
      (Measure.restrict_apply (hproj hT)).symm
    _ = _ := by
      rw [show (Measure.pi μ).restrict R = _ from Measure.restrict_pi_pi μ good]
      exact hp.measure_preimage hT.nullMeasurableSet

end TorusEoA.Deletion

import EOA.Cocycle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Expansion on average on a manifold

The derivative and cotangent walks here use Mathlib's manifold derivative.
A closed manifold is a special case. Compactness is needed on the direction
bundle for the drift criterion and the openness theorem.
No global parallelization or orientation is supplied.
-/

noncomputable section
open scoped Manifold
open MeasureTheory

namespace EOA

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k : WithTop ℕ∞}
  (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k) (hk : k ≠ 0)

/-- The tangent cocycle over a family of diffeomorphisms. -/
def tangentWalk : Walk ι (fun x : M => TangentSpace 𝓘(ℝ, E) x) where
  step i x := F i x
  A i x := ((F i).mfderivToContinuousLinearEquiv hk x).toLinearEquiv

theorem word_differentiable (w : List ι) :
    MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) ((tangentWalk F hk).endpoint w) := by
  induction w with
  | nil => exact mdifferentiable_id
  | cons i w ih => exact ih.comp ((F i).mdifferentiable hk)

/-- Transport is the derivative of the composition, in the order read. -/
theorem transport_eq_mfderiv (w : List ι) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (tangentWalk F hk).transport w x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((tangentWalk F hk).endpoint w) x v := by
  induction w generalizing x with
  | nil =>
    change v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (@id M) x v
    rw [mfderiv_id]
    rfl
  | cons i w ih =>
    change (tangentWalk F hk).transport w (F i x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (((tangentWalk F hk).endpoint w) ∘ F i) x v
    rw [ih, mfderiv_comp x (word_differentiable F hk w _) ((F i).mdifferentiable hk x)]
    rfl

variable [Fintype ι] (L : Length (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A positive uniform bound on the unscaled expected log gain.
Dividing the margin by the block length gives DeWitt's per-step convention. -/
def ExpandingOnAverage : Prop := (tangentWalk F hk).Expands L

theorem expanding_iff_stationary [Nonempty ι]
    [TopologicalSpace (UnitVector L)] [T2Space (UnitVector L)] [CompactSpace (UnitVector L)]
    [MeasurableSpace (UnitVector L)] [BorelSpace (UnitVector L)]
    (hT : ∀ i, Continuous ((tangentWalk F hk).lift L i))
    (hg : Continuous ((tangentWalk F hk).drift L)) :
    ExpandingOnAverage F hk L ↔
      ∀ μ : Measure (UnitVector L), IsProbabilityMeasure μ →
        Stationary ((tangentWalk F hk).lift L) μ →
          0 < ∫ z, (tangentWalk F hk).drift L z ∂μ :=
  (tangentWalk F hk).expands_iff_stationary L hT hg

section Openness

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] [CompactSpace Z]

/-- One block still works throughout a neighborhood, with half its old margin. -/
theorem isOpen_positive_block (f : P → ℕ → Z → ℝ)
    (hf : ∀ n, Continuous fun p : P × Z => f p.1 n p.2) :
    IsOpen {p | ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, c ≤ f p n z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨n, hn, c, hc, h⟩
  have incl : ({p} : Set P) ×ˢ (Set.univ : Set Z) ⊆
      (fun y : P × Z => f y.1 n y.2) ⁻¹' Set.Ioi (c / 2) := by
    rintro ⟨p', z⟩ ⟨(rfl : p' = p), _⟩
    exact lt_of_lt_of_le (half_lt_self hc) (h z)
  obtain ⟨u, v, hu, _, hp, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_Ioi.preimage (hf n)) incl
  refine ⟨u, ?_, hu, hp (Set.mem_singleton p)⟩
  intro q hq
  exact ⟨n, hn, c / 2, half_pos hc, fun z =>
    le_of_lt (huv (Set.mk_mem_prod hq (hv (Set.mem_univ z))))⟩

/-- The topological input is joint continuity of the one-step lift and drift.
The finite iterates inherit this joint continuity. -/
theorem isOpen_uniformDrift (T : P → ι → Z → Z) (g : P → Z → ℝ)
    (hT : ∀ i, Continuous fun y : P × Z => T y.1 i y.2)
    (hg : Continuous fun y : P × Z => g y.1 y.2) :
    IsOpen {p | UniformDrift (T p) (g p)} := by
  apply isOpen_positive_block (fun p => totalDrift (T p) (g p))
  intro n
  induction n with
  | zero => simp only [totalDrift_zero]; exact continuous_const
  | succ n ih =>
    simp only [totalDrift_succ, oneStep]
    exact hg.add ((continuous_finsetSum _ fun i _ =>
      ih.comp (continuous_fst.prodMk (hT i))).div_const _)

end Openness

end EOA

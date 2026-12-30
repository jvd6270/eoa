import EOA.ClosedManifold
import Mathlib.Topology.Baire.Lemmas

/-!
# From finite tests to generic positive drift

These are conditional reductions. The perturbation argument must produce
dense unions of open sets, and the dynamical argument must associate any
nonpositive stationary drift to a test that succeeds with probability tending
to one. Neither hypothesis follows from compactness alone.
-/

open Filter Topology MeasureTheory

namespace EOA

variable {P Z ι A : Type*} [TopologicalSpace P] [TopologicalSpace Z]
  [T2Space Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Fintype ι] [Nonempty ι]

/-- A successful length excludes large probabilities at every starting state.
Taking the interior permits the use of a finite net with relaxed tests. -/
def testTail (p : P → A → ℕ → Z → ℝ) (a : A) (N : ℕ) : Set P :=
  ⋃ n ≥ N, interior {f | ∀ z, p f a n z < 1 / 2}

theorem dense_uniformDrift_of_tests [BaireSpace P] [Countable A]
    (T : P → ι → Z → Z) (g : P → Z → ℝ)
    (hT : ∀ f i, Continuous (T f i)) (hg : ∀ f, Continuous (g f))
    (p : P → A → ℕ → Z → ℝ)
    (hp : ∀ a N, Dense (testTail p a N))
    (hbad : ∀ f (μ : Measure Z), IsProbabilityMeasure μ → Stationary (T f) μ →
      (∫ z, g f z ∂μ) ≤ 0 → ∃ a z, Tendsto (fun n => p f a n z) atTop (𝓝 1)) :
    Dense {f | UniformDrift (T f) (g f)} := by
  have ho : ∀ a N, IsOpen (testTail p a N) :=
    fun _ _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have hd : Dense (⋂ i : A × ℕ, testTail p i.1 i.2) :=
    dense_iInter_of_isOpen (fun i => ho i.1 i.2) (fun i => hp i.1 i.2)
  apply hd.mono
  intro f hf
  by_contra h
  obtain ⟨μ, hμ, hstat, hle⟩ := stationary_obstruction (hT f) (hg f) h
  obtain ⟨a, z, hz⟩ := hbad f μ hμ hstat hle
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  have hmem := Set.mem_iInter.mp hf (a, N)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨hne, hgood⟩ := Set.mem_iUnion.mp hn
  have hsmall : ∀ y, p f a n y < 1 / 2 := interior_subset hgood
  exact (hsmall z).not_ge (show (1:ℝ)/2 < p f a n z from hN n hne).le

/-- For a continuous family on a common compact bundle, the parameter set
satisfying the explicit finite-word inequality is open. -/
theorem Walk.isOpen_expands {M : Type*} {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (L : Length V) [TopologicalSpace (UnitVector L)] [CompactSpace (UnitVector L)]
    (F : P → Walk ι V)
    (hT : ∀ i, Continuous fun y : P × UnitVector L => (F y.1).lift L i y.2)
    (hg : Continuous fun y : P × UnitVector L => (F y.1).drift L y.2) :
    IsOpen {f | (F f).Expands L} := by
  simp only [Walk.expands_iff_uniform]
  exact isOpen_uniformDrift (fun f => (F f).lift L) (fun f => (F f).drift L) hT hg

end EOA

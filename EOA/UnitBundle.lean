import EOA.CoExpansion
import EOA.Metric
import EOA.Tests
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Compact unit bundles and continuous normalization

A positive continuous homogeneous length need not be given by a global frame.
Over a compact subset of one chart the unit bundle is the image of the
product with the model unit sphere, by radial renormalization. A finite cover
gives compactness over a closed manifold.
-/

noncomputable section

open Bundle Set Filter Topology MeasureTheory
open scoped Manifold Bundle

namespace EOA

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace E V)]
  [FiberBundle E V] [VectorBundle ℝ E V]

def UnitVector.into (E : Type*) {L : Length V} (z : UnitVector L) : TotalSpace E V :=
  ⟨z.x, z.v⟩

def Length.onBundle (L : Length V) (p : TotalSpace E V) : ℝ := L.len p.proj p.snd

theorem continuous_rescale {X : Type*} [TopologicalSpace X] {f : X → TotalSpace E V}
    {r : X → ℝ} (hf : Continuous f) (hr : Continuous r) :
    Continuous fun x => (⟨(f x).proj, r x • (f x).snd⟩ : TotalSpace E V) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨hp, hv⟩ := (FiberBundle.continuousAt_totalSpace E f).mp (hf.continuousAt (x := x))
  apply (FiberBundle.continuousAt_totalSpace E _).mpr
  refine ⟨hp, (hr.continuousAt.smul hv).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E V (f x).proj
  have he : e.baseSet ∈ 𝓝 (f x).proj :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V _)
  filter_upwards [hp.preimage_mem_nhds he] with y hy
  exact map_smul (e.linearEquivAt ℝ _ hy) (r y) (f y).snd

variable (L : Length V)

/-- The unit locus is a closed subset of finitely many compact chart images. -/
theorem Length.isCompact_unit [T2Space M] [CompactSpace M] [ProperSpace E]
    (hL : Continuous (L.onBundle (E := E))) :
    IsCompact {p : TotalSpace E V | L.onBundle p = 1} := by
  let covers (A : Set M) := ∃ C : Set (TotalSpace E V), IsCompact C ∧
    ∀ x ∈ A, ∀ v : V x, L.len x v = 1 → (⟨x, v⟩ : TotalSpace E V) ∈ C
  suffices h : covers univ by
    obtain ⟨C, hC, hc⟩ := h
    exact hC.of_isClosed_subset (isClosed_eq hL continuous_const)
      (fun p hp => hc p.proj (mem_univ _) p.snd hp)
  apply isCompact_univ.induction_on (p := covers)
  · exact ⟨∅, isCompact_empty, by simp⟩
  · rintro s t hst ⟨C,hC,hc⟩
    exact ⟨C,hC,fun x hx => hc x (hst hx)⟩
  · rintro s t ⟨C,hC,hc⟩ ⟨D,hD,hd⟩
    refine ⟨C ∪ D, hC.union hD, ?_⟩
    rintro x (hx|hx) v hv
    · exact Or.inl (hc x hx v hv)
    · exact Or.inr (hd x hx v hv)
  intro x _
  let e := trivializationAt E V x
  obtain ⟨K, hK, hx, hsub⟩ := exists_compact_subset e.open_baseSet
    (FiberBundle.mem_baseSet_trivializationAt E V x)
  refine ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), ?_⟩
  let S := K ×ˢ Metric.sphere (0 : E) 1
  let f : M × E → TotalSpace E V := fun z => ⟨z.1, e.symm z.1 z.2⟩
  let r : M × E → ℝ := fun z => (L.onBundle (f z))⁻¹
  have hf : ContinuousOn f S := e.continuousOn_symm.mono
    (fun z hz => ⟨hsub hz.1, mem_univ _⟩)
  have hr : ContinuousOn r S := by
    apply (hL.comp_continuousOn hf).inv₀
    intro z hz
    have hz' : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
    have hn : z.2 ≠ 0 := fun h => by rw [h, norm_zero] at hz'; exact zero_ne_one hz'
    exact (L.pos _ _ ((map_ne_zero_iff _ (e.linearEquivAt ℝ z.1
      (hsub hz.1)).symm.injective).mpr hn)).ne'
  let g : M × E → M × E := fun z => (z.1, r z • z.2)
  have hg : ContinuousOn g S := continuousOn_fst.prodMk (hr.smul continuousOn_snd)
  have hc : ContinuousOn (f ∘ g) S :=
    e.continuousOn_symm.comp hg (fun z hz => ⟨hsub hz.1, mem_univ _⟩)
  refine ⟨_, (hK.prod (isCompact_sphere (0 : E) 1)).image_of_continuousOn hc, ?_⟩
  intro y hy v hv
  let B := e.linearEquivAt ℝ y (hsub hy)
  have hn : v ≠ 0 := by intro h; rw [h, L.zero] at hv; exact zero_ne_one hv
  have hp : 0 < ‖B v‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ B.injective).mpr hn)
  let a := ‖B v‖⁻¹
  have ha : 0 < a := inv_pos.mpr hp
  refine ⟨(y, a • B v), ⟨hy, ?_⟩, ?_⟩
  · change a • B v ∈ Metric.sphere (0 : E) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hp.ne'
  · change (⟨y, B.symm ((L.len y (B.symm (a • B v)))⁻¹ • (a • B v))⟩ :
      TotalSpace E V) = ⟨y, v⟩
    rw [map_smul B.symm a, B.symm_apply_apply, L.scale _ _ _ ha, hv, mul_one,
      inv_smul_smul₀ ha.ne', B.symm_apply_apply]

/-- Use the topology induced by the total space, with no choice of global frame. -/
abbrev UnitVector.topology (E : Type*) {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [t : TopologicalSpace (TotalSpace E V)] (L : Length V) : TopologicalSpace (UnitVector L) :=
  TopologicalSpace.induced (UnitVector.into E) t

omit [TopologicalSpace M] in
theorem UnitVector.embedding (E : Type*) {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace E V)] (L : Length V) :
    letI := UnitVector.topology E L
    IsEmbedding (UnitVector.into (L := L) E) := by
  let _ := UnitVector.topology E L
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨x,v,h⟩ ⟨y,w,k⟩ he
  change (⟨x,v⟩ : TotalSpace E V) = ⟨y,w⟩ at he
  cases he
  rfl

variable {ι : Type*} [Fintype ι] [Nonempty ι] (F : Walk ι V)

def Walk.bundleMap (E : Type*) (i : ι) (p : TotalSpace E V) : TotalSpace E V :=
  ⟨F.step i p.proj, F.A i p.proj p.snd⟩

omit [VectorBundle ℝ E V] [NormedSpace ℝ E] [∀ x, Module ℝ (V x)]
  [∀ x, AddCommGroup (V x)] in
theorem bundle_t2 [T2Space M] : T2Space (TotalSpace E V) := by
  constructor
  intro p q hne
  by_cases he : p.proj = q.proj
  · let e := trivializationAt E V p.proj
    have hp : p ∈ e.source := e.mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt E V _)
    have hq : q ∈ e.source := e.mem_source.mpr
      (by rw [← he]; exact FiberBundle.mem_baseSet_trivializationAt E V _)
    have h : e p ≠ e q := e.toOpenPartialHomeomorph.injOn.ne hp hq hne
    obtain ⟨u,v,hu,hv,hpu,hqv,hd⟩ := t2_separation h
    exact ⟨_,_,e.continuousOn.isOpen_inter_preimage e.open_source hu,
      e.continuousOn.isOpen_inter_preimage e.open_source hv, ⟨hp,hpu⟩,⟨hq,hqv⟩,
      Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha.2 hb.2⟩
  · obtain ⟨u,v,hu,hv,hpu,hqv,hd⟩ := t2_separation he
    exact ⟨_,_,hu.preimage (FiberBundle.continuous_proj E V),
      hv.preimage (FiberBundle.continuous_proj E V), hpu,hqv,
      Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb⟩

theorem Length.compact_unit [T2Space M] [CompactSpace M] [ProperSpace E]
    (hL : Continuous (L.onBundle (E := E))) :
    letI := UnitVector.topology E L
    CompactSpace (UnitVector L) := by
    let _ := UnitVector.topology E L
    have he := UnitVector.embedding E L
    constructor
    rw [he.isInducing.isCompact_iff, image_univ]
    have hu : range (UnitVector.into (L := L) E) =
        {p : TotalSpace E V | L.onBundle p = 1} := by
      ext p
      constructor
      · rintro ⟨z, rfl⟩
        exact z.unit
      · exact fun hp => ⟨⟨p.proj, p.snd, hp⟩, rfl⟩
    rw [hu]
    exact L.isCompact_unit hL

/-- For a continuous linear cocycle, continuity of both the normalized maps
and the drift follows from continuity before normalization. -/
theorem Walk.bundle_criterion [T2Space M] [CompactSpace M] [ProperSpace E]
    (hL : Continuous (L.onBundle (E := E)))
    (hF : ∀ i, Continuous (F.bundleMap E i)) :
    letI := UnitVector.topology E L
    letI := borel (UnitVector L)
    F.Expands L ↔ ∀ μ : Measure (UnitVector L), IsProbabilityMeasure μ →
      Stationary (F.lift L) μ → 0 < ∫ z, F.drift L z ∂μ := by
  let _ := UnitVector.topology E L
  let _ := borel (UnitVector L)
  let _ : BorelSpace (UnitVector L) := ⟨rfl⟩
  have he := UnitVector.embedding E L
  let _ : T2Space (TotalSpace E V) := bundle_t2
  let _ : T2Space (UnitVector L) := he.t2Space
  let _ : CompactSpace (UnitVector L) := L.compact_unit hL
  have hv (i : ι) := (hF i).comp he.continuous
  have hlen (i : ι) := hL.comp (hv i)
  apply F.expands_iff_stationary L
  · intro i
    apply he.isInducing.continuous_iff.mpr
    exact continuous_rescale (hv i) ((hlen i).inv₀ (fun z => (F.step_pos L i z).ne'))
  · exact (continuous_finsetSum _ fun i _ =>
      (hlen i).log (fun z => (F.step_pos L i z).ne')).div_const _

/-- The parameter may be any topological family with a jointly continuous
unnormalized action on the bundle. -/
theorem Walk.isOpen_bundle [T2Space M] [CompactSpace M] [ProperSpace E]
    {P : Type*} [TopologicalSpace P] (G : P → Walk ι V)
    (hL : Continuous (L.onBundle (E := E)))
    (hG : ∀ i, Continuous fun z : P × TotalSpace E V => (G z.1).bundleMap E i z.2) :
    IsOpen {p | (G p).Expands L} := by
  let _ := UnitVector.topology E L
  let _ : CompactSpace (UnitVector L) := L.compact_unit hL
  have he := UnitVector.embedding E L
  have hv (i : ι) := (hG i).comp (continuous_fst.prodMk (he.continuous.comp continuous_snd))
  have hlen (i : ι) := hL.comp (hv i)
  apply Walk.isOpen_expands L G
  · intro i
    apply he.isInducing.continuous_iff.mpr
    exact continuous_rescale (hv i) ((hlen i).inv₀ fun z => ((G z.1).step_pos L i z.2).ne')
  · exact (continuous_finsetSum _ fun i _ =>
      (hlen i).log (fun z => ((G z.1).step_pos L i z.2).ne')).div_const _

section Metrics

variable [T2Space M] [CompactSpace M] [ProperSpace E]

/-- Bound a length on the other unit locus, then extend along rays. -/
theorem Length.bound_of_continuous (K : Length V)
    (hL : Continuous (L.onBundle (E := E))) (hK : Continuous (K.onBundle (E := E))) :
    ∃ C : ℝ, ∀ x v, K.len x v ≤ C * L.len x v := by
  obtain ⟨C, hC⟩ := (L.isCompact_unit hL).bddAbove_image hK.continuousOn
  refine ⟨C, fun x v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, L.zero, K.zero, mul_zero]
  have hp := L.pos x v hv
  have hunit : L.len x ((L.len x v)⁻¹ • v) = 1 := by
    rw [L.scale _ _ _ (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have h : K.len x ((L.len x v)⁻¹ • v) ≤ C :=
    hC ⟨(⟨x, (L.len x v)⁻¹ • v⟩ : TotalSpace E V), hunit, rfl⟩
  rw [K.scale _ _ _ (inv_pos.mpr hp), ← div_eq_inv_mul, div_le_iff₀ hp] at h
  exact h

omit [TopologicalSpace M] [∀ x, TopologicalSpace (V x)] [T2Space M] [CompactSpace M] in
private theorem Length.nonneg (x : M) (v : V x) : 0 ≤ L.len x v := by
  by_cases hv : v = 0
  · rw [hv, L.zero]
  exact (L.pos x v hv).le

theorem Walk.expands_iff_of_continuous (K : Length V)
    (hL : Continuous (L.onBundle (E := E))) (hK : Continuous (K.onBundle (E := E))) :
    F.Expands L ↔ F.Expands K := by
  obtain ⟨a,ha⟩ := K.bound_of_continuous L hK hL
  obtain ⟨b,hb⟩ := L.bound_of_continuous K hL hK
  apply F.expands_iff_of_comparable
  refine ⟨max 1 (max a b), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x v => ?_⟩
  exact ⟨(ha x v).trans (mul_le_mul_of_nonneg_right
    ((le_max_left a b).trans (le_max_right _ _)) (K.nonneg x v)),
    (hb x v).trans (mul_le_mul_of_nonneg_right
    ((le_max_right a b).trans (le_max_right _ _)) (L.nonneg x v))⟩

end Metrics
end EOA

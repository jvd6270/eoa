import EOA.ClosedCriterion
import EOA.Conjugacy
import Mathlib.Topology.VectorBundle.Hom

/-!
# Forward cotangent transport on a closed manifold

We use the Hom bundle from the tangent bundle to the trivial real line.
The local expression for a transported covector is its input row composed
with the coordinate derivative of the inverse diffeomorphism.
-/

noncomputable section
open Bundle MeasureTheory Topology Filter
open scoped Manifold Bundle

namespace EOA

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k : WithTop ℕ∞}

abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x : M) :=
  TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial M ℝ x

def continuousDualWalk (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k) (hk : k ≠ 0) :
    Walk ι (fun x : M => Covector E x) where
  step i x := F i x
  A i x := (((F i).mfderivToContinuousLinearEquiv hk x).arrowCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv

variable [IsManifold 𝓘(ℝ, E) 1 M]

private theorem line_coords (a b : M) (v : Trivial M ℝ b) :
    (trivializationAt ℝ (Trivial M ℝ) a).continuousLinearMapAt ℝ b v = v := by
  exact (trivializationAt ℝ (Trivial M ℝ) a).continuousLinearMapAt_apply_of_mem
    (R := ℝ) (b := b) (Set.mem_univ _) v

private theorem inverse_coords (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k)
    (hk : k ≠ 0) (a x : M) (v : E) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id f.symm
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.symm) (f a) (f x) v =
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).continuousLinearMapAt ℝ x
      ((f.mfderivToContinuousLinearEquiv hk x).symm
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f a)).symmL ℝ (f x) v)) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) a
  let A := f.mfderivToContinuousLinearEquiv hk x
  let w := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f a)).symmL ℝ (f x) v
  have aux (g : M → M) (hg : g = id) (u : TangentSpace 𝓘(ℝ, E) x) :
      e.continuousLinearMapAt ℝ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x u) =
        e.continuousLinearMapAt ℝ x u := by
    subst g
    rw [mfderiv_id]
    rfl
  have h := aux (f.symm ∘ f) (funext f.symm_apply_apply) (A.symm w)
  rw [mfderiv_comp x (f.symm.mdifferentiable hk _) (f.mdifferentiable hk x)] at h
  change e.continuousLinearMapAt ℝ (f.symm (f x))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.symm (f x) (A (A.symm w))) = _ at h
  rw [A.apply_symm_apply] at h
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f.symm (f a))).continuousLinearMapAt ℝ
    (f.symm (f x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.symm (f x) w) = _
  rw [f.symm_apply_apply a]
  exact h

theorem continuous_dual_action (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k)
    (hk : 1 ≤ k) (i : ι) :
    Continuous ((continuousDualWalk F (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))).bundleMap
      (E →L[ℝ] ℝ) i) := by
  let f := F i
  let Z := TotalSpace (E →L[ℝ] ℝ) (fun x : M => Covector E x)
  let hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  let T := (continuousDualWalk F hk').bundleMap (E →L[ℝ] ℝ) i
  rw [continuous_iff_continuousAt]
  intro p
  have hproj : ContinuousAt (fun z : Z => z.proj) p :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun x : M => Covector E x)).continuousAt
  have hbase : ContinuousAt (fun z : Z => f z.proj) p :=
    f.continuous.continuousAt.comp hproj
  have hq := ((continuousAt_hom_bundle (RingHom.id ℝ) (id : Z → Z) (x₀ := p)).mp
    continuousAt_id).2
  have hd := ((f.symm.contMDiffAt (x := f p.proj)).mfderiv_const (m := 0)
    (by simpa only [zero_add] using hk)).continuousAt.comp (f := fun z : Z => f z.proj) hbase
  apply (continuousAt_hom_bundle (RingHom.id ℝ) T).mpr
  refine ⟨hbase, (hq.clm_comp hd).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj
  have hu : e.baseSet ∈ 𝓝 p.proj :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ _)
  filter_upwards [hproj.preimage_mem_nhds hu] with z hz
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, line_coords,
    id_eq, Function.comp_apply, inverse_coords f hk' p.proj z.proj v]
  rw [e.symmL_continuousLinearMapAt hz]
  rfl

variable [FiniteDimensional ℝ E] (L : Length
  (fun x : M => Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) x)))

/-- The same length function evaluated on a continuous covector. -/
def Length.onContinuousDual : Length (fun x : M => Covector E x) where
  len x q := L.len x q.toLinearMap
  zero x := L.zero x
  pos x _ h := L.pos x _ (fun hv => h (ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun hv v))
  scale x q r hr := L.scale x q.toLinearMap r hr

variable [Fintype ι] [Nonempty ι] [T2Space M] [CompactSpace M]
    (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k)

/-- The original algebraic-dual condition is equivalent to positive drift
against all stationary laws on the geometric unit cotangent bundle. -/
theorem closed_coexpanding_iff_stationary (hk : 1 ≤ k)
    (hL : Continuous (L.onContinuousDual.onBundle (E := E →L[ℝ] ℝ))) :
    letI := UnitVector.topology (E →L[ℝ] ℝ) L.onContinuousDual
    letI := borel (UnitVector L.onContinuousDual)
    let hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
    CoExpandingOnAverage F hk' L ↔
      ∀ μ : Measure (UnitVector L.onContinuousDual), IsProbabilityMeasure μ →
        Stationary ((continuousDualWalk F hk').lift L.onContinuousDual) μ →
        0 < ∫ z, (continuousDualWalk F hk').drift L.onContinuousDual z ∂μ := by
  let hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  have H := (continuousDualWalk F hk').expands_iff_of_conjugacy
    (cotangentWalk F hk') L.onContinuousDual L
    (fun _ => LinearMap.toContinuousLinearMap.symm) (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact H.symm.trans ((continuousDualWalk F hk').bundle_criterion L.onContinuousDual hL
    (continuous_dual_action F hk))

end EOA

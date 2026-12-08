import TorusEoA.WordCM
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Equivariance of the conditional laws of an invariant lift

This is `eq:equiv` of the torus paper (L1183–1190). A probability `ρ` on the direction bundle
disintegrates over its marginal `ν = ρ.fst` as `ρ = ν(dq) η_q`, with `η = ρ.condKernel`. If
the lifted map `ĥ` of a conservative map preserves `ρ`, then `η_{h q} = (D_q h)_* η_q` for
`ν`-a.e. `q`, where `D_q h` acts on directions by `dirMap h q`.

The proof follows the paper: `ĥ_* (ν ⊗ η) = ν ⊗ η'` with `η'_y = (dirMap h (h⁻¹ y))_* η_{h⁻¹ y}`
(tested on measurable sets, using `h_* ν = ν`), and uniqueness of disintegration gives
`η' = η` `ν`-a.e.; then substitute `y = h q`.
-/

open MeasureTheory ProbabilityTheory

namespace TorusEoA

instance : Nonempty Dir :=
  ⟨toDir (Pi.single 0 1 : R2) fun h0 => one_ne_zero (by simpa using congrFun h0 0 : (1 : ℝ) = 0)⟩

namespace ConservativeMap

/-- The direction part of `ĥ` at a base point: `d ↦ toDir (D_q h d)`. -/
noncomputable def dirMap (h : ConservativeMap) (q : Torus) : Dir → Dir :=
  fun d => (h.bundleMap (q, d)).2

lemma continuous_dirMap_uncurry (h : ConservativeMap) :
    Continuous fun z : Bundle => h.dirMap z.1 z.2 :=
  continuous_snd.comp h.continuous_bundleMap

lemma continuous_dirMap (h : ConservativeMap) (q : Torus) : Continuous (h.dirMap q) := by
  have hq : Continuous fun d : Dir => ((q, d) : Bundle) := continuous_const.prodMk continuous_id
  exact continuous_snd.comp (h.continuous_bundleMap.comp hq)

lemma inv_torusMap_torusMap (h : ConservativeMap) (q : Torus) :
    h.inv.torusMap (h.torusMap q) = q := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show tproj (h.invFun (h.toFun x)) = tproj x
    rw [h.left_inv]

/-- If `ĥ` preserves `ρ`, then `h` preserves the marginal `ρ.fst`. -/
lemma map_torusMap_fst (h : ConservativeMap) {ρ : Measure Bundle} (hρ : ρ.map h.bundleMap = ρ) :
    ρ.fst.map h.torusMap = ρ.fst := by
  rw [Measure.fst, Measure.map_map h.continuous_torusMap.measurable measurable_fst]
  conv_rhs => rw [← hρ]
  rw [Measure.map_map measurable_fst h.continuous_bundleMap.measurable]
  rfl

/-- The transported kernel `y ↦ (dirMap h (h⁻¹ y))_* κ_{h⁻¹ y}`. -/
noncomputable def transKernel (h : ConservativeMap) (κ : Kernel Torus Dir) [IsSFiniteKernel κ] :
    Kernel Torus Dir where
  toFun y := (κ (h.inv.torusMap y)).map (h.dirMap (h.inv.torusMap y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hG : MeasurableSet {z : Bundle | h.dirMap z.1 z.2 ∈ s} :=
      h.continuous_dirMap_uncurry.measurable hs
    have hm := (Kernel.measurable_kernel_prodMk_left (κ := κ) hG).comp
      h.inv.continuous_torusMap.measurable
    convert hm using 1
    funext y
    simp only [Function.comp_apply]
    rw [Measure.map_apply (h.continuous_dirMap _).measurable hs]
    rfl

lemma transKernel_apply (h : ConservativeMap) (κ : Kernel Torus Dir) [IsSFiniteKernel κ]
    (y : Torus) :
    h.transKernel κ y = (κ (h.inv.torusMap y)).map (h.dirMap (h.inv.torusMap y)) := rfl

instance (h : ConservativeMap) (κ : Kernel Torus Dir) [IsMarkovKernel κ] :
    IsMarkovKernel (h.transKernel κ) :=
  ⟨fun y => by rw [transKernel_apply]; infer_instance⟩

/-- `ĥ_* (ν ⊗ κ) = ν ⊗ κ'` when `h_* ν = ν`. -/
lemma map_bundleMap_compProd (h : ConservativeMap) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ν.map h.torusMap = ν) (κ : Kernel Torus Dir) [IsMarkovKernel κ] :
    (ν ⊗ₘ κ).map h.bundleMap = ν ⊗ₘ h.transKernel κ := by
  ext s hs
  have hpre : MeasurableSet (h.bundleMap ⁻¹' s) := h.continuous_bundleMap.measurable hs
  rw [Measure.map_apply h.continuous_bundleMap.measurable hs, Measure.compProd_apply hpre,
    Measure.compProd_apply hs]
  have hmeas : Measurable fun y => h.transKernel κ y (Prod.mk y ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  conv_rhs => rw [← hν]
  rw [lintegral_map hmeas h.continuous_torusMap.measurable]
  refine lintegral_congr fun q => ?_
  rw [transKernel_apply, inv_torusMap_torusMap,
    Measure.map_apply (h.continuous_dirMap _).measurable (measurable_prodMk_left hs)]
  rfl

/-- **(eq:equiv).** If `ĥ` preserves `ρ` (a probability on the bundle), then its conditional
laws over the marginal satisfy `η_{h q} = (dirMap h q)_* η_q` for almost every `q`. -/
theorem condKernel_map_bundleMap (h : ConservativeMap) (ρ : MeasureTheory.Measure Bundle)
    [MeasureTheory.IsProbabilityMeasure ρ] (hρ : ρ.map h.bundleMap = ρ) :
    ∀ᵐ q ∂ρ.fst, ρ.condKernel (h.torusMap q) = (ρ.condKernel q).map (h.dirMap q) := by
  have hν := h.map_torusMap_fst hρ
  have hκ : ρ = ρ.fst ⊗ₘ h.transKernel ρ.condKernel := by
    rw [← h.map_bundleMap_compProd ρ.fst hν, ρ.disintegrate ρ.condKernel, hρ]
  have hae := eq_condKernel_of_measure_eq_compProd _ hκ
  rw [← hν] at hae
  filter_upwards [ae_of_ae_map h.continuous_torusMap.measurable.aemeasurable hae] with q hq
  rw [← hq, transKernel_apply, inv_torusMap_torusMap]

end ConservativeMap

end TorusEoA

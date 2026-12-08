import TorusEoA.Returns
import TorusEoA.Differentiation
import TorusEoA.Disintegration
import TorusEoA.GridCount

/-!
# The averaging step of `prop:exclude`

Torus paper, (eq:finalavg) and the two limits after it (L1285–1296). Along radii with the
growth bound (eq:grow), suppose that the maps `Θ_r` preserve `ν`, move `D_r = B(x, R_r)` into
`B(x, 4R_r)`, and have derivatives converging uniformly on `D_r` to a fixed `M` with
`|det M| = 1`. If the conditional laws satisfy (eq:equiv) for every `Θ_r` and their mean
oscillation tends to zero on `B(x, 4R_r)` (`lem:diff`), then `η_x = (ℙ M)_* η_x`.

The proof compares the two sides of the exact identity (eq:finalavg)
`∫_{Θ_r D_r} η_z(φ) dν(z) = ∫_{D_r} η_y(φ ∘ ℙ D_y Θ_r) dν(y)`. By (eq:sampleavg) the left
average tends to `η_x(φ)`. On the right, `ℙ D_y Θ_r` is uniformly close to `ℙ M`, and
(eq:sampleavg) applied to the fixed test `φ ∘ ℙ M` gives the limit `η_x(φ ∘ ℙ M)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric

namespace TorusEoA

/-- A sequence within `c · b_r` of `l`, with `b_r → 0`, converges to `l`. -/
lemma tendsto_of_abs_sub_le_mul {a b : ℕ → ℝ} {l : ℝ} (c : ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ r in atTop, |a r - l| ≤ c * b r) :
    Tendsto a atTop (𝓝 l) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by simpa using hb.const_mul c)
  filter_upwards [h] with r hr
  simpa [Real.norm_eq_abs] using hr

/-- A continuous real function on a compact space is integrable for a finite measure. -/
lemma integrable_of_continuous_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable K
    (Eventually.of_forall fun y => hK y (Set.mem_univ _))

/-- Integrating a jointly continuous test against a Markov kernel gives a strongly measurable
function of the base point. -/
lemma stronglyMeasurable_integral_kernel (η : Kernel Torus Dir) [IsMarkovKernel η]
    (F : Torus × Dir → ℝ) (hF : Continuous F) :
    StronglyMeasurable fun y => ∫ d, F (y, d) ∂(η y) :=
  hF.stronglyMeasurable.integral_kernel_prod_right'

/-- Integrating a jointly continuous test against a Markov kernel gives an integrable function
of the base point. -/
lemma integrable_integral_kernel (ν : Measure Torus) [IsFiniteMeasure ν]
    (η : Kernel Torus Dir) [IsMarkovKernel η] (F : Torus × Dir → ℝ) (hF : Continuous F) :
    Integrable (fun y => ∫ d, F (y, d) ∂(η y)) ν := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound (stronglyMeasurable_integral_kernel η F hF).aestronglyMeasurable K
    (Eventually.of_forall fun y => ?_)
  refine (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun d => hK (y, d) (Set.mem_univ _))).trans ?_
  simp

/-- **Averaging step of `prop:exclude`** (eq:finalavg, L1285–1296). Suppose that, along radii
with bounded growth at `x`:
* the maps `Θ_r` preserve `ν`, move `B(x,R_r)` into `B(x,4R_r)`, and have derivatives
  converging uniformly to `M` there;
* the conditional laws satisfy (eq:equiv) for every `Θ_r`;
* the mean oscillation of `y ↦ η_y(ψ)` on `B(x,4R_r)` tends to zero for every continuous `ψ`.

Then `η_x(φ) = η_x(φ ∘ M)` for every continuous `φ`. -/
theorem integral_comp_clmDir_eq (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (η : ProbabilityTheory.Kernel Torus Dir)
    [ProbabilityTheory.IsMarkovKernel η] (x : Torus) (M : R2 →L[ℝ] R2) (hM : |M.det| = 1)
    (R : ℕ → ℝ) (hR : ∀ r, 0 < R r)
    (hgrow : ∀ r, 0 < ν (Metric.closedBall x (32 * R r)) ∧
      ν (Metric.closedBall x (32 * R r)) ≤ 32 ^ 12 * ν (Metric.closedBall x (R r)))
    (Θ : ℕ → ConservativeMap) (hΘν : ∀ r, ν.map (Θ r).torusMap = ν)
    (hΘin : ∀ᶠ r in Filter.atTop, ∀ y ∈ Metric.closedBall x (R r),
      (Θ r).torusMap y ∈ Metric.closedBall x (4 * R r))
    (hΘd : ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ y ∈ Metric.closedBall x (R r),
      ‖(Θ r).derT y - M‖ ≤ ε)
    (hequiv : ∀ r, ∀ᵐ y ∂ν, η ((Θ r).torusMap y) = (η y).map ((Θ r).dirMap y))
    (hdiff : ∀ ψ : Dir → ℝ, Continuous ψ →
      Filter.Tendsto (fun r => (ν (Metric.closedBall x (4 * R r))).toReal⁻¹ *
        ∫ y in Metric.closedBall x (4 * R r), |∫ d, ψ d ∂(η y) - ∫ d, ψ d ∂(η x)| ∂ν)
        Filter.atTop (nhds 0))
    (φ : Dir → ℝ) (hφ : Continuous φ) :
    ∫ d, φ d ∂(η x) = ∫ d, φ (clmDir M d) ∂(η x) := by
  classical
  have hC : (32 ^ 12 : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  -- the fixed test `ψ = φ ∘ ℙ M`
  have hMd : ∀ d : Dir, M d ≠ 0 := fun d => apply_ne_zero_of_abs_det M hM (Dir.ne_zero d)
  have hclm : ∀ d : Dir, clmDir M d = toDir (M d) (hMd d) := fun d => by
    simp [clmDir, hMd d]
  have hclmc : Continuous (clmDir M) := by
    have hMc : Continuous fun d : Dir => M (d : R2) := M.continuous.comp continuous_subtype_val
    rw [show clmDir M = fun d : Dir => toDir (M d) (hMd d) from funext hclm]
    exact Continuous.subtype_mk (((continuous_norm.comp hMc).inv₀ fun d =>
      norm_ne_zero_iff.mpr (hMd d)).smul hMc) _
  set ψ : Dir → ℝ := fun d => φ (clmDir M d) with hψ_def
  have hψc : Continuous ψ := hφ.comp hclmc
  -- the averaged functions
  set u : Torus → ℝ := fun y => ∫ d, φ d ∂(η y) with hu_def
  set v : Torus → ℝ := fun y => ∫ d, ψ d ∂(η y) with hv_def
  set w : ℕ → Torus → ℝ := fun r y => ∫ d, φ ((Θ r).dirMap y d) ∂(η y) with hw_def
  have hus : StronglyMeasurable u :=
    stronglyMeasurable_integral_kernel η (fun z => φ z.2) (hφ.comp continuous_snd)
  have hui : Integrable u ν :=
    integrable_integral_kernel ν η (fun z => φ z.2) (hφ.comp continuous_snd)
  have hvi : Integrable v ν :=
    integrable_integral_kernel ν η (fun z => ψ z.2) (hψc.comp continuous_snd)
  have hwi : ∀ r, Integrable (w r) ν := fun r =>
    integrable_integral_kernel ν η (fun z => φ ((Θ r).dirMap z.1 z.2))
      (hφ.comp (Θ r).continuous_dirMap_uncurry)
  -- the two domains `D_r` and `E_r = Θ_r D_r`
  set D : ℕ → Set Torus := fun r => closedBall x (R r) with hD_def
  set E : ℕ → Set Torus := fun r => (Θ r).inv.torusMap ⁻¹' D r with hE_def
  have hEm : ∀ r, MeasurableSet (E r) := fun r =>
    (Θ r).inv.continuous_torusMap.measurable measurableSet_closedBall
  have hpre : ∀ r, (Θ r).torusMap ⁻¹' E r = D r := fun r => by
    ext y
    simp only [hE_def, Set.mem_preimage, ConservativeMap.inv_torusMap_torusMap]
  have hEν : ∀ r, ν (E r) = ν (D r) := fun r => by
    rw [← hpre r]
    conv_lhs => rw [← hΘν r]
    exact Measure.map_apply (Θ r).continuous_torusMap.measurable (hEm r)
  have hEsub : ∀ᶠ r in atTop, E r ⊆ closedBall x (4 * R r) := by
    filter_upwards [hΘin] with r hr z hz
    have h1 : (Θ r).torusMap ((Θ r).inv.torusMap z) = z :=
      (Θ r).inv.inv_torusMap_torusMap z
    rw [← h1]
    exact hr _ hz
  have hDpos : ∀ r, 0 < ν (D r) := fun r => by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h := (hgrow r).2
    rw [show ν (closedBall x (R r)) = 0 from h0, mul_zero] at h
    exact (hgrow r).1.ne' (le_antisymm h bot_le)
  -- (eq:finalavg): the exact identity
  have hident : ∀ r, ∫ z in E r, u z ∂ν = ∫ y in D r, w r y ∂ν := by
    intro r
    conv_lhs => rw [← hΘν r]
    rw [setIntegral_map (hEm r) hus.aestronglyMeasurable
      (Θ r).continuous_torusMap.aemeasurable, hpre r]
    refine setIntegral_congr_ae measurableSet_closedBall ?_
    filter_upwards [hequiv r] with y hy _
    simp only [hu_def, hw_def]
    rw [hy, integral_map ((Θ r).continuous_dirMap y).aemeasurable hφ.aestronglyMeasurable]
  -- the left side tends to `η_x(φ)`
  have hleft : Tendsto (fun r => (ν (E r)).toReal⁻¹ * ∫ z in E r, u z ∂ν) atTop (𝓝 (u x)) := by
    refine tendsto_of_abs_sub_le_mul (32 ^ 12 : ENNReal).toReal (hdiff φ hφ) ?_
    filter_upwards [hEsub] with r hr
    exact abs_setAverage_sub_le ν _ hC u hui x (R r) (hR r) (hgrow r) (E r) hr (hEν r)
  -- the fixed test on `D_r` tends to `η_x(ψ)`
  have hright : Tendsto (fun r => (ν (D r)).toReal⁻¹ * ∫ y in D r, v y ∂ν) atTop
      (𝓝 (v x)) := by
    refine tendsto_of_abs_sub_le_mul (32 ^ 12 : ENNReal).toReal (hdiff ψ hψc)
      (Eventually.of_forall fun r => ?_)
    exact abs_setAverage_sub_le ν _ hC v hvi x (R r) (hR r) (hgrow r) (D r)
      (closedBall_subset_closedBall (by linarith [hR r])) rfl
  -- replacing `ℙ D_y Θ_r` by `ℙ M` costs `o(1)` uniformly
  have hcomp : Tendsto (fun r => (ν (D r)).toReal⁻¹ * ∫ y in D r, w r y ∂ν -
      (ν (D r)).toReal⁻¹ * ∫ y in D r, v y ∂ν) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hφ) (ε / 2) (by positivity)
    have hε'pos : 0 < δ / (4 * ‖M‖ + 1) := by positivity
    filter_upwards [hΘd _ hε'pos] with r hr
    have hpt : ∀ y ∈ D r, ∀ d : Dir, ‖φ ((Θ r).dirMap y d) - ψ d‖ ≤ ε / 2 := by
      intro y hy d
      have hA := (Θ r).derT_apply_ne_zero y (Dir.ne_zero d)
      have hdist : dist ((Θ r).dirMap y d) (clmDir M d) < δ := by
        have e : (Θ r).dirMap y d = toDir ((Θ r).derT y d) hA := rfl
        rw [e, hclm d, Subtype.dist_eq, coe_toDir, coe_toDir, dist_eq_norm, norm_sub_rev]
        refine (norm_inv_smul_sub_le _ _ (hMd d) hA).trans_lt ?_
        have hnd : ‖(d : R2)‖ = 1 := by simp
        have hlow : 1 ≤ 2 * ‖M‖ * ‖M d‖ := hnd ▸ norm_le_two_mul_opNorm_mul_norm_apply M hM d
        have hsub : ‖M d - (Θ r).derT y d‖ ≤ δ / (4 * ‖M‖ + 1) := by
          calc ‖M d - (Θ r).derT y d‖ = ‖(M - (Θ r).derT y) d‖ := rfl
            _ ≤ ‖M - (Θ r).derT y‖ * ‖(d : R2)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖(Θ r).derT y - M‖ := by rw [hnd, mul_one, norm_sub_rev]
            _ ≤ _ := hr y hy
        have hMdpos : 0 < ‖M d‖ := norm_pos_iff.mpr (hMd d)
        have hden : 0 < 4 * ‖M‖ + 1 := by positivity
        have hε' : δ / (4 * ‖M‖ + 1) * (4 * ‖M‖ + 1) = δ := div_mul_cancel₀ _ hden.ne'
        rw [div_lt_iff₀ hMdpos]
        nlinarith [mul_le_mul_of_nonneg_left hlow hε'pos.le, mul_pos hε'pos hMdpos,
          norm_nonneg M]
      have := hφδ hdist
      rw [Real.dist_eq] at this
      exact this.le
    have hwv : ∀ y ∈ D r, ‖w r y - v y‖ ≤ ε / 2 := by
      intro y hy
      simp only [hw_def, hv_def]
      rw [← integral_sub
        (integrable_of_continuous_of_compactSpace (η y) (fun d => φ ((Θ r).dirMap y d))
          (hφ.comp ((Θ r).continuous_dirMap y)))
        (integrable_of_continuous_of_compactSpace (η y) ψ hψc)]
      refine (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun d => hpt y hy d)).trans ?_
      simp
    have hint : ‖∫ y in D r, (w r y - v y) ∂ν‖ ≤ ε / 2 * ν.real (D r) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hwv
    have hmpos : 0 < (ν (D r)).toReal :=
      ENNReal.toReal_pos (hDpos r).ne' (measure_ne_top _ _)
    rw [dist_zero_right, ← mul_sub, ← integral_sub (hwi r).integrableOn hvi.integrableOn,
      norm_mul, norm_inv, Real.norm_of_nonneg hmpos.le]
    calc (ν (D r)).toReal⁻¹ * ‖∫ y in D r, (w r y - v y) ∂ν‖
        ≤ (ν (D r)).toReal⁻¹ * (ε / 2 * ν.real (D r)) := by gcongr
      _ = ε / 2 := by
          rw [Measure.real, mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
      _ < ε := half_lt_self hε
  -- both sides of (eq:finalavg) agree, so the limits agree
  have hA : Tendsto (fun r => (ν (E r)).toReal⁻¹ * ∫ z in E r, u z ∂ν) atTop (𝓝 (v x)) := by
    have := hcomp.add hright
    rw [zero_add] at this
    refine this.congr fun r => ?_
    rw [hEν r, hident r]
    ring
  exact tendsto_nhds_unique hleft hA

end TorusEoA

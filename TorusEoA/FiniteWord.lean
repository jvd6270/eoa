import TorusEoA.WordCM
import TorusEoA.EntropyUpper
import TorusEoA.EntropyLimit
import TorusEoA.EntropyBundle
import TorusEoA.DirCount
import TorusEoA.BundlePartition

/-!
# The finite-word entropy bound on the bundle

Steps (e)–(f) of the upper bound of `lem:entropy` (`T2_DESIGN.md`, Section 6; torus paper
L364–381). From the per-cell count (`hcount`, proved in `CellCount.lean`) we obtain
`l 𝓗(ρ) ≤ C₀ + 6 ∫ log (1 + ‖D_x W_l‖) d(ν ⊗ β)` for every stationary lift `ρ` with marginal
`ν`. The constant `C₀ = log 4096 + 6 log 3` does not depend on `l`.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

lemma wordCM_toFun (w : List Bool) : (F.wordCM w).toFun = wordMap F w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    show (F.wordCM w).toFun ∘ (F.sel b).toFun = wordMap F (b :: w)
    rw [ih, wordMap, F.gen_eq_sel]

lemma derT_wordCM (w : List Bool) : (F.wordCM w).derT = F.wordDer w := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show fderiv ℝ (F.wordCM w).toFun x = F.wordDer w (tproj x)
    rw [wordDer_tproj, wordCM_toFun]

/-- `‖D_{W x} W⁻¹‖ ≤ 2 ‖D_x W‖` (sup norms, `|det| = 1`). -/
lemma norm_inv_derT_le (w : List Bool) (q : Torus) :
    ‖(F.wordCM w).inv.derT ((F.wordCM w).torusMap q)‖ ≤ 2 * ‖F.wordDer w q‖ := by
  set h := F.wordCM w
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hM : |(fderiv ℝ h.toFun x).det| = 1 := h.abs_det x
    have hright : (fderiv ℝ h.toFun x).comp (fderiv ℝ h.invFun (h.toFun x)) =
        ContinuousLinearMap.id ℝ R2 := by
      have := h.inv.fderiv_inv_comp (h.toFun x)
      simpa [ConservativeMap.inv, h.left_inv] using this
    show ‖fderiv ℝ h.invFun (h.toFun x)‖ ≤ 2 * ‖F.wordDer w (tproj x)‖
    rw [← F.derT_wordCM w]
    show ‖fderiv ℝ h.invFun (h.toFun x)‖ ≤ 2 * ‖fderiv ℝ h.toFun x‖
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have key := norm_le_two_mul_opNorm_mul_norm_apply _ hM (fderiv ℝ h.invFun (h.toFun x) u)
    have hid : fderiv ℝ h.toFun x (fderiv ℝ h.invFun (h.toFun x) u) = u := by
      have := congrArg (fun L : R2 →L[ℝ] R2 => L u) hright
      simpa using this
    rw [hid] at key
    exact key

/-- A continuous function on the compact bundle is integrable for every finite measure. -/
lemma integrable_of_continuous_bundle {g : Bundle → ℝ} (hg : Continuous g) (μ : Measure Bundle)
    [IsFiniteMeasure μ] : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable μ

lemma log_one_add_le (a b : ℝ) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ 2 * a) :
    Real.log (1 + b + 1) ≤ Real.log 3 + Real.log (1 + a) := by
  rw [← Real.log_mul (by norm_num) (by linarith)]
  exact Real.log_le_log (by linarith) (by linarith)

open Classical in
/-- **The finite-word entropy bound** (L364–381, before dividing by `l`), given the per-cell
count. -/
theorem finite_word_bound_of_count
    (hcount : ∀ (w : List Bool) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, ∀ z' : Bundle,
      Real.log (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w)
        (cellIdx j z')) ≤ Real.log 4096 + 6 * Real.log (1 + ‖(F.wordCM w).inv.derT z'.1‖ + ε))
    (ρ : Measure Bundle) (hρ : F.IsStationaryLift ρ) (l : ℕ) :
    l * walkEntropy F.1.bundleMap F.2.bundleMap ρ ≤
      (Real.log 4096 + 6 * Real.log 3) +
        6 * ∫ p, F.logOneAddNorm l p ∂((ρ.map Prod.fst).prod bernoulli) := by
  have : IsProbabilityMeasure ρ := hρ.1
  set C₀ := Real.log 4096 + 6 * Real.log 3 with hC₀
  set ν := ρ.map Prod.fst with hν
  have : IsProbabilityMeasure ν := inferInstance
  -- the per-word integral `I_w = ∫ log (1 + ‖D W‖) dν`
  set I : List Bool → ℝ := fun w => ∫ q, Real.log (1 + ‖F.wordDer w q‖) ∂ν with hI
  have hcontI : ∀ w : List Bool, Continuous fun q : Torus => Real.log (1 + ‖F.wordDer w q‖) :=
    fun w => ((continuous_const.add (F.continuous_wordDer w).norm)).log fun q =>
      (show (0 : ℝ) < 1 + ‖F.wordDer w q‖ by
        have := norm_nonneg (F.wordDer w q); linarith).ne'
  -- per-word bound, eventually in `j`
  have hword : ∀ w : List Bool, ∀ᶠ j in atTop,
      ∑ i', ((ρ.map (wordComp F.1.bundleMap F.2.bundleMap w)) (cellIdx j ⁻¹' {i'})).toReal *
        Real.log (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w) i') ≤
      C₀ + 6 * I w := by
    intro w
    filter_upwards [hcount w 1 one_pos] with j hj
    set W := wordComp F.1.bundleMap F.2.bundleMap w with hW
    set G := (F.wordCM w).inv with hG
    have hWm : Measurable W := by
      rw [hW, ← F.bundleMap_wordCM w]; exact (F.wordCM w).continuous_bundleMap.measurable
    set μw := ρ.map W with hμw
    have : IsProbabilityMeasure μw := inferInstance
    set a : _ → ℝ := fun i' => Real.log (preimageCount (cellIdx j) W i') with ha
    set g : Bundle → ℝ := fun z' => Real.log 4096 + 6 * Real.log (1 + ‖G.derT z'.1‖ + 1)
      with hg
    have hgc : Continuous g := by
      refine continuous_const.add (continuous_const.mul ?_)
      refine ((continuous_const.add ((G.continuous_derT.comp continuous_fst).norm)).add
        continuous_const).log fun z => ?_
      have := norm_nonneg (G.derT z.1)
      exact (show (0 : ℝ) < 1 + ‖G.derT z.1‖ + 1 by linarith).ne'
    have hsum : ∑ i', (μw (cellIdx j ⁻¹' {i'})).toReal * a i' =
        ∫ z', a (cellIdx j z') ∂μw := by
      rw [integral_eq_sum_cells μw (cellIdx j) (measurableSet_cellIdx j) _
        (integrable_comp_cell μw (cellIdx j) (measurableSet_cellIdx j) a)]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [setIntegral_comp_cell μw (cellIdx j) (measurableSet_cellIdx j) a i']
      rfl
    rw [hsum]
    calc ∫ z', a (cellIdx j z') ∂μw ≤ ∫ z', g z' ∂μw :=
          integral_mono (integrable_comp_cell μw (cellIdx j) (measurableSet_cellIdx j) a)
            (integrable_of_continuous_bundle hgc μw) fun z' => hj z'
      _ = ∫ z, g (W z) ∂ρ := integral_map hWm.aemeasurable hgc.aestronglyMeasurable
      _ ≤ ∫ z, (C₀ + 6 * Real.log (1 + ‖F.wordDer w z.1‖)) ∂ρ := by
          refine integral_mono (integrable_of_continuous_bundle (hgc.comp
            (by rw [hW, ← F.bundleMap_wordCM w]; exact (F.wordCM w).continuous_bundleMap)) ρ)
            (integrable_of_continuous_bundle (continuous_const.add (continuous_const.mul
              ((hcontI w).comp continuous_fst))) ρ) fun z => ?_
          have hW1 : (W z).1 = (F.wordCM w).torusMap z.1 := by
            rw [hW, ← F.bundleMap_wordCM w]; rfl
          simp only [hg, hW1, hC₀]
          have := log_one_add_le ‖F.wordDer w z.1‖ _ (norm_nonneg _) (norm_nonneg _)
            (F.norm_inv_derT_le w z.1)
          linarith
      _ = C₀ + 6 * I w := by
          have hc6 : Continuous fun z : Bundle => 6 * Real.log (1 + ‖F.wordDer w z.1‖) :=
            continuous_const.mul ((hcontI w).comp continuous_fst)
          rw [integral_add (integrable_const _) (integrable_of_continuous_bundle hc6 ρ),
            integral_const, integral_const_mul]
          simp only [probReal_univ, one_smul, hI, hν]
          rw [integral_map measurable_fst.aemeasurable (hcontI w).aestronglyMeasurable]
  -- the average over words, eventually in `j`
  have hall : ∀ᶠ j in atTop, ∀ w : Fin l → Bool,
      ∑ i', ((ρ.map (wordComp F.1.bundleMap F.2.bundleMap (List.ofFn w))) (cellIdx j ⁻¹' {i'})).toReal *
        Real.log (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap (List.ofFn w)) i')
        ≤ C₀ + 6 * I (List.ofFn w) :=
    Filter.eventually_all.mpr fun w => hword (List.ofFn w)
  -- the averaged right-hand side is the integral over `ν ⊗ β`
  have havg : (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool, (C₀ + 6 * I (List.ofFn w)) =
      C₀ + 6 * ∫ p, F.logOneAddNorm l p ∂(ν.prod bernoulli) := by
    obtain ⟨K, hK1, hK⟩ := F.exists_norm_derT_le
    have hbd : ∀ p, ‖F.logOneAddNorm l p‖ ≤ Real.log (1 + K ^ l) := by
      intro p
      have hn := F.norm_wordDer_le hK1 hK (prefixWord l p.2) p.1
      rw [length_prefixWord] at hn
      have h0 : 0 ≤ ‖F.wordDer (prefixWord l p.2) p.1‖ := norm_nonneg _
      unfold logOneAddNorm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by linarith) (by linarith)
    have hint : Integrable (F.logOneAddNorm l) (ν.prod bernoulli) :=
      Integrable.of_bound (F.measurable_logOneAddNorm l).aestronglyMeasurable _
        (Eventually.of_forall hbd)
    rw [integral_prod _ hint]
    have hinner : ∀ q : Torus, ∫ ω, F.logOneAddNorm l (q, ω) ∂bernoulli =
        (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool, Real.log (1 + ‖F.wordDer (List.ofFn w) q‖) :=
      fun q => integral_bernoulli_prefix l (fun w => Real.log (1 + ‖F.wordDer (List.ofFn w) q‖))
    simp_rw [hinner]
    have hintw : ∀ w : Fin l → Bool,
        Integrable (fun q : Torus => Real.log (1 + ‖F.wordDer (List.ofFn w) q‖)) ν :=
      fun w => (BoundedContinuousFunction.mkOfCompact ⟨_, hcontI (List.ofFn w)⟩).integrable ν
    rw [integral_const_mul, integral_finsetSum _ fun w _ => hintw w]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (2 : ℝ) ^ l ≠ 0 := by positivity
    simp only [hI]
    push_cast
    field_simp
  have hB : ∀ᶠ j in atTop, (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
      ∑ i', ((ρ.map (wordComp F.1.bundleEquiv F.2.bundleEquiv (List.ofFn w)))
        (cellIdx j ⁻¹' {i'})).toReal *
        Real.log (preimageCount (cellIdx j) (wordComp F.1.bundleEquiv F.2.bundleEquiv
          (List.ofFn w)) i') ≤ C₀ + 6 * ∫ p, F.logOneAddNorm l p ∂(ν.prod bernoulli) := by
    filter_upwards [hall] with j hj
    rw [← havg]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hj w) (by positivity)
  exact mul_walkEntropy_le_of_count F.1.bundleEquiv F.2.bundleEquiv ρ hρ.2 l cellIdx
    measurableSet_cellIdx (fun j => 1 / ((j : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j _ _ h => dist_le_of_cellIdx_eq j h) _ hB

end ConservativePair

end TorusEoA

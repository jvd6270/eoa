import TorusEoA.Reduce

/-!
# The last limit in the upper bound of `lem:entropy`

Torus paper, L380–381: "Divide by `l` and apply bounded convergence as `l → ∞`."

A bound `l 𝓗(ρ) ≤ C₀ + K ∫ log (1 + ‖D_x W_l‖) d(ν ⊗ β)` with `C₀` independent of `l`
gives `𝓗(ρ) ≤ K ∫ λ₊ d(ν ⊗ β)`. Since `‖D_x W_l‖ ≥ 1/2`, `log (1 + ‖D_x W_l‖)` differs from
`log ‖D_x W_l‖` by at most `log 3`. Hence `(1/l) log (1 + ‖D_x W_l‖) → λ₊` almost surely by
Kingman (`ae_tendsto_topRate`), with a uniform bound, and dominated convergence applies.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- `log (1 + ‖D_x W_l‖)`. -/
noncomputable def logOneAddNorm (l : ℕ) (p : Torus × (ℕ → Bool)) : ℝ :=
  Real.log (1 + ‖F.wordDer (prefixWord l p.2) p.1‖)

lemma measurable_logOneAddNorm (l : ℕ) : Measurable (F.logOneAddNorm l) := by
  have hG : Measurable fun q : Torus × (Fin l → Bool) =>
      Real.log (1 + ‖F.wordDer (List.ofFn q.2) q.1‖) :=
    measurable_from_prod_countable_left fun w => by
      have h1 := (F.continuous_wordDer (List.ofFn w)).norm.measurable
      exact Real.measurable_log.comp (measurable_const.add h1)
  show Measurable fun p : Torus × (ℕ → Bool) =>
    Real.log (1 + ‖F.wordDer (List.ofFn (prefixMap l p.2)) p.1‖)
  have h2 : Measurable fun p : Torus × (ℕ → Bool) => (p.1, prefixMap l p.2) :=
    measurable_fst.prodMk ((measurable_prefixMap l).comp measurable_snd)
  have h3 := hG.comp h2
  exact h3

/-- `0 ≤ log (1 + a) - log a ≤ log 3` for `a ≥ 1/2`. -/
lemma logOneAddNorm_sub_logNorm (l : ℕ) (p : Torus × (ℕ → Bool)) :
    0 ≤ F.logOneAddNorm l p - F.logNorm l p ∧
      F.logOneAddNorm l p - F.logNorm l p ≤ Real.log 3 := by
  unfold logOneAddNorm logNorm
  set a := ‖F.wordDer (prefixWord l p.2) p.1‖
  have ha : 1 / 2 ≤ a := half_le_norm_of_abs_det _ (F.abs_det_wordDer _ _)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  constructor
  · have := Real.log_le_log ha0 (by linarith : a ≤ 1 + a)
    linarith
  · have h1 := Real.log_le_log (by linarith : 0 < 1 + a) (by linarith : 1 + a ≤ 3 * a)
    rw [Real.log_mul (by norm_num) ha0.ne'] at h1
    linarith

lemma exists_abs_logOneAddNorm_div_le :
    ∃ B : ℝ, ∀ l p, |F.logOneAddNorm l p / l| ≤ B := by
  obtain ⟨C, hC⟩ := F.exists_abs_logNorm_le
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨|C| + Real.log 3, fun l p => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Nat.cast_zero, div_zero, abs_zero]
    positivity
  · have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl0 : (0 : ℝ) < l := by linarith
    obtain ⟨h1, h2⟩ := F.logOneAddNorm_sub_logNorm l p
    have h3 := abs_le.1 (hC l p)
    have hCl : C * l ≤ |C| * l := mul_le_mul_of_nonneg_right (le_abs_self C) hl0.le
    have h4 : Real.log 3 ≤ Real.log 3 * l := by nlinarith
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0, abs_le]
    constructor <;> nlinarith

lemma tendsto_logOneAddNorm_div (p : Torus × (ℕ → Bool))
    (hp : Tendsto (fun n : ℕ => F.logNorm n p / n) atTop (𝓝 (F.topRate p))) :
    Tendsto (fun l : ℕ => F.logOneAddNorm l p / l) atTop (𝓝 (F.topRate p)) := by
  have hdiff : Tendsto (fun l : ℕ => F.logOneAddNorm l p / l - F.logNorm l p / l) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun l => ?_) (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))
    obtain ⟨h1, h2⟩ := F.logOneAddNorm_sub_logNorm l p
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, abs_of_nonneg h1]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg l)
  have := hp.add hdiff
  rw [add_zero] at this
  refine this.congr fun l => ?_
  ring

/-- A finite-word entropy bound with a constant independent of `l` gives the upper bound of
`lem:entropy` (L380–381). -/
theorem entropyUpperBound_of_words (hK : KingmanStatement) (Kc C₀ : ℝ) (hKc : 0 < Kc)
    (hfin : ∀ ρ : MeasureTheory.Measure Bundle, F.IsStationaryLift ρ → ∀ l : ℕ, 1 ≤ l →
      l * walkEntropy F.1.bundleMap F.2.bundleMap ρ ≤
        C₀ + Kc * ∫ p, Real.log (1 + ‖F.wordDer (prefixWord l p.2) p.1‖)
          ∂((ρ.map Prod.fst).prod bernoulli)) :
    F.EntropyUpperBound := by
  refine ⟨Kc, hKc, fun ρ hρ => ?_⟩
  have := hρ.1
  set ν := ρ.map Prod.fst with hν_def
  have hν := F.isStationary_map_fst ρ hρ
  set μ := ν.prod bernoulli with hμ
  set H := walkEntropy F.1.bundleMap F.2.bundleMap ρ
  obtain ⟨B, hB⟩ := F.exists_abs_logOneAddNorm_div_le
  -- dominated convergence for `(1/l) log (1 + ‖D W_l‖)`
  have hdct : Tendsto (fun l : ℕ => ∫ p, F.logOneAddNorm l p / l ∂μ) atTop
      (𝓝 (∫ p, F.topRate p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun l => ((F.measurable_logOneAddNorm l).div_const _).aestronglyMeasurable)
      (integrable_const B) (fun l => ae_of_all _ fun p => ?_) ?_
    · rw [Real.norm_eq_abs]; exact hB l p
    · filter_upwards [F.ae_tendsto_topRate hK ν hν] with p hp
      exact F.tendsto_logOneAddNorm_div p hp
  have hlim : Tendsto (fun l : ℕ => C₀ / l + Kc * ∫ p, F.logOneAddNorm l p / l ∂μ) atTop
      (𝓝 (Kc * ∫ p, F.topRate p ∂μ)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat C₀).add (hdct.const_mul Kc)
    rwa [zero_add] at this
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h := hfin ρ hρ l hl
  rw [integral_div]
  change (l : ℝ) * H ≤ C₀ + Kc * ∫ p, F.logOneAddNorm l p ∂μ at h
  rw [show C₀ / l + Kc * ((∫ p, F.logOneAddNorm l p ∂μ) / l) =
      (C₀ + Kc * ∫ p, F.logOneAddNorm l p ∂μ) / l by ring, le_div_iff₀ hl0]
  linarith

end ConservativePair

end TorusEoA

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Frequently good points (prop:slow ⇒ the hypothesis of prop:returns)

If functions `g r ≤ 1` have integrals tending to `1` under a probability measure `ν`, then
`ν`-almost every point has `g r x ≥ 1/2` for infinitely many `r`. This passes from
`prop:slow` (`tendsto_integral_good`, an averaged statement) to the pointwise hypothesis
"`law(good) ≥ 1/2` for infinitely many `r` at `x`" of `prop:returns` (torus paper L1081).
-/

open MeasureTheory Filter

namespace TorusEoA

theorem ae_frequently_half_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (g : ℕ → X → ℝ) (hg : ∀ r x, g r x ≤ 1)
    (h : Tendsto (fun r => ∫ x, g r x ∂ν) atTop (nhds 1)) :
    ∀ᵐ x ∂ν, ∃ᶠ r in atTop, 1 / 2 ≤ g r x := by
  -- Eventually the integral is positive, hence `g r` is integrable.
  have hpos : ∀ᶠ r in atTop, (1 / 2 : ℝ) < ∫ x, g r x ∂ν :=
    h.eventually (lt_mem_nhds (by norm_num))
  -- Markov: `ν {g r < 1/2} ≤ 2 (1 - ∫ g r)`.
  have hmarkov : ∀ r, (1 / 2 : ℝ) < ∫ x, g r x ∂ν →
      ν.real {x | g r x < 1 / 2} ≤ 2 * (1 - ∫ x, g r x ∂ν) := by
    intro r hr
    have hint : Integrable (g r) ν := by
      by_contra hni
      rw [integral_undef hni] at hr
      norm_num at hr
    have hint' : Integrable (fun x => 1 - g r x) ν := (integrable_const 1).sub hint
    have hnn : 0 ≤ᵐ[ν] fun x => 1 - g r x := Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; linarith [hg r x]
    have hm := mul_meas_ge_le_integral_of_nonneg hnn hint' (1 / 2)
    have hsub : {x | g r x < 1 / 2} ⊆ {x | 1 / 2 ≤ 1 - g r x} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
    have hint1 : ∫ x, (1 - g r x) ∂ν = 1 - ∫ x, g r x ∂ν := by
      rw [integral_sub (integrable_const 1) hint]; simp
    have hle : ν.real {x | g r x < 1 / 2} ≤ ν.real {x | 1 / 2 ≤ 1 - g r x} :=
      measureReal_mono hsub
    rw [hint1] at hm
    linarith
  have hlim : Tendsto (fun r => 2 * (1 - ∫ x, g r x ∂ν)) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa using this.const_mul 2
  -- `ν.real {g r < 1/2} → 0`.
  have hA : Tendsto (fun r => ν.real {x | g r x < 1 / 2}) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => measureReal_nonneg) ?_ hlim
    filter_upwards [hpos] with r hr using hmarkov r hr
  -- The bad set `{x | ∀ᶠ r, g r x < 1/2}` is a countable union of null sets.
  rw [ae_iff]
  have hsub : {x | ¬ ∃ᶠ r in atTop, 1 / 2 ≤ g r x} ⊆
      ⋃ N : ℕ, ⋂ r ∈ Set.Ici N, {x | g r x < 1 / 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_frequently, not_le, eventually_atTop] at hx
    obtain ⟨N, hN⟩ := hx
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun r hr => hN r hr⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N => ?_)
  refine le_antisymm ?_ (zero_le)
  have hAe : Tendsto (fun r => ν {x | g r x < 1 / 2}) atTop (nhds 0) := by
    have := (ENNReal.tendsto_ofReal hA)
    simpa [ofReal_measureReal] using this
  refine ge_of_tendsto (hAe.comp (tendsto_add_atTop_iff_nat N |>.2 tendsto_id)) ?_
  refine Eventually.of_forall fun r => ?_
  exact measure_mono (Set.biInter_subset_of_mem (by simp : r + N ∈ Set.Ici N))

end TorusEoA

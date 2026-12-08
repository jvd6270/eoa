import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Relative entropy controls the total variation of a density

This file formalizes the first step of the proof of `lem:entropy` in
`Full proof the general case/expansion-and-stiffness-on-closed-surfaces.tex`
(the lower bound for the Furstenberg entropy, around lines 358–363).

The paper states, for `t ≥ 0`,
  `t log t - t + 1 ≥ (√t - 1)^2`,
and deduces by Cauchy–Schwarz that a density `r` of a probability measure
with respect to a probability measure `ρ` satisfies
  `∫ |r - 1| dρ ≤ 2 √(∫ r log r dρ)`.

We prove both statements. The integral version is stated directly for a
measurable, nonnegative, bounded function `r` with `∫ r dρ = 1`; in the paper
`r = r_h` is the Radon–Nikodym derivative of `ĥ_* ρ` with respect to `ρ`, which
is bounded by `1 / p_h`. Instead of the Cauchy–Schwarz inequality we use the
elementary bound `a b ≤ (l/2) a^2 + (1/(2l)) b^2` and optimize over `l > 0`.
-/

open MeasureTheory Real

namespace SurfacePaper

/-- `s log s ≥ s - 1` for `s ≥ 0` (with `log 0 = 0`). -/
lemma sub_one_le_mul_log {s : ℝ} (hs : 0 ≤ s) : s - 1 ≤ s * Real.log s := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at h1
    have h2 : s * (1 - s⁻¹) ≤ s * Real.log s :=
      mul_le_mul_of_nonneg_left (by linarith) h.le
    have h3 : s * (1 - s⁻¹) = s - 1 := by field_simp
    linarith

/-- The pointwise inequality of the paper: `(√t - 1)^2 ≤ t log t - t + 1`
for `t ≥ 0`. -/
theorem sq_sqrt_sub_one_le (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  set s := Real.sqrt t with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg t
  have hts : t = s ^ 2 := (Real.sq_sqrt ht).symm
  rw [hts, Real.log_pow]
  have key := sub_one_le_mul_log hs
  -- difference = 2 s (s log s - s + 1) ≥ 0
  have hprod : 0 ≤ s * (s * Real.log s - s + 1) := mul_nonneg hs (by linarith)
  push_cast
  nlinarith [hprod]

/-- AM–GM with a parameter. -/
lemma mul_le_param (a b l : ℝ) (hl : 0 < l) :
    a * b ≤ l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2 := by
  rw [← sub_nonneg]
  have h : l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2 - a * b = (l * a - b) ^ 2 / (2 * l) := by
    field_simp
    ring
  rw [h]
  positivity

/-- `|t - 1| ≤ (l/2)(√t - 1)^2 + (1/(2l))(√t + 1)^2` for `t ≥ 0`, `l > 0`. -/
lemma abs_sub_one_le_param {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) :
    |t - 1| ≤ l / 2 * (Real.sqrt t - 1) ^ 2 + 1 / (2 * l) * (Real.sqrt t + 1) ^ 2 := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hfac : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
    have := Real.sq_sqrt ht
    nlinarith [this]
  rw [hfac, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt t + 1)]
  have := mul_le_param |Real.sqrt t - 1| (Real.sqrt t + 1) l hl
  rwa [sq_abs] at this

/-- `(√t + 1)^2 ≤ 2 t + 2` for `t ≥ 0`. -/
lemma sq_sqrt_add_one_le {t : ℝ} (ht : 0 ≤ t) : (Real.sqrt t + 1) ^ 2 ≤ 2 * t + 2 := by
  have h := Real.sq_sqrt ht
  nlinarith [sq_nonneg (Real.sqrt t - 1)]

/-- A crude bound `|t log t| ≤ 1 + C^2` for `0 ≤ t ≤ C`. -/
lemma abs_mul_log_le {t C : ℝ} (ht : 0 ≤ t) (htC : t ≤ C) :
    |t * Real.log t| ≤ 1 + C ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp; positivity
  · have hlow := sub_one_le_mul_log ht
    have hup : t * Real.log t ≤ t * (t - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) ht
    rw [abs_le]
    constructor <;> nlinarith

section Integral

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]

/-- **Total variation bound** (the integral form used in `lem:entropy`).
If `r ≥ 0` is measurable, bounded, and `∫ r dρ = 1` for a probability measure `ρ`,
then `∫ |r - 1| dρ ≤ 2 √(∫ r log r dρ)`. -/
theorem integral_abs_sub_one_le (r : α → ℝ) (hr_meas : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (C : ℝ) (hr_bdd : ∀ x, r x ≤ C)
    (hr_int : ∫ x, r x ∂ρ = 1) :
    ∫ x, |r x - 1| ∂ρ ≤ 2 * Real.sqrt (∫ x, r x * Real.log (r x) ∂ρ) := by
  -- integrability of the bounded measurable functions involved
  haveI : Nonempty α := Measure.nonempty_of_neZero ρ
  have hC : 0 ≤ C := (hr_nonneg (Classical.arbitrary α)).trans (hr_bdd _)
  have int_bdd : ∀ {f : α → ℝ}, Measurable f → (∀ x, |f x| ≤ (2 + C) ^ 2) →
      Integrable f ρ := fun hf hb =>
    (integrable_const ((2 + C) ^ 2)).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
  have hsq_meas : Measurable fun x => Real.sqrt (r x) := hr_meas.sqrt
  have hsq_le : ∀ x, Real.sqrt (r x) ≤ 1 + C := fun x => by
    have := sq_sqrt_add_one_le (hr_nonneg x)
    nlinarith [Real.sqrt_nonneg (r x), hr_bdd x]
  have hr_i : Integrable r ρ := int_bdd hr_meas fun x => by
    rw [abs_of_nonneg (hr_nonneg x)]; nlinarith [hr_bdd x, hr_nonneg x]
  have hlog_i : Integrable (fun x => r x * Real.log (r x)) ρ :=
    int_bdd (hr_meas.mul hr_meas.log) fun x => by
      have := abs_mul_log_le (hr_nonneg x) (hr_bdd x); nlinarith
  have hm_i : Integrable (fun x => (Real.sqrt (r x) - 1) ^ 2) ρ :=
    int_bdd ((hsq_meas.sub measurable_const).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h0 := Real.sqrt_nonneg (r x); have h1 := hsq_le x; nlinarith
  have hp_i : Integrable (fun x => (Real.sqrt (r x) + 1) ^ 2) ρ :=
    int_bdd ((hsq_meas.add measurable_const).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h0 := Real.sqrt_nonneg (r x); have h1 := hsq_le x; nlinarith
  set K := ∫ x, r x * Real.log (r x) ∂ρ with hK
  -- ∫ (√r - 1)^2 ≤ K
  have hM : ∫ x, (Real.sqrt (r x) - 1) ^ 2 ∂ρ ≤ K := by
    have h1 : ∫ x, (Real.sqrt (r x) - 1) ^ 2 ∂ρ ≤
        ∫ x, (r x * Real.log (r x) - r x + 1) ∂ρ :=
      integral_mono hm_i ((hlog_i.sub hr_i).add (integrable_const 1))
        fun x => sq_sqrt_sub_one_le (r x) (hr_nonneg x)
    have hA : Integrable (fun x => r x * Real.log (r x) - r x) ρ := hlog_i.sub hr_i
    have e1 : ∫ x, (r x * Real.log (r x) - r x + 1) ∂ρ =
        ∫ x, (r x * Real.log (r x) - r x) ∂ρ + ∫ _x, (1 : ℝ) ∂ρ :=
      integral_add hA (integrable_const 1)
    have e2 : ∫ x, (r x * Real.log (r x) - r x) ∂ρ =
        ∫ x, r x * Real.log (r x) ∂ρ - ∫ x, r x ∂ρ := integral_sub hlog_i hr_i
    have e3 : ∫ _x, (1 : ℝ) ∂ρ = 1 := by simp
    linarith
  have hM0 : 0 ≤ ∫ x, (Real.sqrt (r x) - 1) ^ 2 ∂ρ :=
    integral_nonneg fun x => sq_nonneg _
  have hK0 : 0 ≤ K := hM0.trans hM
  -- ∫ (√r + 1)^2 ≤ 4
  have hP : ∫ x, (Real.sqrt (r x) + 1) ^ 2 ∂ρ ≤ 4 := by
    have h1 : ∫ x, (Real.sqrt (r x) + 1) ^ 2 ∂ρ ≤ ∫ x, (2 * r x + 2) ∂ρ :=
      integral_mono hp_i ((hr_i.const_mul 2).add (integrable_const 2))
        fun x => sq_sqrt_add_one_le (hr_nonneg x)
    have e1 : ∫ x, (2 * r x + 2) ∂ρ = ∫ x, 2 * r x ∂ρ + ∫ _x, (2 : ℝ) ∂ρ :=
      integral_add (hr_i.const_mul 2) (integrable_const 2)
    have e2 : ∫ x, 2 * r x ∂ρ = 2 * ∫ x, r x ∂ρ := integral_const_mul 2 r
    have e3 : ∫ _x, (2 : ℝ) ∂ρ = 2 := by simp
    linarith
  -- the parametric bound: for every l > 0, ∫ |r - 1| ≤ l K / 2 + 2 / l
  have habs_i : Integrable (fun x => |r x - 1|) ρ := (hr_i.sub (integrable_const 1)).abs
  have hparam : ∀ l : ℝ, 0 < l → ∫ x, |r x - 1| ∂ρ ≤ l / 2 * K + 2 / l := by
    intro l hl
    have h1 : ∫ x, |r x - 1| ∂ρ ≤ ∫ x, (l / 2 * (Real.sqrt (r x) - 1) ^ 2 +
        1 / (2 * l) * (Real.sqrt (r x) + 1) ^ 2) ∂ρ :=
      integral_mono habs_i ((hm_i.const_mul _).add (hp_i.const_mul _))
        fun x => abs_sub_one_le_param (hr_nonneg x) hl
    have e1 : ∫ x, (l / 2 * (Real.sqrt (r x) - 1) ^ 2 +
        1 / (2 * l) * (Real.sqrt (r x) + 1) ^ 2) ∂ρ =
        ∫ x, l / 2 * (Real.sqrt (r x) - 1) ^ 2 ∂ρ +
        ∫ x, 1 / (2 * l) * (Real.sqrt (r x) + 1) ^ 2 ∂ρ :=
      integral_add (hm_i.const_mul _) (hp_i.const_mul _)
    have e2 : ∫ x, l / 2 * (Real.sqrt (r x) - 1) ^ 2 ∂ρ =
        l / 2 * ∫ x, (Real.sqrt (r x) - 1) ^ 2 ∂ρ := integral_const_mul _ _
    have e3 : ∫ x, 1 / (2 * l) * (Real.sqrt (r x) + 1) ^ 2 ∂ρ =
        1 / (2 * l) * ∫ x, (Real.sqrt (r x) + 1) ^ 2 ∂ρ := integral_const_mul _ _
    have hA : l / 2 * ∫ x, (Real.sqrt (r x) - 1) ^ 2 ∂ρ ≤ l / 2 * K :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    have hB : 1 / (2 * l) * ∫ x, (Real.sqrt (r x) + 1) ^ 2 ∂ρ ≤ 1 / (2 * l) * 4 :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have hC' : 1 / (2 * l) * 4 = 2 / l := by field_simp; ring
    linarith
  -- optimize over l
  rcases hK0.eq_or_lt with hK0' | hKpos
  · -- K = 0: the integral is ≤ ε for every ε > 0
    rw [← hK0', Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hparam (2 / ε) (by positivity)
    have h2 : 2 / (2 / ε) = ε := by field_simp
    rw [← hK0', mul_zero, zero_add, h2] at h
    linarith
  · -- K > 0: take l = 2 / √K
    set s := Real.sqrt K with hs_def
    have hs : 0 < s := Real.sqrt_pos.mpr hKpos
    have h := hparam (2 / s) (by positivity)
    have hKs : K = s ^ 2 := (Real.sq_sqrt hKpos.le).symm
    have heq : 2 / s / 2 * K + 2 / (2 / s) = 2 * s := by
      rw [hKs]; field_simp; ring
    linarith

end Integral

end SurfacePaper

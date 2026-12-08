import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Differentiation on balls with a growth bound (`lem:diff`, `eq:sampleavg`)

Torus paper, L1195–1240. A Lebesgue differentiation theorem restricted to balls `B(x, ρ)`
satisfying `ν(B(x, 5ρ)) ≤ C ν(B(x, ρ))`, valid for an arbitrary finite Borel measure on a
(separable) metric space. No doubling hypothesis on `ν` is needed: the maximal inequality is
proved only for "good" balls, using the Vitali `5r`-covering lemma.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace BoundedContinuousFunction

namespace TorusEoA

section Differentiation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Centers of good balls (radius in `(0,1]`, `ν(5B) ≤ C ν(B)`) on which the average of `f`
exceeds `a`. -/
def goodMaxSet (ν : Measure X) (C : ENNReal) (f : X → ENNReal) (a : ENNReal) : Set X :=
  {x | ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ν (closedBall x (5 * ρ)) ≤ C * ν (closedBall x ρ) ∧
    a * ν (closedBall x ρ) < ∫⁻ y in closedBall x ρ, f y ∂ν}

/-- **Maximal inequality restricted to good balls.** -/
theorem measure_goodMaxSet_le [SeparableSpace X] (ν : Measure X) (C : ENNReal)
    (f : X → ENNReal) (a : ENNReal) (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    ν (goodMaxSet ν C f a) ≤ C * ((∫⁻ y, f y ∂ν) / a) := by
  classical
  let t : Set (X × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ 1 ∧
    ν (closedBall p.1 (5 * p.2)) ≤ C * ν (closedBall p.1 p.2) ∧
    a * ν (closedBall p.1 p.2) < ∫⁻ y in closedBall p.1 p.2, f y ∂ν}
  obtain ⟨u, ut, udisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t Prod.fst Prod.snd 1
      (fun p hp => hp.2.1) 5 (by norm_num)
  have ucount : u.Countable := udisj.countable_of_nonempty_interior fun p hp =>
    ⟨p.1, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ (ut hp).1)⟩
  have hsub : goodMaxSet ν C f a ⊆ ⋃ p ∈ u, closedBall p.1 (5 * p.2) := by
    rintro x ⟨ρ, hρ, hρ1, hgrow, hbig⟩
    obtain ⟨b, hb, hbsub⟩ := hcov (x, ρ) ⟨hρ, hρ1, hgrow, hbig⟩
    exact mem_biUnion hb (hbsub (mem_closedBall_self hρ.le))
  have hball : ∀ p ∈ u, ν (closedBall p.1 (5 * p.2)) ≤
      C * ((∫⁻ y in closedBall p.1 p.2, f y ∂ν) * a⁻¹) := by
    intro p hp
    obtain ⟨-, -, hgrow, hbig⟩ := ut hp
    refine hgrow.trans (mul_le_mul_right ?_ _)
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inl ha'), mul_comm]
    exact hbig.le
  have hsum : ∑' p : u, ∫⁻ y in closedBall p.1.1 p.1.2, f y ∂ν ≤ ∫⁻ y, f y ∂ν := by
    rw [← lintegral_biUnion ucount (fun p _ => measurableSet_closedBall) udisj]
    exact setLIntegral_le_lintegral _ _
  calc ν (goodMaxSet ν C f a) ≤ ν (⋃ p ∈ u, closedBall p.1 (5 * p.2)) := measure_mono hsub
    _ ≤ ∑' p : u, ν (closedBall p.1.1 (5 * p.1.2)) := measure_biUnion_le ν ucount _
    _ ≤ ∑' p : u, C * ((∫⁻ y in closedBall p.1.1 p.1.2, f y ∂ν) * a⁻¹) :=
        tsum_le_tsum fun p => hball p.1 p.2
    _ = C * ((∑' p : u, ∫⁻ y in closedBall p.1.1 p.1.2, f y ∂ν) * a⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ C * ((∫⁻ y, f y ∂ν) / a) := by
        rw [div_eq_mul_inv]
        gcongr

/-- Points admitting a sequence of radii with the growth bound along which the mean
oscillation is frequently larger than `3a`. -/
def oscBadSet (ν : Measure X) (C : ENNReal) (u : X → ℝ) (a : ℝ) : Set X :=
  {x | ∃ R : ℕ → ℝ, (∀ r, 0 < R r) ∧ Tendsto R atTop (𝓝 0) ∧
    (∀ r, ν (closedBall x (32 * R r)) ≤ C * ν (closedBall x (R r))) ∧
    ∃ᶠ r in atTop, 3 * a < (ν (closedBall x (4 * R r))).toReal⁻¹ *
      ∫ y in closedBall x (4 * R r), |u y - u x| ∂ν}

theorem oscBadSet_subset (ν : Measure X) [IsFiniteMeasure ν] (C : ENNReal) (u : X → ℝ)
    (hu : Integrable u ν) (g : X →ᵇ ℝ) (a : ℝ) (ha : 0 < a) :
    oscBadSet ν C u a ⊆ {x | ENNReal.ofReal a ≤ ‖u x - g x‖ₑ} ∪
      goodMaxSet ν C (fun y => ‖u y - g y‖ₑ) (ENNReal.ofReal a) := by
  rintro x ⟨R, hRpos, hR0, hgrow, hfreq⟩
  by_cases hx : ENNReal.ofReal a ≤ ‖u x - g x‖ₑ
  · exact Or.inl hx
  right
  have hux : |u x - g x| < a := by
    rw [not_le, ← ofReal_norm, Real.norm_eq_abs] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff ha).1 hx
  obtain ⟨η, hη, hgη⟩ := Metric.continuous_iff.1 g.continuous x a ha
  have hev : ∀ᶠ r in atTop, 4 * R r < min η 1 := by
    have : Tendsto (fun r => 4 * R r) atTop (𝓝 0) := by simpa using hR0.const_mul 4
    exact this.eventually (gt_mem_nhds (lt_min hη one_pos))
  obtain ⟨r, hosc, hsmall⟩ := (hfreq.and_eventually hev).exists
  have hRr := hRpos r
  set ρ := 4 * R r with hρ
  set m := (ν (closedBall x ρ)).toReal with hm_def
  have hm : 0 < m := by
    by_contra hcon
    have h0 : m = 0 := le_antisymm (not_lt.1 hcon) ENNReal.toReal_nonneg
    rw [h0, inv_zero, zero_mul] at hosc
    linarith
  have hosc' : 3 * a * m < ∫ y in closedBall x ρ, |u y - u x| ∂ν := by
    have := mul_lt_mul_of_pos_left hosc hm
    rw [mul_inv_cancel_left₀ hm.ne'] at this
    linarith
  have hu1 : Integrable (fun y => |u y - g y|) ν := (hu.sub (g.integrable ν)).abs
  have hg1 : Integrable (fun y => |g y - g x|) ν := ((g.integrable ν).sub (integrable_const _)).abs
  have hmono : ∫ y in closedBall x ρ, |u y - u x| ∂ν ≤
      ∫ y in closedBall x ρ, (|u y - g y| + |g y - g x| + |g x - u x|) ∂ν := by
    refine setIntegral_mono_on (hu.sub (integrable_const _)).abs.integrableOn
      ((hu1.add hg1).add (integrable_const _)).integrableOn measurableSet_closedBall
      fun y _ => ?_
    have h1 := abs_sub_le (u y) (g y) (u x)
    have h2 := abs_sub_le (g y) (g x) (u x)
    linarith
  have h12 : Integrable (fun y => |u y - g y| + |g y - g x|) ν := hu1.add hg1
  have e1 : ∫ y in closedBall x ρ, (|u y - g y| + |g y - g x| + |g x - u x|) ∂ν =
      (∫ y in closedBall x ρ, (|u y - g y| + |g y - g x|) ∂ν) +
        ∫ y in closedBall x ρ, |g x - u x| ∂ν :=
    integral_add h12.integrableOn (integrable_const _)
  have e2 : ∫ y in closedBall x ρ, (|u y - g y| + |g y - g x|) ∂ν =
      (∫ y in closedBall x ρ, |u y - g y| ∂ν) + ∫ y in closedBall x ρ, |g y - g x| ∂ν :=
    integral_add hu1.integrableOn hg1.integrableOn
  rw [e1, e2, setIntegral_const, smul_eq_mul] at hmono
  have hI2 : ∫ y in closedBall x ρ, |g y - g x| ∂ν ≤ ∫ y in closedBall x ρ, a ∂ν := by
    refine setIntegral_mono_on hg1.integrableOn (integrable_const a) measurableSet_closedBall
      fun y hy => ?_
    rw [← Real.dist_eq]
    refine (hgη y (lt_of_le_of_lt (mem_closedBall.1 hy) ?_)).le
    exact lt_of_lt_of_le hsmall (min_le_left _ _)
  rw [setIntegral_const, smul_eq_mul] at hI2
  have hreal : ν.real (closedBall x ρ) = m := rfl
  rw [hreal] at hmono hI2
  have h3 : m * |g x - u x| ≤ m * a := by
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hux.le hm.le
  have hI1 : a * m < ∫ y in closedBall x ρ, |u y - g y| ∂ν := by nlinarith
  refine ⟨ρ, by positivity, ?_, ?_, ?_⟩
  · have := min_le_right η 1
    linarith
  · calc ν (closedBall x (5 * ρ)) ≤ ν (closedBall x (32 * R r)) :=
          measure_mono (closedBall_subset_closedBall (by linarith))
      _ ≤ C * ν (closedBall x (R r)) := hgrow r
      _ ≤ C * ν (closedBall x ρ) := by
          gcongr
          linarith
  · have hlhs : ENNReal.ofReal a * ν (closedBall x ρ) = ENNReal.ofReal (a * m) := by
      rw [ENNReal.ofReal_mul ha.le, hm_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hI : Integrable (fun y => u y - g y) ν := hu.sub (g.integrable ν)
    have hrhs : ∫⁻ y in closedBall x ρ, ‖u y - g y‖ₑ ∂ν =
        ENNReal.ofReal (∫ y in closedBall x ρ, |u y - g y| ∂ν) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hI.integrableOn]
      simp only [Real.norm_eq_abs]
    rw [hlhs, hrhs, ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
    exact hI1

theorem measure_oscBadSet_eq_zero [CompactSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (C : ENNReal) (hC : C ≠ ⊤) (u : X → ℝ) (hu : Integrable u ν) (a : ℝ) (ha : 0 < a) :
    ν (oscBadSet ν C u a) = 0 := by
  have ha0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hbound : ∀ n : ℕ, ν (oscBadSet ν C u a) ≤ (n : ENNReal)⁻¹ / ENNReal.ofReal a +
      C * ((n : ENNReal)⁻¹ / ENNReal.ofReal a) := by
    intro n
    obtain ⟨g, hg, -⟩ := hu.exists_boundedContinuous_lintegral_sub_le
      (ε := (n : ENNReal)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    have hmeas : AEMeasurable (fun y => ‖u y - g y‖ₑ) ν :=
      (hu.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable).eNorm
    calc ν (oscBadSet ν C u a)
        ≤ ν ({x | ENNReal.ofReal a ≤ ‖u x - g x‖ₑ} ∪
            goodMaxSet ν C (fun y => ‖u y - g y‖ₑ) (ENNReal.ofReal a)) :=
          measure_mono (oscBadSet_subset ν C u hu g a ha)
      _ ≤ ν {x | ENNReal.ofReal a ≤ ‖u x - g x‖ₑ} +
            ν (goodMaxSet ν C (fun y => ‖u y - g y‖ₑ) (ENNReal.ofReal a)) :=
          measure_union_le _ _
      _ ≤ _ := by
          gcongr
          · exact (meas_ge_le_lintegral_div hmeas ha0 ENNReal.ofReal_ne_top).trans (by gcongr)
          · exact (measure_goodMaxSet_le ν C _ _ ha0 ENNReal.ofReal_ne_top).trans (by gcongr)
  have h1 := ENNReal.Tendsto.div_const ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr ha0 : (0 : ENNReal) ≠ 0 ∨ ENNReal.ofReal a ≠ 0)
  have htend := h1.add (ENNReal.Tendsto.const_mul h1 (Or.inr hC))
  have := ge_of_tendsto' htend hbound
  simpa using this

end Differentiation

/-- **`lem:diff`.** For an integrable `u`, at `ν`-almost every `x`, the mean oscillation of `u`
over balls `B(x, 4R)` with the growth bound `ν(B(x,32R)) ≤ C ν(B(x,R))` tends to zero as
`R → 0`, along any such radii. -/
theorem ae_tendsto_mean_osc {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ν]
    (C : ENNReal) (hC : C ≠ ⊤) (u : X → ℝ) (hu : MeasureTheory.Integrable u ν) :
    ∀ᵐ x ∂ν, ∀ R : ℕ → ℝ, (∀ r, 0 < R r) → Filter.Tendsto R Filter.atTop (nhds 0) →
      (∀ r, 0 < ν (Metric.closedBall x (32 * R r)) ∧
        ν (Metric.closedBall x (32 * R r)) ≤ C * ν (Metric.closedBall x (R r))) →
      Filter.Tendsto (fun r => (ν (Metric.closedBall x (4 * R r))).toReal⁻¹ *
        ∫ y in Metric.closedBall x (4 * R r), |u y - u x| ∂ν) Filter.atTop (nhds 0) := by
  have hnull : ∀ k : ℕ, ν (oscBadSet ν C u (1 / ((k : ℝ) + 1))) = 0 := fun k =>
    measure_oscBadSet_eq_zero ν C hC u hu _ (by positivity)
  have hae : ∀ᵐ x ∂ν, ∀ k : ℕ, x ∉ oscBadSet ν C u (1 / ((k : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro k
    exact ae_iff.2 (measure_mono_null (fun x hx => not_not.1 hx) (hnull k))
  filter_upwards [hae] with x hx R hRpos hR0 hgrow
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun r => hb.trans_le
    (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y => abs_nonneg _)),
    fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < b / 3)
  have hnf : ¬ ∃ᶠ r in atTop, 3 * (1 / ((k : ℝ) + 1)) <
      (ν (closedBall x (4 * R r))).toReal⁻¹ * ∫ y in closedBall x (4 * R r), |u y - u x| ∂ν :=
    fun hf => hx k ⟨R, hRpos, hR0, fun r => (hgrow r).2, hf⟩
  rw [not_frequently] at hnf
  filter_upwards [hnf] with r hr
  have hr' := not_lt.1 hr
  linarith

/-- **(eq:sampleavg).** Averages over any measurable `E ⊆ B(x, 4R)` of mass `ν(B(x,R))` are
controlled by the mean oscillation on `B(x, 4R)`. -/
theorem abs_setAverage_sub_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ν] (C : ENNReal) (hC : C ≠ ⊤)
    (u : X → ℝ) (hu : MeasureTheory.Integrable u ν) (x : X) (R : ℝ) (hR : 0 < R)
    (hgrow : 0 < ν (Metric.closedBall x (32 * R)) ∧
      ν (Metric.closedBall x (32 * R)) ≤ C * ν (Metric.closedBall x R))
    (E : Set X) (hEsub : E ⊆ Metric.closedBall x (4 * R))
    (hEm : ν E = ν (Metric.closedBall x R)) :
    |(ν E).toReal⁻¹ * ∫ y in E, u y ∂ν - u x| ≤
      C.toReal * ((ν (Metric.closedBall x (4 * R))).toReal⁻¹ *
        ∫ y in Metric.closedBall x (4 * R), |u y - u x| ∂ν) := by
  set e := (ν E).toReal with he_def
  set b := (ν (closedBall x (4 * R))).toReal with hb_def
  have hEpos : 0 < ν E := by
    rw [hEm]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := hgrow.2
    rw [h0, mul_zero] at this
    exact hgrow.1.ne' (le_antisymm this bot_le)
  have he : 0 < e := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)
  have heb : e ≤ b := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hEsub)
  have hb : 0 < b := he.trans_le heb
  have hbC : b ≤ C.toReal * e := by
    rw [he_def, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hC (measure_ne_top _ _)) ?_
    rw [hEm]
    exact (measure_mono (closedBall_subset_closedBall (by linarith))).trans hgrow.2
  have hint : IntegrableOn (fun y => u y - u x) E ν := (hu.sub (integrable_const _)).integrableOn
  have hI : 0 ≤ ∫ y in closedBall x (4 * R), |u y - u x| ∂ν :=
    setIntegral_nonneg measurableSet_closedBall fun y _ => abs_nonneg _
  have key : e⁻¹ * ∫ y in E, u y ∂ν - u x = e⁻¹ * ∫ y in E, (u y - u x) ∂ν := by
    rw [integral_sub hu.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
      Measure.real]
    field_simp
    rw [he_def]
    ring
  rw [key, abs_mul, abs_of_pos (inv_pos.2 he)]
  have h1 : |∫ y in E, (u y - u x) ∂ν| ≤ ∫ y in closedBall x (4 * R), |u y - u x| ∂ν := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_set (hu.sub (integrable_const _)).abs.integrableOn
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall hEsub)
  have h2 : e⁻¹ ≤ C.toReal * b⁻¹ := by
    rw [← sub_nonneg]
    have : C.toReal * b⁻¹ - e⁻¹ = (C.toReal * e - b) / (b * e) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  calc e⁻¹ * |∫ y in E, (u y - u x) ∂ν|
      ≤ e⁻¹ * ∫ y in closedBall x (4 * R), |u y - u x| ∂ν :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 he.le)
    _ ≤ (C.toReal * b⁻¹) * ∫ y in closedBall x (4 * R), |u y - u x| ∂ν :=
        mul_le_mul_of_nonneg_right h2 hI
    _ = _ := by ring

end TorusEoA

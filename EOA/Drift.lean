import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# A finite-alphabet criterion for uniform growth

This extends the stationary-measure argument in DeWitt's `TorusEoA.Stationary`
to arbitrary finite alphabets. The state space can be a nontrivial bundle.
The observable `g` is the expected one-step gain at the current state.
The occupation measure samples the *inputs* to the first `n` steps.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace EOA

variable {ι Z : Type*} [Fintype ι]

/-- Transition operator for independent uniform choices of a generator. -/
def oneStep (T : ι → Z → Z) (f : Z → ℝ) (z : Z) : ℝ :=
  (∑ i, f (T i z)) / (Fintype.card ι : ℝ)

/-- Expected sum of the first `n` gains, with no division by the elapsed time. -/
def totalDrift (T : ι → Z → Z) (g : Z → ℝ) (n : ℕ) (z : Z) : ℝ :=
  ∑ j ∈ Finset.range n, (oneStep T)^[j] g z

/-- A single block length and a strictly positive margin work for all states. -/
def UniformDrift (T : ι → Z → Z) (g : Z → ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, c ≤ totalDrift T g n z

/-- Stationarity tested on continuous real functions. -/
def Stationary [TopologicalSpace Z] [MeasurableSpace Z] (T : ι → Z → Z)
    (μ : Measure Z) : Prop :=
  ∀ f : Z → ℝ, Continuous f → (∫ z, oneStep T f z ∂μ) = ∫ z, f z ∂μ

@[simp] theorem totalDrift_zero (T : ι → Z → Z) (g : Z → ℝ) (z : Z) :
    totalDrift T g 0 z = 0 := by simp [totalDrift]

theorem totalDrift_succ (T : ι → Z → Z) (g : Z → ℝ) (n : ℕ) (z : Z) :
    totalDrift T g (n + 1) z = g z + oneStep T (totalDrift T g n) z := by
  unfold totalDrift
  rw [Finset.sum_range_succ', add_comm]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply']
  unfold oneStep
  rw [← Finset.sum_div, Finset.sum_comm]

section Continuity

variable [TopologicalSpace Z] {T : ι → Z → Z} {g : Z → ℝ}

theorem oneStep_continuous (hT : ∀ i, Continuous (T i)) (hg : Continuous g) :
    Continuous (oneStep T g) :=
  (continuous_finsetSum _ fun i _ => hg.comp (hT i)).div_const _

theorem totalDrift_continuous (hT : ∀ i, Continuous (T i)) (hg : Continuous g) (n : ℕ) :
    Continuous (totalDrift T g n) := by
  induction n with
  | zero => simpa only [show totalDrift T g 0 = fun _ => 0 from funext (totalDrift_zero T g)]
      using (continuous_const : Continuous (fun _ : Z => (0 : ℝ)))
  | succ n ih =>
    simp_rw [show totalDrift T g (n + 1) = fun z => g z + oneStep T (totalDrift T g n) z
      from funext (totalDrift_succ T g n)]
    exact hg.add (oneStep_continuous hT ih)

end Continuity

variable [Nonempty ι] [MeasurableSpace Z]

/-- The law at time `n`, constructed by conditioning on the first letter. -/
private def endpoint (T : ι → Z → Z) : ℕ → Z → Measure Z
  | 0, z => Measure.dirac z
  | n + 1, z => (Fintype.card ι : ENNReal)⁻¹ • ∑ i, endpoint T n (T i z)

private instance endpoint_prob (T : ι → Z → Z) (n : ℕ) (z : Z) :
    IsProbabilityMeasure (endpoint T n z) := by
  induction n generalizing z with
  | zero => rw [endpoint]; infer_instance
  | succ n ih =>
    have h : ∀ x, endpoint T n x Set.univ = 1 := fun x => (ih x).measure_univ
    constructor
    simp [endpoint, h]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

/-- Averaging the laws at times zero through `n` ensures a nonzero denominator. -/
private def occupation (T : ι → Z → Z) (n : ℕ) (z : Z) : ProbabilityMeasure Z :=
  ⟨((n + 1 : ℕ) : ENNReal)⁻¹ • ∑ j ∈ Finset.range (n + 1), endpoint T j z, by
    constructor
    simp only [smul_apply, sum_apply, measure_univ, smul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast n.succ_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

variable [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [BorelSpace Z]
  {T : ι → Z → Z} {g : Z → ℝ}

omit [T2Space Z] in
private theorem compact_integrable (hg : Continuous g) (μ : Measure Z)
    [IsFiniteMeasure μ] : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable μ

private theorem integral_endpoint (T : ι → Z → Z) (hg : Continuous g) (n : ℕ) (z : Z) :
    (∫ x, g x ∂endpoint T n z) = (oneStep T)^[n] g z := by
  induction n generalizing z with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [endpoint, integral_smul_measure, integral_finsetSum_measure
      (fun i _ => compact_integrable hg (endpoint T n (T i z))),
      Function.iterate_succ_apply', oneStep]
    simp only [ih, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      div_eq_inv_mul]

private theorem integral_occupation (T : ι → Z → Z) (hg : Continuous g) (n : ℕ) (z : Z) :
    (∫ x, g x ∂(occupation T n z : Measure Z)) =
      totalDrift T g (n + 1) z / ((n : ℝ) + 1) := by
  unfold occupation
  rw [ProbabilityMeasure.coe_mk, integral_smul_measure, integral_finsetSum_measure
      (fun j _ => compact_integrable hg (endpoint T j z))]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_succ]
  simp only [integral_endpoint T hg, smul_eq_mul, totalDrift, div_eq_inv_mul]

omit [Nonempty ι] [T2Space Z] in
/-- Under a stationary probability the expected gain is exactly linear in time. -/
theorem Stationary.integral_totalDrift {μ : Measure Z} [IsProbabilityMeasure μ]
    (hμ : Stationary T μ) (hT : ∀ i, Continuous (T i)) (hg : Continuous g) (n : ℕ) :
    (∫ z, totalDrift T g n z ∂μ) = (n : ℝ) * ∫ z, g z ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := totalDrift_continuous hT hg n
    simp_rw [totalDrift_succ]
    rw [integral_add (compact_integrable hg μ)
      (compact_integrable (oneStep_continuous hT hc) μ), hμ _ hc, ih, Nat.cast_succ]
    ring

/-- The two boundary terms in the telescoping sum are the only stationarity error. -/
private theorem occupation_defect (hT : ∀ i, Continuous (T i)) (hg : Continuous g)
    (n : ℕ) (z : Z) :
    (∫ x, oneStep T g x ∂(occupation T n z : Measure Z)) -
      (∫ x, g x ∂(occupation T n z : Measure Z)) =
      ((oneStep T)^[n + 1] g z - g z) / ((n : ℝ) + 1) := by
  rw [integral_occupation T (oneStep_continuous hT hg), integral_occupation T hg,
    ← sub_div, totalDrift, totalDrift, ← Finset.sum_sub_distrib]
  congr 1
  simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using
    Finset.sum_range_sub (fun j => (oneStep T)^[j] g z) (n + 1)

private theorem defect_tendsto (hT : ∀ i, Continuous (T i)) (hg : Continuous g)
    (z : ℕ → Z) :
    Tendsto (fun n => (∫ x, oneStep T g x ∂(occupation T n (z n) : Measure Z)) -
      (∫ x, g x ∂(occupation T n (z n) : Measure Z))) atTop (𝓝 0) := by
  let f := BoundedContinuousFunction.mkOfCompact (⟨g, hg⟩ : C(Z, ℝ))
  have bound : ∀ n x, |(oneStep T)^[n] g x| ≤ ‖f‖ := by
    intro n x
    rw [← integral_endpoint T hg n x, ← Real.norm_eq_abs]
    simpa using (norm_integral_le_of_norm_le_const (μ := endpoint T n x) (f := g)
      (C := ‖f‖) (Eventually.of_forall fun y => f.norm_coe_le_norm y))
  have lim : Tendsto (fun n : ℕ => (‖f‖ + ‖f‖) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖f‖ + ‖f‖)
  refine squeeze_zero_norm (fun n => ?_) lim
  rw [occupation_defect hT hg, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
    (0 : ℝ) < (n : ℝ) + 1)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (bound _ _)
    (bound 0 _))) (by positivity)

/-- If no common positive block exists, one stationary law has nonpositive drift. -/
theorem stationary_obstruction (hT : ∀ i, Continuous (T i)) (hg : Continuous g)
    (h : ¬ UniformDrift T g) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ Stationary T μ ∧ (∫ z, g z ∂μ) ≤ 0 := by
  -- It suffices to keep the total below one, since we will divide by the block length.
  unfold UniformDrift at h
  push Not at h
  choose z hz using fun n : ℕ => h (n + 1) (Nat.succ_pos _) 1 zero_lt_one
  let ρ := fun n => occupation T n (z n)
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map ρ atTop)
  -- Pass to the filter along which both n → ∞ and ρ n → ν.
  let l := comap ρ (𝓝 ν) ⊓ atTop
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr hν
  have hl : l ≤ atTop := inf_le_right
  have hconv : Tendsto ρ l (𝓝 ν) := tendsto_iff_comap.mpr inf_le_left
  have heval : ∀ f : Z → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂(ρ n : Measure Z)) l (𝓝 (∫ x, f x ∂(ν : Measure Z))) := by
    intro f hf
    have hc : Continuous (fun p : ProbabilityMeasure Z => ∫ x, f x ∂(p : Measure Z)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
    exact (hc.tendsto ν).comp hconv
  refine ⟨ν, ν.prop, ?_, ?_⟩
  · intro f hf
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((heval _ (oneStep_continuous hT hf)).sub (heval _ hf))
      ((defect_tendsto hT hf z).mono_left hl))
  · refine le_of_tendsto_of_tendsto (heval _ hg)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl) ?_
    exact Eventually.of_forall fun n => by
      dsimp [ρ]
      rw [integral_occupation T hg]
      exact div_le_div_of_nonneg_right (hz n).le (by positivity)

/-- The finite-block and stationary criteria for positive expected growth agree. -/
theorem uniformDrift_iff (hT : ∀ i, Continuous (T i)) (hg : Continuous g) :
    UniformDrift T g ↔ ∀ μ : Measure Z, IsProbabilityMeasure μ → Stationary T μ →
      0 < ∫ z, g z ∂μ := by
  constructor
  · rintro ⟨n, _, c, hc, h⟩ μ hprob hstat
    have hle := integral_mono (μ := μ) (integrable_const c)
      (compact_integrable (totalDrift_continuous hT hg n) μ) h
    rw [hstat.integral_totalDrift hT hg] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact pos_of_mul_pos_right (hc.trans_le hle) (Nat.cast_nonneg _)
  · intro hp
    by_contra h
    obtain ⟨μ, hμ, hs, hle⟩ := stationary_obstruction hT hg h
    exact (hp μ hμ hs).not_ge hle

end EOA

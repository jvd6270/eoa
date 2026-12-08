import TorusEoA.Stationary

/-!
# Existence of stationary lifts

The torus paper (L291) uses that every stationary measure `ν` of the base walk `S₁, S₂` lifts
to a stationary measure `ρ` of a continuous skew walk `T₁, T₂` on a compact space `X` that is
semiconjugate to it by a continuous `π : X → Y`. Proof: start from any lift `ρ₀` of `ν`, form
the Cesàro averages `ρ_l = l⁻¹ ∑_{j<l} (P^*)^j ρ₀` (all of which still project to `ν`) and take
a cluster point in the compact space of probability measures. Telescoping makes it stationary;
continuity of `ρ ↦ ∫ g ∘ π dρ` keeps its projection equal to `ν`.

The product case `X = Y × D` with `ρ₀ = ν ⊗ δ_{d₀}` is `exists_stationary_lift_prod`.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

section general

variable {X : Type*} [MeasurableSpace X] {T₁ T₂ : X → X}

/-- The Cesàro average `N⁻¹ ∑_{j<N} (P^*)^j μ`. -/
noncomputable def cesaroAvg (T₁ T₂ : X → X) (N : ℕ) (μ : Measure X) : Measure X :=
  (N : ENNReal)⁻¹ • ∑ j ∈ Finset.range N, (markovDual T₁ T₂)^[j] μ

lemma isProbabilityMeasure_cesaroAvg {N : ℕ} (hN : 1 ≤ N) (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (cesaroAvg T₁ T₂ N μ) := by
  constructor
  have hj : ∀ j, (markovDual T₁ T₂)^[j] μ Set.univ = 1 := fun j => by
    have := isProbabilityMeasure_markovDual_iterate (T₁ := T₁) (T₂ := T₂) j μ
    exact measure_univ
  simp [cesaroAvg, hj]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N)

variable {Y : Type*} [MeasurableSpace Y] {S₁ S₂ : Y → Y} {π : X → Y}

/-- Semiconjugacy intertwines the dual operators: `π_* (P_T^* μ) = P_S^* (π_* μ)`. -/
lemma map_markovDual (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hS₁ : Measurable S₁)
    (hS₂ : Measurable S₂) (hπ : Measurable π) (hc₁ : ∀ z, π (T₁ z) = S₁ (π z))
    (hc₂ : ∀ z, π (T₂ z) = S₂ (π z)) (μ : Measure X) :
    (markovDual T₁ T₂ μ).map π = markovDual S₁ S₂ (μ.map π) := by
  have e₁ : π ∘ T₁ = S₁ ∘ π := funext hc₁
  have e₂ : π ∘ T₂ = S₂ ∘ π := funext hc₂
  unfold markovDual
  rw [Measure.map_smul _ hπ.aemeasurable, Measure.map_add _ _ hπ, Measure.map_map hπ hT₁,
    Measure.map_map hπ hT₂, Measure.map_map hS₁ hπ, Measure.map_map hS₂ hπ, e₁, e₂]

/-- The Cesàro averages of a lift of a stationary `ν` are lifts of `ν`. -/
lemma map_cesaroAvg (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hS₁ : Measurable S₁)
    (hS₂ : Measurable S₂) (hπ : Measurable π) (hc₁ : ∀ z, π (T₁ z) = S₁ (π z))
    (hc₂ : ∀ z, π (T₂ z) = S₂ (π z)) {ν : Measure Y} (hν : IsStationary S₁ S₂ ν)
    {μ : Measure X} (hμ : μ.map π = ν) {N : ℕ} (hN : 1 ≤ N) :
    (cesaroAvg T₁ T₂ N μ).map π = ν := by
  have hj : ∀ j, ((markovDual T₁ T₂)^[j] μ).map π = ν := by
    intro j
    induction j with
    | zero => simpa using hμ
    | succ j ih =>
      rw [Function.iterate_succ_apply', map_markovDual hT₁ hT₂ hS₁ hS₂ hπ hc₁ hc₂, ih]
      exact hν
  ext s hs
  have hj' : ∀ j, (markovDual T₁ T₂)^[j] μ (π ⁻¹' s) = ν s := fun j => by
    rw [← Measure.map_apply hπ hs, hj j]
  rw [Measure.map_apply hπ hs]
  simp [cesaroAvg, hj']
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : N ≠ 0))
    (ENNReal.natCast_ne_top N), one_mul]

end general

section compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T₁ T₂ : X → X}

private lemma integrable_of_continuous' {φ : X → ℝ} (hφ : Continuous φ) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable φ μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable μ

/-- `∫ φ d((P^*)^n μ) = ∫ P^n φ dμ`. -/
lemma integral_markovDual_iterate (h₁ : Continuous T₁) (h₂ : Continuous T₂) (n : ℕ)
    (μ : Measure X) [IsProbabilityMeasure μ] : ∀ {φ : X → ℝ}, Continuous φ →
      ∫ w, φ w ∂((markovDual T₁ T₂)^[n] μ) = ∫ w, (markovOp T₁ T₂)^[n] φ w ∂μ := by
  induction n with
  | zero => intro φ hφ; simp
  | succ n ih =>
    intro φ hφ
    have := isProbabilityMeasure_markovDual_iterate (T₁ := T₁) (T₂ := T₂) n μ
    rw [Function.iterate_succ_apply', integral_markovDual h₁ h₂ hφ,
      ih (continuous_markovOp h₁ h₂ hφ)]
    rfl

lemma integral_cesaroAvg (h₁ : Continuous T₁) (h₂ : Continuous T₂) (N : ℕ) (μ : Measure X)
    [IsProbabilityMeasure μ] {φ : X → ℝ} (hφ : Continuous φ) :
    ∫ w, φ w ∂(cesaroAvg T₁ T₂ N μ) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ∫ w, (markovOp T₁ T₂)^[j] φ w ∂μ := by
  unfold cesaroAvg
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ => by
    have := isProbabilityMeasure_markovDual_iterate (T₁ := T₁) (T₂ := T₂) j μ
    exact integrable_of_continuous' hφ _)]
  simp only [integral_markovDual_iterate h₁ h₂ _ μ hφ, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, one_div]

/-- Telescoping: `|∫ (Pψ - ψ) dρ_N| ≤ 2‖ψ‖/N` for the Cesàro averages `ρ_N` of `μ`. -/
lemma abs_integral_cesaroAvg_sub_le (h₁ : Continuous T₁) (h₂ : Continuous T₂) {N : ℕ}
    (hN : 1 ≤ N) (μ : Measure X) [IsProbabilityMeasure μ] (ψ : BoundedContinuousFunction X ℝ) :
    |∫ w, (markovOp T₁ T₂ ψ w - ψ w) ∂(cesaroAvg T₁ T₂ N μ)| ≤ (1 / (N : ℝ)) * (2 * ‖ψ‖) := by
  have := isProbabilityMeasure_cesaroAvg (T₁ := T₁) (T₂ := T₂) hN μ
  have hPψ := continuous_markovOp h₁ h₂ ψ.continuous
  have hbound : ∀ w, |ψ w| ≤ ‖ψ‖ := fun w => by
    simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm w
  have hint : ∀ k, |∫ w, (markovOp T₁ T₂)^[k] ψ w ∂μ| ≤ ‖ψ‖ := fun k => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖ψ‖)
      (f := (markovOp T₁ T₂)^[k] ψ) (Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs] using abs_markovOp_iterate_le T₁ T₂ k hbound w)
    simpa [Real.norm_eq_abs] using this
  rw [integral_sub (integrable_of_continuous' hPψ _)
      (integrable_of_continuous' ψ.continuous _), integral_cesaroAvg h₁ h₂ N μ hPψ,
    integral_cesaroAvg h₁ h₂ N μ ψ.continuous, ← mul_sub, ← Finset.sum_sub_distrib]
  have htel : ∑ j ∈ Finset.range N, (∫ w, (markovOp T₁ T₂)^[j] (markovOp T₁ T₂ ψ) w ∂μ -
      ∫ w, (markovOp T₁ T₂)^[j] ψ w ∂μ) =
      ∫ w, (markovOp T₁ T₂)^[N] ψ w ∂μ - ∫ w, ψ w ∂μ := by
    have := Finset.sum_range_sub (fun j => ∫ w, (markovOp T₁ T₂)^[j] ψ w ∂μ) N
    simp only [Function.iterate_zero, id_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.iterate_succ_apply]
  rw [htel, abs_mul, abs_of_pos (by have : (0 : ℝ) < N := by exact_mod_cast hN
                                    positivity)]
  gcongr
  calc |∫ w, (markovOp T₁ T₂)^[N] ψ w ∂μ - ∫ w, ψ w ∂μ|
      ≤ |∫ w, (markovOp T₁ T₂)^[N] ψ w ∂μ| + |∫ w, ψ w ∂μ| := abs_sub _ _
    _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (hint N) (hint 0)
    _ = 2 * ‖ψ‖ := by ring

/-- Eventual upper bounds on `∫ f dρ_n` pass to a cluster point. -/
lemma integral_le_of_mapClusterPt {ρ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hν : MapClusterPt ν atTop ρ) {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (hev : ∀ᶠ n in atTop, ∫ w, f w ∂(ρ n : Measure X) ≤ c) :
    ∫ w, f w ∂(ν : Measure X) ≤ c := by
  let ψ := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(X, ℝ))
  have hcont : Continuous fun μ : ProbabilityMeasure X => ∫ w, f w ∂(μ : Measure X) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ
  have hclosed : IsClosed {μ : ProbabilityMeasure X | ∫ w, f w ∂(μ : Measure X) ≤ c} :=
    isClosed_le hcont continuous_const
  by_contra hlt
  have hmem : {μ : ProbabilityMeasure X | ∫ w, f w ∂(μ : Measure X) ≤ c}ᶜ ∈ 𝓝 ν :=
    hclosed.isOpen_compl.mem_nhds hlt
  have hfreq := (mapClusterPt_iff_frequently.1 hν) _ hmem
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  exact hn1 hn2

/-- A cluster point of probability measures with telescoping defect `O(1/n)` is stationary. -/
lemma isStationary_of_mapClusterPt (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    {ρ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (hν : MapClusterPt ν atTop ρ)
    (hbd : ∀ (ψ : BoundedContinuousFunction X ℝ) (n : ℕ),
      |∫ w, (markovOp T₁ T₂ ψ w - ψ w) ∂(ρ n : Measure X)| ≤
        (1 / ((n + 1 : ℕ) : ℝ)) * (2 * ‖ψ‖)) :
    IsStationary T₁ T₂ (ν : Measure X) := by
  have hsmall : ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 / ((n + 1 : ℕ) : ℝ)) * C < ε := by
    intro C ε hε
    have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * C) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
    filter_upwards [ht.eventually (Iio_mem_nhds hε)] with n hn
    simpa [Nat.cast_add, Nat.cast_one] using hn
  have := isProbabilityMeasure_markovDual (T₁ := T₁) (T₂ := T₂) (ν : Measure X)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro ψ
  rw [integral_markovDual h₁ h₂ ψ.continuous]
  have hPψ := continuous_markovOp h₁ h₂ ψ.continuous
  have hle : ∫ w, (markovOp T₁ T₂ ψ w - ψ w) ∂(ν : Measure X) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine integral_le_of_mapClusterPt hν (f := fun w => markovOp T₁ T₂ ψ w - ψ w)
      (hPψ.sub ψ.continuous) ?_
    filter_upwards [hsmall (2 * ‖ψ‖) ε hε] with n hn
    exact ((le_abs_self _).trans (hbd ψ n)).trans hn.le
  have hge : ∫ w, (ψ w - markovOp T₁ T₂ ψ w) ∂(ν : Measure X) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine integral_le_of_mapClusterPt hν (f := fun w => ψ w - markovOp T₁ T₂ ψ w)
      (ψ.continuous.sub hPψ) ?_
    filter_upwards [hsmall (2 * ‖ψ‖) ε hε] with n hn
    have : ∫ w, (ψ w - markovOp T₁ T₂ ψ w) ∂(ρ n : Measure X) =
        -∫ w, (markovOp T₁ T₂ ψ w - ψ w) ∂(ρ n : Measure X) := by
      rw [← integral_neg]; simp
    rw [this]
    exact ((neg_le_abs _).trans (hbd ψ n)).trans hn.le
  rw [integral_sub (integrable_of_continuous' hPψ _)
      (integrable_of_continuous' ψ.continuous _)] at hle
  rw [integral_sub (integrable_of_continuous' ψ.continuous _)
      (integrable_of_continuous' hPψ _)] at hge
  linarith

end compact

/-- **Stationary lifts** (torus paper L291). If `π` semiconjugates the continuous walk
`T₁, T₂` on a compact metric space to the walk `S₁, S₂`, then every stationary `ν` that has
some probability lift `ρ₀` also has a stationary probability lift. -/
theorem exists_stationary_lift {X Y : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T₁ T₂ : X → X) (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (S₁ S₂ : Y → Y) (hS₁ : Measurable S₁) (hS₂ : Measurable S₂)
    (π : X → Y) (hπ : Continuous π)
    (hc₁ : ∀ z, π (T₁ z) = S₁ (π z)) (hc₂ : ∀ z, π (T₂ z) = S₂ (π z))
    (ν : Measure Y) (hν : IsStationary S₁ S₂ ν)
    (ρ₀ : Measure X) [IsProbabilityMeasure ρ₀] (hρ₀ : ρ₀.map π = ν) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ IsStationary T₁ T₂ ρ ∧ ρ.map π = ν := by
  have hρ : ∀ n : ℕ, IsProbabilityMeasure (cesaroAvg T₁ T₂ (n + 1) ρ₀) :=
    fun n => isProbabilityMeasure_cesaroAvg (by omega) ρ₀
  let ρ : ℕ → ProbabilityMeasure X := fun n => ⟨cesaroAvg T₁ T₂ (n + 1) ρ₀, hρ n⟩
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map ρ atTop)
  refine ⟨μ, μ.prop, isStationary_of_mapClusterPt h₁ h₂ hμ
    (fun ψ n => abs_integral_cesaroAvg_sub_le h₁ h₂ (by omega) ρ₀ ψ), ?_⟩
  have hmap : ∀ n, (ρ n : Measure X).map π = ν := fun n =>
    map_cesaroAvg h₁.measurable h₂.measurable hS₁ hS₂ hπ.measurable hc₁ hc₂ hν hρ₀ (by omega)
  have : IsProbabilityMeasure ν := hρ₀ ▸ inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hf : Continuous fun w => g (π w) := g.continuous.comp hπ
  have hval : ∀ n, ∫ w, g (π w) ∂(ρ n : Measure X) = ∫ y, g y ∂ν := fun n => by
    rw [← hmap n, integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  rw [integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  apply le_antisymm
  · exact integral_le_of_mapClusterPt hμ hf (Eventually.of_forall fun n => (hval n).le)
  · have := integral_le_of_mapClusterPt hμ (f := fun w => -g (π w)) hf.neg
      (c := -∫ y, g y ∂ν)
      (Eventually.of_forall fun n => by rw [integral_neg, hval n])
    rw [integral_neg] at this
    linarith

/-- **Stationary lifts to a product** (torus paper L291): the case `X = Y × D`, `π = Prod.fst`,
starting from `ρ₀ = ν ⊗ δ_{d₀}`. No second countability hypotheses are needed: compact metric
spaces are second countable, so `Y × D` is a Borel space automatically. -/
theorem exists_stationary_lift_prod {Y D : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetricSpace D] [CompactSpace D] [MeasurableSpace D]
    [BorelSpace D] [Nonempty D]
    (T₁ T₂ : Y × D → Y × D) (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (S₁ S₂ : Y → Y) (hS₁ : Measurable S₁) (hS₂ : Measurable S₂)
    (hc₁ : ∀ z, (T₁ z).1 = S₁ z.1) (hc₂ : ∀ z, (T₂ z).1 = S₂ z.1)
    (ν : Measure Y) [IsProbabilityMeasure ν] (hν : IsStationary S₁ S₂ ν) :
    ∃ ρ : Measure (Y × D), IsProbabilityMeasure ρ ∧ IsStationary T₁ T₂ ρ ∧
      ρ.map Prod.fst = ν := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hmap : (ν.prod (Measure.dirac d₀)).map Prod.fst = ν := by
    rw [Measure.map_fst_prod]; simp
  exact exists_stationary_lift T₁ T₂ h₁ h₂ S₁ S₂ hS₁ hS₂ Prod.fst continuous_fst hc₁ hc₂ ν hν
    (ν.prod (Measure.dirac d₀)) hmap

end TorusEoA

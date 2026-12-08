import TorusEoA.PartitionKL
import TorusEoA.ShannonCount

/-!
# The entropy upper bound before the geometry

This file combines `(eq:add)` (`average_relEntropy_wordComp`), the partition limit
(`tendsto_partitionKL`) and the counting inequality (`shannon_sub_shannon_map_le`) into the
abstract form of the upper bound in `lem:entropy` of
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L355–378), before the
geometric count of preimage cells.

* `average_partitionKL` (L357, "The equality uses stationarity"): averaged over the words of
  length `l`, the partition relative entropy of `W_* μ` with respect to `μ` is
  `H_μ(P) − 𝔼 H_{W_* μ}(P)`.
* `mul_walkEntropy_le_of_count`: `l · 𝓗(μ)` is at most any eventual bound on the averaged
  log-counts of preimage cells, along partitions with vanishing mesh.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TorusEoA

section Words

variable {X : Type*} [MeasurableSpace X]

/-- Each word image of a stationary measure is at most `2^l` times the measure. -/
lemma map_wordComp_le (T₁ T₂ : X ≃ᵐ X) (μ : Measure X) (hμ : IsStationary T₁ T₂ μ) (l : ℕ)
    (w : Fin l → Bool) :
    μ.map (wordComp T₁ T₂ (List.ofFn w)) ≤ ((2 : ℝ≥0∞) ^ l) • μ := by
  rw [← sum_map_wordComp T₁ T₂ μ hμ l, Measure.le_iff']
  intro s
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.single_le_sum
    (f := fun v : Fin l → Bool => (μ.map (wordComp T₁ T₂ (List.ofFn v))) s)
    (fun _ _ => zero_le) (Finset.mem_univ w)

/-- Stationarity on a set: `∑_w (W_w)_* μ (s) = 2^l μ(s)`, in real form. -/
lemma sum_map_wordComp_toReal (T₁ T₂ : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : IsStationary T₁ T₂ μ) (l : ℕ) (s : Set X) :
    ∑ w : Fin l → Bool, ((μ.map (wordComp T₁ T₂ (List.ofFn w))) s).toReal =
      2 ^ l * (μ s).toReal := by
  have h := congrArg (fun ν : Measure X => (ν s).toReal) (sum_map_wordComp T₁ T₂ μ hμ l)
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at h
  rw [ENNReal.toReal_sum (fun w _ => measure_ne_top _ _)] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

end Words

/-- The partition relative entropy splits as `∑ ν_i log ν_i − ∑ ν_i log μ_i` when every
`μ`-null cell is `ν`-null. -/
lemma partitionKL_eq_sub {X ι : Type*} [MeasurableSpace X] [Fintype ι] (ν μ : Measure X)
    [IsFiniteMeasure μ] (c : X → ι) (h : ∀ i, μ (c ⁻¹' {i}) = 0 → ν (c ⁻¹' {i}) = 0) :
    partitionKL ν μ c = ∑ i, (ν (c ⁻¹' {i})).toReal * Real.log (ν (c ⁻¹' {i})).toReal -
      ∑ i, (ν (c ⁻¹' {i})).toReal * Real.log (μ (c ⁻¹' {i})).toReal := by
  unfold partitionKL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hν : (ν (c ⁻¹' {i})).toReal = 0
  · simp [hν]
  · have hμ : (μ (c ⁻¹' {i})).toReal ≠ 0 := by
      intro h0
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h0 | h0
      · exact hν (by rw [h i h0, ENNReal.toReal_zero])
      · exact measure_ne_top μ _ h0
    rw [Real.log_div hν hμ, mul_sub]

/-- (step c, L357) Averaged over words, the partition relative entropy is a difference of
Shannon entropies. -/
theorem average_partitionKL {X ι : Type*} [MeasurableSpace X] [Fintype ι] (T₁ T₂ : X ≃ᵐ X)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : IsStationary T₁ T₂ μ) (l : ℕ) (c : X → ι) :
    (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
        partitionKL (μ.map (wordComp T₁ T₂ (List.ofFn w))) μ c =
      shannon μ c - (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
        shannon (μ.map (wordComp T₁ T₂ (List.ofFn w))) c := by
  have hle := map_wordComp_le T₁ T₂ μ hμ l
  have habs : ∀ (w : Fin l → Bool) i, μ (c ⁻¹' {i}) = 0 →
      (μ.map (wordComp T₁ T₂ (List.ofFn w))) (c ⁻¹' {i}) = 0 := by
    intro w i h0
    have := hle w (c ⁻¹' {i})
    rw [smul_apply, h0, smul_zero] at this
    exact le_antisymm this zero_le
  rw [Finset.sum_congr rfl fun w _ => partitionKL_eq_sub _ μ c (habs w),
    Finset.sum_sub_distrib]
  have h2 : ∑ w : Fin l → Bool, ∑ i, ((μ.map (wordComp T₁ T₂ (List.ofFn w))) (c ⁻¹' {i})).toReal *
      Real.log (μ (c ⁻¹' {i})).toReal =
      2 ^ l * ∑ i, (μ (c ⁻¹' {i})).toReal * Real.log (μ (c ⁻¹' {i})).toReal := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_map_wordComp_toReal T₁ T₂ μ hμ l, mul_assoc]
  rw [h2]
  unfold shannon
  rw [Finset.sum_neg_distrib]
  field_simp
  ring

open Classical in
/-- Steps (a)–(d) of the upper bound of `lem:entropy`: `l · 𝓗(μ)` is at most the averaged
log-count of preimage cells, along any sequence of partitions with vanishing mesh. -/
theorem mul_walkEntropy_le_of_count {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T₁ T₂ : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : IsStationary T₁ T₂ μ) (l : ℕ)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, X → ι j)
    (hc : ∀ j i, MeasurableSet (c j ⁻¹' {i}))
    (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hdiam : ∀ j x y, c j x = c j y → dist x y ≤ δ j)
    (B : ℝ) (hB : ∀ᶠ j in Filter.atTop, (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
        ∑ i', ((μ.map (wordComp T₁ T₂ (List.ofFn w))) (c j ⁻¹' {i'})).toReal *
          Real.log (preimageCount (c j) (wordComp T₁ T₂ (List.ofFn w)) i') ≤ B) :
    l * walkEntropy T₁ T₂ μ ≤ B := by
  have hle := map_wordComp_le T₁ T₂ μ hμ l
  have hmeas : ∀ w : Fin l → Bool, Measurable (wordComp T₁ T₂ (List.ofFn w)) := fun w =>
    measurable_wordComp T₁.measurable T₂.measurable _
  have hK : ((2 : ℝ≥0∞) ^ l) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hlim : ∀ w : Fin l → Bool,
      Tendsto (fun j => partitionKL (μ.map (wordComp T₁ T₂ (List.ofFn w))) μ (c j)) atTop
        (𝓝 (relEntropy (wordComp T₁ T₂ (List.ofFn w)) μ)) := by
    intro w
    have := tendsto_partitionKL (μ.map (wordComp T₁ T₂ (List.ofFn w))) μ _ hK (hle w) c hc δ
      hδ hdiam
    unfold relEntropy pushDensity
    exact this
  have hsum := (tendsto_finsetSum Finset.univ fun w _ => hlim w).const_mul (1 / 2 ^ l : ℝ)
  rw [average_relEntropy_wordComp T₁ T₂ μ hμ l] at hsum
  refine le_of_tendsto hsum ?_
  filter_upwards [hB] with j hj
  rw [average_partitionKL T₁ T₂ μ hμ l (c j)]
  refine le_trans ?_ hj
  have hconst : shannon μ (c j) - (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
      shannon (μ.map (wordComp T₁ T₂ (List.ofFn w))) (c j) =
      (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool,
        (shannon μ (c j) - shannon (μ.map (wordComp T₁ T₂ (List.ofFn w))) (c j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hconst]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ => shannon_sub_shannon_map_le μ (c j) (hc j) _ (hmeas w))
    (by positivity)

end TorusEoA

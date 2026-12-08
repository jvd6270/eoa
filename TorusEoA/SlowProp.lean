import TorusEoA.SlowWords
import TorusEoA.MarksSigned

/-!
# `prop:slow` (torus paper L914–975)

Under a common lift `ρ` with marginal `ν`, the good words `𝒢_r(x)` — reduced words of length
`n = 3^r` that are slow at `x` (every prefix has derivative norm at most `exp(n^{2/3})`) and have
at least `n/8` marks — have `𝐏_n`-probability tending to one on average over `ν`.

The proof combines the two halves:
* `tendsto_integral_slow` (`SlowWords.lean`), along the subsequence `n = 3^r`;
* `tendsto_nonmarks_signed` (`MarksSigned.lean`), through Markov's inequality: a word with fewer
  than `n/8` marks has more than `7n/8` non-marks (`integral_good_ge`).
-/

open MeasureTheory Filter

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The mark predicate is measurable in the root. -/
lemma measurableSet_isMarkW (B : ℝ) (J r : ℕ) (w : List (Bool × Bool)) (n k : ℕ) (τ : ℝ)
    (t : ℕ) : MeasurableSet {x | F.IsMarkW B J r x w n k τ t} :=
  measurableSet_setOfPred.mpr (measurable_const.and ((measurableSet_setOfPred.mp
    (F.measurableSet_blockRetainedW B J r w n t k)).and (Measurable.forall fun _ =>
      Measurable.imp measurable_const (Measurable.imp measurable_const
        (measurableSet_setOfPred.mp (measurableSet_lt measurable_const
          ((F.continuous_wordLoc _).dist (F.continuous_wordLoc _)).measurable))))))

open Classical in
/-- The number of elements of a finset satisfying a measurable predicate is measurable. -/
lemma measurable_card_filter {ι : Type*} (s : Finset ι) (P : ι → Torus → Prop)
    [hd : ∀ x, DecidablePred fun i => P i x] (hP : ∀ i, MeasurableSet {x | P i x}) :
    Measurable fun x => ((s.filter fun i => P i x).card : ℝ) := by
  have : (fun x => ((s.filter fun i => P i x).card : ℝ)) =
      fun x => ∑ i ∈ s, if P i x then (1 : ℝ) else 0 := by
    funext x
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  convert Measurable.ite (hP i) (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))

open Classical in
/-- **Markov's inequality for the marks** (L914–918), at a fixed length `n = N`: the average
`𝐏_n`-probability of the good words is at least the one of the slow words minus twice the
expected proportion of non-marks. -/
lemma integral_good_ge (ν : Measure Torus) [IsProbabilityMeasure ν] (n : ℕ) (N : ℝ)
    (hN : (n : ℝ) = N) (hN1 : 1 ≤ N) (M : ℝ) (Mark : Torus → List (Bool × Bool) → ℕ → Prop)
    (hMark : ∀ w t, MeasurableSet {x | Mark x w t}) :
    ∫ x, ((((reducedWords n).filter fun w => F.SlowAt w x M).card : ℝ) /
        (reducedWords n).card) ∂ν
      - 2 * ((1 / N) * ∫ x, (1 / ((reducedWords n).card : ℝ)) * ∑ w ∈ reducedWords n,
          (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ) ∂ν) ≤
    ∫ x, ((((reducedWords n).filter fun w => F.SlowAt w x M ∧
        N / 8 ≤ (((Finset.range n).filter fun t => Mark x w t).card : ℝ)).card : ℝ) /
        (reducedWords n).card) ∂ν := by
  set R := reducedWords n with hR
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast card_reducedWords_pos n
  have hS : Measurable fun x => (((R.filter fun w => F.SlowAt w x M).card : ℝ) / R.card) :=
    F.measurable_slowFrac n M
  clear_value R
  have hN0 : 0 < N := by linarith
  -- measurability and integrability
  have hmk : ∀ w, Measurable fun x => (((Finset.range n).filter fun t => Mark x w t).card : ℝ) :=
    fun w => measurable_card_filter (Finset.range n) (fun t x => Mark x w t) (hMark w)
  have hnmk : ∀ w, Measurable fun x =>
      (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ) :=
    fun w => measurable_card_filter (Finset.range n) (fun t x => ¬ Mark x w t)
      fun t => (hMark w t).compl
  have hG : Measurable fun x => (((R.filter fun w => F.SlowAt w x M ∧
      N / 8 ≤ (((Finset.range n).filter fun t => Mark x w t).card : ℝ)).card : ℝ) / R.card) :=
    (measurable_card_filter R (fun w x => F.SlowAt w x M ∧
      N / 8 ≤ (((Finset.range n).filter fun t => Mark x w t).card : ℝ))
      fun w => (F.isClosed_slowAt w M).measurableSet.inter
      (measurableSet_le measurable_const (hmk w))).div_const _
  have hNM : Measurable fun x => (1 / (R.card : ℝ)) * ∑ w ∈ R,
      (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ) :=
    (Finset.measurable_sum _ fun w _ => hnmk w).const_mul _
  have hfrac : ∀ (s : Finset (List (Bool × Bool))), s ⊆ R → ‖(s.card : ℝ) / R.card‖ ≤ 1 :=
    fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_card hs)) (Nat.cast_nonneg _)
  have hSi : Integrable (fun x => (((R.filter fun w => F.SlowAt w x M).card : ℝ) / R.card)) ν :=
    Integrable.of_bound hS.aestronglyMeasurable 1
      (Eventually.of_forall fun x => hfrac _ (Finset.filter_subset _ _))
  have hNMi : Integrable (fun x => (1 / (R.card : ℝ)) * ∑ w ∈ R,
      (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ)) ν := by
    refine Integrable.of_bound hNM.aestronglyMeasurable n
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))]
    calc (1 / (R.card : ℝ)) * ∑ w ∈ R,
          (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ)
        ≤ (1 / (R.card : ℝ)) * ∑ w ∈ R, (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by
            exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le)
            (div_nonneg zero_le_one hR0.le)
      _ = n := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  -- the pointwise inequality
  have hpt : ∀ x, (((R.filter fun w => F.SlowAt w x M).card : ℝ) / R.card)
      - 2 * ((1 / N) * ((1 / (R.card : ℝ)) * ∑ w ∈ R,
          (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ))) ≤
      (((R.filter fun w => F.SlowAt w x M ∧
        N / 8 ≤ (((Finset.range n).filter fun t => Mark x w t).card : ℝ)).card : ℝ) / R.card) := by
    intro x
    set m : List (Bool × Bool) → ℝ :=
      fun w => (((Finset.range n).filter fun t => Mark x w t).card : ℝ) with hm
    set nm : List (Bool × Bool) → ℝ :=
      fun w => (((Finset.range n).filter fun t => ¬ Mark x w t).card : ℝ) with hnm
    have hsum : ∀ w, m w + nm w = N := fun w => by
      simp only [hm, hnm]
      rw [← hN]
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.range n)
        (fun t => Mark x w t)).trans (Finset.card_range n)
    have hsub : (R.filter fun w => F.SlowAt w x M) ⊆
        (R.filter fun w => F.SlowAt w x M ∧ N / 8 ≤ m w) ∪ (R.filter fun w => ¬ N / 8 ≤ m w) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : N / 8 ≤ m w
      · exact Or.inl ⟨hw.1, hw.2, h⟩
      · exact Or.inr ⟨hw.1, h⟩
    have hfew : (((R.filter fun w => ¬ N / 8 ≤ m w).card : ℕ) : ℝ) ≤
        (2 / N) * ∑ w ∈ R, nm w := by
      rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      calc ∑ w ∈ R.filter (fun w => ¬ N / 8 ≤ m w), (1 : ℝ)
          ≤ ∑ w ∈ R.filter (fun w => ¬ N / 8 ≤ m w), (2 / N) * nm w := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [Finset.mem_filter] at hw
            have h1 := hsum w
            have h2 := not_le.1 hw.2
            rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
            linarith
        _ ≤ ∑ w ∈ R, (2 / N) * nm w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun w _ _ => by positivity
    have hcard := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans
      (Finset.card_union_le _ _))
    push_cast at hcard
    have e : (((R.filter fun w => F.SlowAt w x M).card : ℝ) / R.card)
        - 2 * ((1 / N) * ((1 / (R.card : ℝ)) * ∑ w ∈ R, nm w)) =
        (((R.filter fun w => F.SlowAt w x M).card : ℝ) - (2 / N) * ∑ w ∈ R, nm w) / R.card := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hR0.le
  -- integrate
  have hGi : Integrable (fun x => (((R.filter fun w => F.SlowAt w x M ∧
      N / 8 ≤ (((Finset.range n).filter fun t => Mark x w t).card : ℝ)).card : ℝ) / R.card)) ν :=
    Integrable.of_bound hG.aestronglyMeasurable 1
      (Eventually.of_forall fun x => hfrac _ (Finset.filter_subset _ _))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hSi
    ((hNMi.const_mul _).const_mul _)]
  exact integral_mono (hSi.sub ((hNMi.const_mul _).const_mul _)) hGi hpt

open Classical in
/-- **`prop:slow`** (L914–918): under a common lift, the good words `𝒢_r(x)` (slow with at least
`n/8` marks, `n = 3^r`) have `𝐏_n`-probability tending to one on average. -/
theorem tendsto_integral_good (B : ℝ) (hB : 1 < B) (J K : ℕ) (hK : 4 ≤ K)
    (htree : F.TreeLossBound B J) (ρ : MeasureTheory.Measure Bundle)
    [MeasureTheory.IsProbabilityMeasure ρ] (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ)
    (hfree : ∀ᵐ x ∂(ρ.map Prod.fst), F.IsFree x) :
    Filter.Tendsto (fun r : ℕ => ∫ x, ((((reducedWords (3 ^ r)).filter fun w =>
        F.SlowAt w x (Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) ∧
        (3 ^ r : ℝ) / 8 ≤ (((Finset.range (3 ^ r)).filter fun t =>
          F.IsMarkW B J r x w (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ)).card : ℝ) /
        (reducedWords (3 ^ r)).card) ∂(ρ.map Prod.fst)) Filter.atTop (nhds 1) := by
  have hν₁ : (ρ.map Prod.fst).map F.1.torusMap = ρ.map Prod.fst := F.1.map_torusMap_fst hρ.1
  have hν₂ : (ρ.map Prod.fst).map F.2.torusMap = ρ.map Prod.fst := F.2.map_torusMap_fst hρ.2
  have hslow := (F.tendsto_integral_slow ρ hρ).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3))
  have hnm := F.tendsto_nonmarks_signed B hB J K hK htree (ρ.map Prod.fst) hν₁ hν₂ hfree
  have hlow := hslow.sub (hnm.const_mul 2)
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun r => ?_)
    (fun r => ?_)
  · exact F.integral_good_ge (ρ.map Prod.fst) (3 ^ r) ((3 : ℝ) ^ r) (by push_cast; ring)
      (one_le_pow₀ (by norm_num)) _
      (fun x w t => F.IsMarkW B J r x w (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t)
      (fun w t => F.measurableSet_isMarkW B J r w (3 ^ r) (K * r) _ t)
  · have hb : ∀ᵐ x ∂(ρ.map Prod.fst), ‖((((reducedWords (3 ^ r)).filter fun w =>
        F.SlowAt w x (Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) ∧
        (3 ^ r : ℝ) / 8 ≤ (((Finset.range (3 ^ r)).filter fun t =>
          F.IsMarkW B J r x w (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ)).card :
            ℝ) / (reducedWords (3 ^ r)).card)‖ ≤ 1 := Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hb).trans ?_
    simp

end ConservativePair

end TorusEoA

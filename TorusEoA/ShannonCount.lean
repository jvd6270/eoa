import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The entropy-counting inequality

From the proof of `lem:entropy` in the torus paper (L364–378): "for each word the entropy
difference is at most the conditional entropy", and "the conditional entropy on the preimage cell
is at most the log of the … counts". Abstractly, for a finite partition `P` given by a cell map
`c`, a measurable `W` and a probability `ρ`,
`H_ρ(P) − H_{W_*ρ}(P) ≤ ∑_{Q'} (W_*ρ)(Q') log #{Q : Q ∩ W⁻¹Q' ≠ ∅}`.

Proof: with `r i j = ρ(W⁻¹(c⁻¹{j}) ∩ c⁻¹{i})`, the left side is
`H(c) − H(c ∘ W) ≤ H(c, c ∘ W) − H(c ∘ W)` (termwise monotonicity of `log`), and the
fiberwise conditional entropy is at most `log` of the number of cells met (Jensen for the convex
function `x log x`).
-/

open MeasureTheory

namespace TorusEoA

/-- Shannon entropy of a finite partition, given by a cell map, under a measure. -/
noncomputable def shannon {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ρ : MeasureTheory.Measure X) (c : X → ι) : ℝ :=
  -∑ i, (ρ (c ⁻¹' {i})).toReal * Real.log (ρ (c ⁻¹' {i})).toReal

open Classical in
/-- The number of cells of `c` that meet the `W`-preimage of the cell `i'`. -/
noncomputable def preimageCount {X ι : Type*} [Fintype ι] (c : X → ι) (W : X → X) (i' : ι) : ℕ :=
  (Finset.univ.filter fun i : ι => ∃ x, c x = i ∧ c (W x) = i').card

/-- Termwise monotonicity of `log`: `∑ r log r ≤ (∑ r) log (∑ r)` for nonnegative `r`. -/
lemma sum_mul_log_le_sum_mul_log_sum {κ : Type*} (s : Finset κ) (r : κ → ℝ)
    (hr : ∀ j, 0 ≤ r j) :
    ∑ j ∈ s, r j * Real.log (r j) ≤ (∑ j ∈ s, r j) * Real.log (∑ j ∈ s, r j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases (hr j).eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (Finset.single_le_sum (fun k _ => hr k) hj)) h.le

/-- Maximality of entropy for at most `#S` outcomes, in unnormalised form:
`q log q − q log #S ≤ ∑_{i ∈ S} r i log r i`, where `q = ∑_{i ∈ S} r i`. -/
lemma sum_mul_log_sub_le {ι : Type*} (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ i ∈ S, r i) * Real.log (∑ i ∈ S, r i) - (∑ i ∈ S, r i) * Real.log S.card ≤
      ∑ i ∈ S, r i * Real.log (r i) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hJ := Real.convexOn_mul_log.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := r)
    (fun _ _ => by positivity) hw (fun i _ => Set.mem_Ici.2 (hr i))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  set q := ∑ i ∈ S, r i with hqdef
  set N : ℝ := ((S.card : ℕ) : ℝ) with hNdef
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => hr i
  have hlog : q * Real.log (N⁻¹ * q) = q * Real.log q - q * Real.log N := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_mul (inv_ne_zero hN.ne') h.ne', Real.log_inv]; ring
  have h2 := mul_le_mul_of_nonneg_left hJ hN.le
  rw [← hlog]
  calc q * Real.log (N⁻¹ * q) = N * (N⁻¹ * q * Real.log (N⁻¹ * q)) := by field_simp
    _ ≤ N * (N⁻¹ * ∑ i ∈ S, r i * Real.log (r i)) := h2
    _ = ∑ i ∈ S, r i * Real.log (r i) := by field_simp

/-- The real-variable form of the entropy-counting inequality, for a joint mass array
`r i j ≥ 0` whose column `j` is supported in `S j`. -/
lemma entropy_count_real {ι : Type*} [Fintype ι] (r : ι → ι → ℝ) (hr : ∀ i j, 0 ≤ r i j)
    (S : ι → Finset ι) (hS : ∀ i j, r i j ≠ 0 → i ∈ S j) :
    -∑ i, (∑ j, r i j) * Real.log (∑ j, r i j) + ∑ j, (∑ i, r i j) * Real.log (∑ i, r i j) ≤
      ∑ j, (∑ i, r i j) * Real.log (S j).card := by
  have hA : ∀ i, ∑ j, r i j * Real.log (r i j) ≤ (∑ j, r i j) * Real.log (∑ j, r i j) :=
    fun i => sum_mul_log_le_sum_mul_log_sum _ _ (hr i)
  have hB : ∀ j, (∑ i, r i j) * Real.log (∑ i, r i j) - (∑ i, r i j) * Real.log (S j).card ≤
      ∑ i, r i j * Real.log (r i j) := by
    intro j
    have hsub : ∀ i ∉ S j, r i j = 0 := fun i hi => by_contra fun h => hi (hS i j h)
    have h1 : ∑ i, r i j = ∑ i ∈ S j, r i j :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hsub i hi).symm
    have h2 : ∑ i, r i j * Real.log (r i j) = ∑ i ∈ S j, r i j * Real.log (r i j) :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hsub i hi, zero_mul]).symm
    rw [h1, h2]
    exact sum_mul_log_sub_le (S j) (fun i => r i j) fun i => hr i j
  have hAs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hA i
  have hBs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hB j
  rw [Finset.sum_sub_distrib] at hBs
  have hcomm : ∑ i, ∑ j, r i j * Real.log (r i j) = ∑ j, ∑ i, r i j * Real.log (r i j) :=
    Finset.sum_comm
  linarith

open Classical in
/-- `H_ρ(P) − H_{W_*ρ}(P) ≤ ∑_{Q'} (W_*ρ)(Q') log #{Q : Q ∩ W⁻¹Q' ≠ ∅}`. -/
theorem shannon_sub_shannon_map_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ρ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ρ] (c : X → ι)
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (W : X → X) (hW : Measurable W) :
    shannon ρ c - shannon (ρ.map W) c ≤
      ∑ i', ((ρ.map W) (c ⁻¹' {i'})).toReal * Real.log (preimageCount c W i') := by
  set r : ι → ι → ℝ := fun i j => (ρ (W ⁻¹' (c ⁻¹' {j}) ∩ c ⁻¹' {i})).toReal with hrdef
  have hp : ∀ i, (ρ (c ⁻¹' {i})).toReal = ∑ j, r i j := by
    intro i
    have h := sum_measure_preimage_singleton (μ := ρ.restrict (c ⁻¹' {i}))
      (Finset.univ : Finset ι) (f := c ∘ W) fun j _ => hW (hc j)
    simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
    rw [← h, ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.restrict_apply (show MeasurableSet ((c ∘ W) ⁻¹' {j}) from hW (hc j))]
    rfl
  have hq : ∀ j, ((ρ.map W) (c ⁻¹' {j})).toReal = ∑ i, r i j := by
    intro j
    rw [Measure.map_apply hW (hc j)]
    have h := sum_measure_preimage_singleton (μ := ρ.restrict (W ⁻¹' (c ⁻¹' {j})))
      (Finset.univ : Finset ι) (f := c) fun i _ => hc i
    simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
    rw [← h, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.restrict_apply (hc i), Set.inter_comm]
  set S : ι → Finset ι := fun j => Finset.univ.filter fun i : ι => ∃ x, c x = i ∧ c (W x) = j
    with hSdef
  have hS : ∀ i j, r i j ≠ 0 → i ∈ S j := by
    intro i j h
    have hne : (W ⁻¹' (c ⁻¹' {j}) ∩ c ⁻¹' {i}).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      exact h (by simp [hrdef, hem])
    obtain ⟨x, hx1, hx2⟩ := hne
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx2, hx1⟩
  have key := entropy_count_real r (fun i j => ENNReal.toReal_nonneg) S hS
  have hcount : ∀ j, (preimageCount c W j : ℝ) = (S j).card := fun j => rfl
  unfold shannon
  simp only [hp, hq, hcount]
  linarith

end TorusEoA

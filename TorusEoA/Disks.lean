import TorusEoA.BundlePartition
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Disks of comparable mass (`lem:disks`)

Torus paper, `lem:disks` (L1195–1212). For `ν`-almost every `x`:

* `ae_measure_ball_ge`: `ν(B(x,u)) ≥ c u³` for all small `u` (first paragraph of the proof).
  We use the scales `u_j = 1/(j+1)²` and the partition `baseIdx j` of the torus into
  `(j+1)⁴` squares of diameter `≤ u_j`; the bad sets have mass `≤ 1/(j+1)²`, which is
  summable, so Borel–Cantelli applies. Consecutive scales have ratio `≤ 4`, so `c = 1/64`.
* `ae_exists_doubling_radius`: along any scales `T_r → ∞`, eventually some radius
  `R ∈ [e^{-7T/2}, e^{-5T/2}]` satisfies `0 < ν(B(x,32R)) ≤ 32¹² ν(B(x,R))`.
-/

open MeasureTheory Filter

namespace TorusEoA

/-! ### The lower mass bound -/

/-- Points of the same base square of `baseIdx j` are `1/(j+1)²`-close. -/
lemma dist_le_of_baseIdx_eq (j : ℕ) {p q : Torus} (h : baseIdx j p = baseIdx j q) :
    dist p q ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  induction p using QuotientAddGroup.induction_on with
  | H x =>
    induction q using QuotientAddGroup.induction_on with
    | H y => exact dist_tproj_le j x y h

/-- The bad set at scale `u_j = 1/(j+1)²`: points whose ball of radius `u_j` has mass `< u_j³`. -/
def badSet (ν : Measure Torus) (j : ℕ) : Set Torus :=
  {x | ν (Metric.closedBall x (1 / ((j : ℝ) + 1) ^ 2)) <
    ENNReal.ofReal ((1 / ((j : ℝ) + 1) ^ 2) ^ 3)}

/-- The bad set at scale `u_j` has mass `≤ (j+1)⁴ u_j³ = 1/(j+1)²`. -/
lemma measure_badSet_le (ν : Measure Torus) (j : ℕ) :
    ν (badSet ν j) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) := by
  set u : ℝ := 1 / ((j : ℝ) + 1) ^ 2 with hu
  have hcover : badSet ν j = ⋃ i, (badSet ν j ∩ baseIdx j ⁻¹' {i}) := by
    ext x
    simp
  have hpiece : ∀ i, ν (badSet ν j ∩ baseIdx j ⁻¹' {i}) ≤ ENNReal.ofReal (u ^ 3) := by
    intro i
    rcases (badSet ν j ∩ baseIdx j ⁻¹' {i}).eq_empty_or_nonempty with h | ⟨x, hx, hxi⟩
    · simp [h]
    · refine le_trans (measure_mono ?_) (le_of_lt hx)
      intro y hy
      rw [Metric.mem_closedBall]
      exact dist_le_of_baseIdx_eq j (hy.2.trans hxi.symm)
  calc ν (badSet ν j) ≤ ∑ i, ν (badSet ν j ∩ baseIdx j ⁻¹' {i}) := by
        exact (measure_mono hcover.le).trans (measure_iUnion_fintype_le ν _)
    _ ≤ ∑ _i : Fin ((j + 1) ^ 2) × Fin ((j + 1) ^ 2), ENNReal.ofReal (u ^ 3) :=
        Finset.sum_le_sum fun i _ => hpiece i
    _ = ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Fintype.card_prod, Fintype.card_fin, hu]
        push_cast
        have : ((j : ℝ) + 1) ≠ 0 := by positivity
        field_simp

lemma summable_one_div_succ_sq : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine this.congr fun j => ?_
  push_cast
  ring

lemma tsum_measure_badSet_ne_top (ν : Measure Torus) : ∑' j, ν (badSet ν j) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j => measure_badSet_le ν j)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_one_div_succ_sq]
  exact ENNReal.ofReal_ne_top

/-- Interpolation between the scales `u_j = 1/(j+1)²`: every small `u` lies in some
`[u_j, 4 u_j]` with `j ≥ J`. -/
lemma exists_scale (J : ℕ) {u : ℝ} (hu : 0 < u) (huJ : u ≤ 1 / ((J : ℝ) + 1) ^ 2) :
    ∃ j, J ≤ j ∧ 1 / ((j : ℝ) + 1) ^ 2 ≤ u ∧ u ≤ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  classical
  have hex : ∃ j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 ≤ u := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu
    refine ⟨n, le_trans ?_ hn.le⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h := Nat.find_spec hex
    have hlt' : (Nat.find hex : ℝ) < J := by exact_mod_cast hlt
    have h0 : (0 : ℝ) ≤ Nat.find hex := Nat.cast_nonneg _
    have : 1 / ((J : ℝ) + 1) ^ 2 < 1 / ((Nat.find hex : ℝ) + 1) ^ 2 := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      have hJ : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
      have : 1 / ((J : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      norm_num
      linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hm] at hmin ⊢
      simp only [Nat.add_sub_cancel] at hmin
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : 1 / ((m : ℝ) + 1) ^ 2 ≤ 4 * (1 / ((m : ℝ) + 1 + 1) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- Lower mass bound: for `ν`-almost every `x`, `ν(B(x,u)) ≥ c u³` for all small `u`
(first paragraph of the proof of `lem:disks`). -/
theorem ae_measure_ball_ge (ν : MeasureTheory.Measure Torus) [MeasureTheory.IsProbabilityMeasure ν] :
    ∀ᵐ x ∂ν, ∃ c > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ u, 0 < u → u ≤ u₀ →
      ENNReal.ofReal (c * u ^ 3) ≤ ν (Metric.closedBall x u) := by
  filter_upwards [ae_eventually_notMem (tsum_measure_badSet_ne_top ν)] with x hx
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hx
  refine ⟨1 / 64, by norm_num, 1 / ((J : ℝ) + 1) ^ 2, by positivity, fun u hu huJ => ?_⟩
  obtain ⟨j, hjJ, hju, hu4⟩ := exists_scale J hu huJ
  have hgood : ENNReal.ofReal ((1 / ((j : ℝ) + 1) ^ 2) ^ 3) ≤
      ν (Metric.closedBall x (1 / ((j : ℝ) + 1) ^ 2)) := by
    have := hJ j hjJ
    simp only [badSet, Set.mem_ofPred_eq, not_lt] at this
    exact this
  refine le_trans ?_ (hgood.trans (measure_mono (Metric.closedBall_subset_closedBall hju)))
  apply ENNReal.ofReal_le_ofReal
  have h1 : 1 / 64 * u ^ 3 = (u / 4) ^ 3 := by ring
  rw [h1]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

/-! ### The doubling radius -/

/-- The real inequality `c e^{-21T/2} 32^{12 ⌊T / log 32⌋} > 1` for large `T`. -/
lemma eventually_one_lt (c : ℝ) (hc : 0 < c) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    1 < c * Real.exp (-(7 / 2) * T) ^ 3 * (32 : ℝ) ^ (12 * ⌊T / Real.log 32⌋₊) := by
  set L := Real.log 32 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  refine ⟨(12 * L - Real.log c) / (3 / 2), fun T hT => ?_⟩
  set N := ⌊T / L⌋₊ with hN
  have hNL : T - L < N * L := by
    have := Nat.lt_floor_add_one (T / L)
    rw [← hN, div_lt_iff₀ hLpos] at this
    linarith
  have h32 : (32 : ℝ) ^ (12 * N) = Real.exp (((12 * N : ℕ) : ℝ) * L) := by
    rw [Real.exp_nat_mul, hL, Real.exp_log (by norm_num)]
  have hexp : Real.exp (-(7 / 2) * T) ^ 3 = Real.exp (((3 : ℕ) : ℝ) * (-(7 / 2) * T)) := by
    rw [Real.exp_nat_mul]
  rw [h32, hexp, ← Real.exp_log hc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.2
  push_cast
  have : (3 / 2) * T ≥ 12 * L - Real.log c := by
    rw [ge_iff_le, div_le_iff₀ (by norm_num)] at hT
    linarith
  nlinarith

/-- If the mass of `B(x,a)` is `≥ c a³` and `c a³ 32^{12N} > 1`, some radius `a 32^k` with
`k < N` has bounded growth under enlargement by `32`. -/
lemma exists_doubling_step (ν : Measure Torus) [IsProbabilityMeasure ν] (x : Torus)
    {a c : ℝ} (N : ℕ) (hbig : 1 < c * a ^ 3 * (32 : ℝ) ^ (12 * N))
    (ha : ENNReal.ofReal (c * a ^ 3) ≤ ν (Metric.closedBall x a)) :
    ∃ k < N, ν (Metric.closedBall x (32 * (a * 32 ^ k))) ≤
      32 ^ 12 * ν (Metric.closedBall x (a * 32 ^ k)) := by
  by_contra h
  push Not at h
  have hind : ∀ k ≤ N, ((32 : ENNReal) ^ 12) ^ k * ν (Metric.closedBall x a) ≤
      ν (Metric.closedBall x (a * 32 ^ k)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      calc ((32 : ENNReal) ^ 12) ^ (k + 1) * ν (Metric.closedBall x a)
          = 32 ^ 12 * (((32 : ENNReal) ^ 12) ^ k * ν (Metric.closedBall x a)) := by
            rw [pow_succ]; ring
        _ ≤ 32 ^ 12 * ν (Metric.closedBall x (a * 32 ^ k)) := by
            gcongr; exact ih hk'.le
        _ ≤ ν (Metric.closedBall x (32 * (a * 32 ^ k))) := (h k hk').le
        _ = ν (Metric.closedBall x (a * 32 ^ (k + 1))) := by
            congr 2; ring
  have hN : ((32 : ENNReal) ^ 12) ^ N * ENNReal.ofReal (c * a ^ 3) ≤
      ν (Metric.closedBall x (a * 32 ^ N)) :=
    (by gcongr : ((32 : ENNReal) ^ 12) ^ N * ENNReal.ofReal (c * a ^ 3) ≤
      ((32 : ENNReal) ^ 12) ^ N * ν (Metric.closedBall x a)).trans (hind N le_rfl)
  have hle1 := hN.trans prob_le_one
  have hconv : ((32 : ENNReal) ^ 12) ^ N = ENNReal.ofReal ((32 : ℝ) ^ (12 * N)) := by
    rw [← pow_mul, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hconv, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at hle1
  linarith

/-- **`lem:disks`.** For `ν`-almost every `x`, along any scales `T_r → ∞`, eventually some radius
`R ∈ [e^{-7T/2}, e^{-5T/2}]` has bounded growth `ν(B(x,32R)) ≤ 32¹² ν(B(x,R))`, with
`ν(B(x,32R)) > 0`. -/
theorem ae_exists_doubling_radius (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] :
    ∀ᵐ x ∂ν, ∀ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop →
      ∀ᶠ r in Filter.atTop, ∃ R ∈ Set.Icc (Real.exp (-(7/2) * T r)) (Real.exp (-(5/2) * T r)),
        0 < ν (Metric.closedBall x (32 * R)) ∧
        ν (Metric.closedBall x (32 * R)) ≤ 32 ^ 12 * ν (Metric.closedBall x R) := by
  filter_upwards [ae_measure_ball_ge ν] with x ⟨c, hc, u₀, hu₀, hball⟩
  intro T hT
  obtain ⟨T₀, hT₀⟩ := eventually_one_lt c hc
  filter_upwards [hT.eventually_ge_atTop (max (max T₀ ((2 / 7) * -Real.log u₀)) 0)] with r hr
  set t := T r with ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) hr
  have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have htu : (2 / 7) * -Real.log u₀ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  set a := Real.exp (-(7 / 2) * t) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hau : a ≤ u₀ := by
    rw [ha, ← Real.exp_log hu₀]
    apply Real.exp_le_exp.2
    linarith
  have hmass := hball a ha0 hau
  set L := Real.log 32 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  set N := ⌊t / L⌋₊ with hN
  obtain ⟨k, hk, hgrow⟩ := exists_doubling_step ν x N (hT₀ t htT₀) hmass
  have hNL : (N : ℝ) * L ≤ t := by
    have := Nat.floor_le (div_nonneg ht0 hLpos.le)
    rw [← hN, le_div_iff₀ hLpos] at this
    exact this
  have h32k : (32 : ℝ) ^ k = Real.exp ((k : ℝ) * L) := by
    rw [Real.exp_nat_mul, hL, Real.exp_log (by norm_num)]
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.le
  refine ⟨a * 32 ^ k, ⟨?_, ?_⟩, ?_, hgrow⟩
  · exact le_mul_of_one_le_right ha0.le (one_le_pow₀ (by norm_num))
  · rw [h32k, ha, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  · refine lt_of_lt_of_le ?_ (measure_mono (Metric.closedBall_subset_closedBall
      (show a ≤ 32 * (a * 32 ^ k) by
        have : (1 : ℝ) ≤ 32 * 32 ^ k := by
          have := one_le_pow₀ (M₀ := ℝ) (a := 32) (by norm_num) (n := k)
          linarith
        nlinarith)))
    refine lt_of_lt_of_le ?_ hmass
    exact ENNReal.ofReal_pos.2 (by positivity)

end TorusEoA

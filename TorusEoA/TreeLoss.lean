import TorusEoA.TreeFinal

/-!
# `prop:tree` for the random pair (L700–733): the bookkeeping

Combines the union bound over net points and formal choices (`measure_witness_le`,
`TreeAE.lean`) with the per-test bound (`relaxed_test_bound`, `TreeFinal.lean`) at a dyadic
size `s ≍ δ/L`, and the summation and Borel–Cantelli (`treeLossBound_ae_of_bound`).

* `exists_dyadic_between`: a dyadic `2^{-l}` in `(y/2, y]`.
* `card_treeTuples_le`: at most `4 · 8^{4j}` formal choices.
* `treeDelta_succ_eq`: `δ_a = exp(−r B^{⌊j/J⌋})`, `δ_{j+1} = exp(−B r B^{⌊j/J⌋})` at depth
  `j + 1`.
* `FactorScheme.witness_bound`: the hypothesis of `treeLossBound_ae_of_bound` with
  `c = 2B − 4(κ+1)`.
* **`FactorScheme.treeLossBound_ae`**: `prop:tree` under `2(κ+1) < B`.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-- A dyadic number in `(y/2, y]` for `0 < y < 1`. -/
theorem exists_dyadic_between {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ∃ l : ℕ, (2 : ℝ)⁻¹ ^ l ≤ y ∧ y / 2 < (2 : ℝ)⁻¹ ^ l := by
  classical
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n ≤ y := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hy (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨n, hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    linarith
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ (2 : ℝ)⁻¹ ^ m ≤ y := Nat.find_min hex (by omega)
  rw [hm, pow_succ]
  push Not at hlt
  linarith

namespace FactorScheme

open ConservativePair (treeDelta selA reducedWords mem_reducedWords)

lemma card_reducedWords_le (m : ℕ) : (reducedWords m).card ≤ 4 ^ m := by
  classical
  unfold reducedWords
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rfl

lemma card_treeWords_le (j : ℕ) : (treeWords j).card ≤ 8 ^ j := by
  classical
  unfold treeWords
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ m ∈ Finset.range (j + 1), (reducedWords m).card ≤ ∑ _m ∈ Finset.range (j + 1), 4 ^ j :=
        Finset.sum_le_sum fun m hm => (card_reducedWords_le m).trans
          (Nat.pow_le_pow_right (by norm_num) (by simp at hm; omega))
    _ = (j + 1) * 4 ^ j := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 ^ j * 4 ^ j := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = 8 ^ j := by rw [← mul_pow]; norm_num

lemma card_treeTuples_le (j : ℕ) : (treeTuples j).card ≤ 4 * 8 ^ (4 * j) := by
  classical
  unfold treeTuples
  simp only [Finset.card_product, Finset.card_univ]
  have h := card_treeWords_le j
  have h4 : (treeWords j).card ^ 4 ≤ (8 ^ j) ^ 4 := Nat.pow_le_pow_left h 4
  rw [← pow_mul, mul_comm j 4] at h4
  have : Fintype.card (Bool × Bool) = 4 := rfl
  rw [this]
  calc 4 * ((treeWords j).card * ((treeWords j).card * ((treeWords j).card *
      (treeWords j).card))) = 4 * (treeWords j).card ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h4

lemma treeDelta_succ_eq (B : ℝ) {J : ℕ} (hJ : 1 ≤ J) (r j : ℕ) :
    treeDelta B J r (selA J (j + 1)) = Real.exp (-(r * B ^ (j / J))) ∧
      treeDelta B J r (j + 1) = Real.exp (-(B * (r * B ^ (j / J)))) := by
  unfold treeDelta selA
  have h1 : (J * ((j + 1 - 1) / J) + J - 1) / J = j / J := by
    rw [Nat.add_sub_cancel]
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [show (J' + 1) * (j / (J' + 1)) + (J' + 1) - 1 = J' + (J' + 1) * (j / (J' + 1)) by
      rw [Nat.add_sub_assoc (by omega)]; omega]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (j + 1 + J - 1) / J = j / J + 1 := by
    rw [show j + 1 + J - 1 = j + J by omega, Nat.add_div_right _ (by omega)]
  rw [h1, h2, pow_succ]
  constructor
  · congr 1; ring
  · congr 1; ring

/-- **The real estimate of eq:tree** for one depth: the union-bound factors `4^n`, the
formal choices `4 · 8^{4j}` and the per-test bound `(4^l)² ((1/4) a_s⁻² (4u)²)²` multiply to
at most `K₁ M^j e^{−(2B − 4(κ+1)) D}`, where `δ = e^{−D}`, `u = e^{−BD}`, `s = 2^{-l} > δ/(200L)`
and `2^{-n} > u/(4 L^j)`. -/
lemma tree_real (ε κ L B D : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hL : 1 ≤ L) (jj : ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsl : Real.exp (-D) / (200 * L) < s)
    (htl : Real.exp (-(B * D)) / (4 * L ^ jj) < t) :
    t⁻¹ ^ 2 * (4 * 8 ^ (4 * jj)) * ((s⁻¹ ^ 2) ^ 2 * ((4 : ℝ)⁻¹ * ((ε * s ^ κ) ^ 2)⁻¹ *
        (2 * (2 * Real.exp (-(B * D)))) ^ 2) ^ 2) ≤
      (16 * 4 * ε⁻¹ ^ 4 * 16 * (200 * L) ^ 4 * ((200 * L) ^ κ) ^ 4) * (4096 * L ^ 2) ^ jj *
        Real.exp (-((2 * B - 4 * (κ + 1)) * D)) := by
  have hL0 : 0 < L := by linarith
  have hLj : 0 < L ^ jj := pow_pos hL0 _
  have hQ : 0 < (200 * L) ^ κ := Real.rpow_pos_of_pos (by positivity) _
  have hsk : 0 < s ^ κ := Real.rpow_pos_of_pos hs _
  -- the three inverse bounds
  have h1 : t⁻¹ ≤ 4 * L ^ jj * Real.exp (B * D) := by
    rw [div_lt_iff₀ (by positivity)] at htl
    rw [inv_le_comm₀ ht (by positivity)]
    have : (4 * L ^ jj * Real.exp (B * D))⁻¹ = Real.exp (-(B * D)) / (4 * L ^ jj) := by
      rw [Real.exp_neg]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  have h2 : s⁻¹ ≤ 200 * L * Real.exp D := by
    rw [div_lt_iff₀ (by positivity)] at hsl
    rw [inv_le_comm₀ hs (by positivity)]
    have : (200 * L * Real.exp D)⁻¹ = Real.exp (-D) / (200 * L) := by
      rw [Real.exp_neg]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  have h3 : (s ^ κ)⁻¹ ≤ (200 * L) ^ κ * Real.exp (κ * D) := by
    rw [← Real.inv_rpow hs.le]
    calc s⁻¹ ^ κ ≤ (200 * L * Real.exp D) ^ κ :=
          Real.rpow_le_rpow (inv_nonneg.2 hs.le) h2 hκ.le
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm D]
  have e1 : t⁻¹ ^ 2 * (4 * 8 ^ (4 * jj)) * ((s⁻¹ ^ 2) ^ 2 * ((4 : ℝ)⁻¹ * ((ε * s ^ κ) ^ 2)⁻¹ *
      (2 * (2 * Real.exp (-(B * D)))) ^ 2) ^ 2) =
      16 * 4 * 8 ^ (4 * jj) * ε⁻¹ ^ 4 * t⁻¹ ^ 2 * s⁻¹ ^ 4 * ((s ^ κ)⁻¹) ^ 4 *
        Real.exp (-(B * D)) ^ 4 := by
    field_simp
    ring
  rw [e1]
  calc 16 * 4 * 8 ^ (4 * jj) * ε⁻¹ ^ 4 * t⁻¹ ^ 2 * s⁻¹ ^ 4 * ((s ^ κ)⁻¹) ^ 4 *
        Real.exp (-(B * D)) ^ 4
      ≤ 16 * 4 * 8 ^ (4 * jj) * ε⁻¹ ^ 4 * (4 * L ^ jj * Real.exp (B * D)) ^ 2 *
          (200 * L * Real.exp D) ^ 4 * ((200 * L) ^ κ * Real.exp (κ * D)) ^ 4 *
          Real.exp (-(B * D)) ^ 4 := by
        gcongr
    _ = _ := by
        have e2 : (4096 * L ^ 2) ^ jj = 8 ^ (4 * jj) * (L ^ jj) ^ 2 := by
          rw [mul_pow, pow_mul, ← pow_mul, mul_comm 2 jj, pow_mul]; norm_num
        rw [e2]
        have e3 : Real.exp (B * D) ^ 2 * Real.exp D ^ 4 * Real.exp (κ * D) ^ 4 *
            Real.exp (-(B * D)) ^ 4 = Real.exp (-((2 * B - 4 * (κ + 1)) * D)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [← e3]
        ring

lemma const_exp_le (K₁ M c D : ℝ) (hK₁ : 0 < K₁) (hM : 1 ≤ M) (j : ℕ) :
    K₁ * M ^ (j + 1) * Real.exp (-(c * D)) ≤
      Real.exp ((|Real.log K₁| + Real.log M) * (j + 2) - c * D) := by
  have hM0 : 0 < M := by linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [show K₁ * M ^ (j + 1) * Real.exp (-(c * D)) =
      Real.exp (Real.log K₁ + (j + 1 : ℕ) * Real.log M - c * D) by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hK₁, Real.exp_nat_mul,
      Real.exp_log hM0, neg_mul_eq_neg_mul, neg_mul]]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log K₁ ≤ |Real.log K₁| := le_abs_self _
  have h2 : 0 ≤ |Real.log K₁| := abs_nonneg _
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- The per-depth form of the four `ENNReal` factors as one real number. -/
lemma ennreal_factors (n l : ℕ) (N : ℕ) (a u : ℝ) (ha : 0 < a) :
    (4 : ℝ≥0∞) ^ n * (N : ℝ≥0∞) * (((4 : ℝ≥0∞) ^ l) ^ 2 * ((4 : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal ((a ^ 2)⁻¹) * ENNReal.ofReal ((2 * (2 * u)) ^ 2)) ^ 2) =
    ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n)⁻¹ ^ 2 * N * ((((2 : ℝ)⁻¹ ^ l)⁻¹ ^ 2) ^ 2 *
      ((4 : ℝ)⁻¹ * (a ^ 2)⁻¹ * (2 * (2 * u)) ^ 2) ^ 2)) := by
  have h4 : ∀ m : ℕ, (4 : ℝ≥0∞) ^ m = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m)⁻¹ ^ 2) := by
    intro m
    have e : ((2 : ℝ)⁻¹ ^ m)⁻¹ ^ 2 = (4 : ℝ) ^ m := by
      rw [← inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [h4 n, h4 l, ← ENNReal.ofReal_natCast, show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 4⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 1000000 in
/-- **The hypothesis of `treeLossBound_ae_of_bound`** (eq:tree): with `c = 2B − 4(κ+1)`. -/
theorem witness_bound (Sc : FactorScheme) {B : ℝ} (hB : 2 * (Sc.κ + 1) < B) {J : ℕ}
    (hJ : 1 ≤ J) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ j : ℕ,
      paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x (j + 1)} ≤
        ENNReal.ofReal (Real.exp (K * (j + 2) - c * r * B ^ (j / J))) := by
  obtain ⟨ρ₀, hρ₀, Hrel⟩ := relaxed_test_bound
  have hκ3 := Sc.hκ
  have hε := Sc.hε
  have hL2 := Sc.hL
  have hC0 := Sc.motionC_nonneg
  set ε := Sc.ε
  set κ := Sc.κ
  set L := Sc.L
  set C := Sc.motionC
  have hB1 : 1 < B := by linarith
  set c := 2 * B - 4 * (κ + 1) with hc_def
  have hc : 0 < c := by linarith
  set K₁ := 16 * 4 * ε⁻¹ ^ 4 * 16 * (200 * L) ^ 4 * ((200 * L) ^ κ) ^ 4
  have hK₁ : 0 < K₁ := by
    have : 0 < (200 * L) ^ κ := Real.rpow_pos_of_pos (by positivity) _
    positivity
  set M := 4096 * L ^ 2
  have hM : 1 ≤ M := by nlinarith
  refine ⟨c, |Real.log K₁| + Real.log M, hc,
    add_nonneg (abs_nonneg _) (Real.log_nonneg hM), ?_⟩
  -- smallness
  set η : ℝ := min (1 / 4) (min ρ₀ (min (ρ₀ / ε) (1 / (2 * (C + 1) * (ε + 1)))))
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (-Real.log η)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log 10 / (B - 1))
  refine ⟨max (max N₁ N₂) 1, fun r hr j => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_trans (le_max_right _ _) hr
  have hrN₁ : (N₁ : ℝ) ≤ r := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrN₂ : (N₂ : ℝ) ≤ r := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  set q := j / J
  set D := (r : ℝ) * B ^ q with hD_def
  have hBq : 1 ≤ B ^ q := one_le_pow₀ hB1.le
  have hDr : (r : ℝ) ≤ D := le_mul_of_one_le_right (by linarith) hBq
  obtain ⟨hδe, hue⟩ := treeDelta_succ_eq B hJ r j
  set δ := treeDelta B J r (selA J (j + 1))
  set u := treeDelta B J r (j + 1)
  have hδ0 : 0 < δ := by rw [hδe]; exact Real.exp_pos _
  have hu0 : 0 < u := by rw [hue]; exact Real.exp_pos _
  have hδη : δ ≤ η := by
    rw [hδe]
    calc Real.exp (-D) ≤ Real.exp (-(N₁ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η := Real.exp_log hη
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηρ : η ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηρε : η ≤ ρ₀ / ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηC : η ≤ 1 / (2 * (C + 1) * (ε + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huδ : u < δ / 10 := by
    rw [hue, hδe]
    have h1 : Real.log 10 < (B - 1) * r := by
      rw [div_lt_iff₀ (by linarith)] at hN₂; nlinarith
    have h2 : Real.exp (-(B * D)) = Real.exp (-D) * Real.exp (-((B - 1) * D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-((B - 1) * D)) < 1 / 10 := by
      rw [show (1 : ℝ) / 10 = Real.exp (-Real.log 10) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      exact Real.exp_lt_exp.mpr (by nlinarith)
    rw [h2]
    have := Real.exp_pos (-D)
    nlinarith
  have hu4 : 4 * u < 1 := by linarith
  -- the size `s = 2^{-l} ∈ (δ/(200L), δ/(100L)]`
  have hL0 : 0 < L := by linarith
  obtain ⟨l, hl1, hl2⟩ := exists_dyadic_between (y := δ / (100 * L)) (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith)
  set s := (2 : ℝ)⁻¹ ^ l with hs_def
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ δ := hl1.trans (div_le_self hδ0.le (by nlinarith))
  have hsη : s ≤ η := hsδ.trans hδη
  have hs1 : s ≤ 1 := by linarith
  have hsk : s ^ κ ≤ s ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by push_cast; linarith)
  have hsk0 : 0 < s ^ κ := Real.rpow_pos_of_pos hs0 _
  have hCs : (C + 1) * (ε + 1) * s ≤ 1 / 2 := by
    have := hsη.trans hηC
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs3 : s ^ 3 ≤ s := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs2 hs0.le
      _ = s := one_mul s
  have hamp : ampA ε κ s = ε * s ^ κ := rfl
  have hCa : C * ampA ε κ s ≤ s / 2 := by
    rw [hamp]
    have : C * (ε * s ^ κ) ≤ C * (ε * s ^ 3) := by gcongr
    have h2 : C * ε * s ^ 3 ≤ ((C + 1) * (ε + 1) * s) * s := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith
      nlinarith [mul_nonneg hC0 hε.le]
    nlinarith
  have hcond1 : s ≤ ρ₀ := hsη.trans hηρ
  have hcond2 : C * ampA ε κ s < s := by linarith
  have hcond3 : ampA ε κ s ≤ ρ₀ := by
    rw [hamp]
    have : ε * s ^ κ ≤ ε * s := by gcongr; exact hsk.trans hs3
    have h2 : ε * s ≤ ρ₀ := by
      have := hsη.trans hηρε
      rw [le_div_iff₀ hε] at this; linarith
    linarith
  have hcond4 : ampD ε κ s ≤ 1 := by
    unfold ampD
    rw [hamp, div_le_one hs0]
    have : ε * s ^ κ ≤ ε * s ^ 3 := by gcongr
    have h2 : ε * s ^ 3 ≤ s := by
      have : ε * s ≤ 1 / 2 := by nlinarith
      nlinarith [sq_nonneg s]
    linarith
  have hcond5 : 5 * s + 2 * C * ampA ε κ s ≤ δ / 10 / L := by
    have : s ≤ δ / (100 * L) := hl1
    rw [div_div]
    have h6 : 6 * s ≤ δ / (10 * L) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    nlinarith
  -- the net level `n`
  have hLj : 1 ≤ L ^ (j + 1) := one_le_pow₀ (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_dyadic_between (y := u / (2 * L ^ (j + 1))) (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith)
  have hn : 2 * Sc.L ^ (j + 1) * (2 : ℝ)⁻¹ ^ n ≤ u := by
    rw [le_div_iff₀ (by positivity)] at hn1; linarith
  -- the union bound and the per-test bound
  have hP := Sc.measure_witness_le B J r (j + 1) n hn _ fun k t _ =>
    Hrel Sc (treeNetPoint n k) (selA J (j + 1)) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 l hu0
      huδ hu4 hcond1 hcond2 hcond3 hcond4 hcond5
  refine hP.trans ?_
  have hcard : ((treeTuples (j + 1)).card : ℝ≥0∞) ≤ ((4 * 8 ^ (4 * (j + 1)) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_treeTuples_le (j + 1)
  calc (4 : ℝ≥0∞) ^ n * ((treeTuples (j + 1)).card : ℝ≥0∞) * (((4 : ℝ≥0∞) ^ l) ^ 2 *
        ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA ε κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * (2 * u)) ^ 2)) ^ 2)
      ≤ (4 : ℝ≥0∞) ^ n * ((4 * 8 ^ (4 * (j + 1)) : ℕ) : ℝ≥0∞) * (((4 : ℝ≥0∞) ^ l) ^ 2 *
        ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA ε κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * (2 * u)) ^ 2)) ^ 2) := by gcongr
    _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n)⁻¹ ^ 2 * ((4 * 8 ^ (4 * (j + 1)) : ℕ) : ℝ) *
        ((s⁻¹ ^ 2) ^ 2 * ((4 : ℝ)⁻¹ * ((ε * s ^ κ) ^ 2)⁻¹ * (2 * (2 * u)) ^ 2) ^ 2)) :=
        ennreal_factors n l _ _ u (by rw [hamp] at hcond3 ⊢; positivity)
    _ ≤ ENNReal.ofReal (Real.exp ((|Real.log K₁| + Real.log M) * (j + 2) - c * r * B ^ q)) := by
        apply ENNReal.ofReal_le_ofReal
        have ht := tree_real ε κ L B D hε (by linarith) (by linarith) (j + 1) hs0
          (t := (2 : ℝ)⁻¹ ^ n) (by positivity)
          (by rw [← hδe, show δ / (200 * L) = δ / (100 * L) / 2 by field_simp; ring]
              exact hl2)
          (by rw [← hue, show u / (4 * L ^ (j + 1)) = u / (2 * L ^ (j + 1)) / 2 by
                field_simp; ring]
              exact hn2)
        rw [← hue] at ht
        push_cast
        refine ht.trans ?_
        have := const_exp_le K₁ M c D hK₁ hM j
        rw [show c * r * B ^ q = c * D by rw [hD_def]; ring]
        exact this

/-- **`prop:tree` for the random pair** (L605–611, L700–733): under `2(κ+1) < B`, almost surely
every pair satisfying `FixNondegenerate` (the conclusion of `lem:graph`) has `TreeLossBound`. -/
theorem treeLossBound_ae (Sc : FactorScheme) {B : ℝ} (hB : 2 * (Sc.κ + 1) < B) {J : ℕ}
    (hJ : 1 ≤ J) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).FixNondegenerate → (Sc.pair ω).TreeLossBound B J := by
  obtain ⟨c, K, hc, hK, r₀, H⟩ := witness_bound Sc hB hJ
  have hB1 : 1 < B := by linarith [Sc.hκ]
  exact Sc.treeLossBound_ae_of_bound hB1 hJ hc hK r₀ H

end FactorScheme

end TorusEoA

import TorusEoA.ShortLemmaFinal
import TorusEoA.OrbitTree

/-!
# `lem:short` in final form

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L831–857,
with the scales of L736–755 (eq:scales, eq:n, eq:order).

* `exists_core_centre`: the size-`2^{-l}` cores cover the torus.
* `paramLaw_not_cube`: each factor parameter lies in `[−1,1]⁵` almost surely.
* `shortExp`, `shortExp_spec`, `two_pow_shortExp_le`: `s_r = 2^{-l_r}` with `l_r` minimal,
  `2^{-l_r} ≤ δ_k²`, `2^{l_r} ≤ 2/δ_k²`.
* `eventually_shortDelta_le`, `pow_ceil_le_sqrt_three`, `short_side`, `short_cost_algebra`,
  `short_cost_eventually`: the asymptotics (side conditions and the cost per path).
* `FactorScheme.short_private_bound_fin`: `short_private_bound` indexed by `Fin q` with an
  injective choice of factors.
* **`FactorScheme.short_lemma`**: `lem:short` (union bound over lists of one early time and one
  core per path; non-injective lists are empty by `factor_ne_of_private`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace TorusEoA

/-! ### Step 1: the cores of one size cover the torus -/

/-- **Core covering.** Every torus point is within `s = 2^{-l}` of the centre of some size-`s`
factor (floor of `2^l` times the fractional part, coordinatewise). -/
theorem exists_core_centre (y : Torus) (g : Bool) (l : ℕ) :
    ∃ c : Fin (2 ^ l) × Fin (2 ^ l),
      dist y (tproj (FactorIndex.mk g l c).centre) ≤ (FactorIndex.mk g l c).size := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
  set N : ℕ := 2 ^ l with hNdef
  have hN : (0 : ℝ) < N := by positivity
  set u : R2 := fun k => Int.fract (x k) with hudef
  have hu : tproj x = tproj u := by
    rw [← tproj_add_lat u (fun k => ⌊x k⌋)]
    congr 1
    funext k
    simp [u, lat, Int.fract_add_floor]
  have hlt : ∀ k, ⌊(N : ℝ) * u k⌋₊ < N := fun k => by
    rw [Nat.floor_lt (by positivity)]
    have h1 := Int.fract_lt_one (x k)
    have h2 : (N : ℝ) * u k < N * 1 := mul_lt_mul_of_pos_left h1 hN
    simpa using h2
  have hsize : ∀ c : Fin (2 ^ l) × Fin (2 ^ l), (FactorIndex.mk g l c).size = (N : ℝ)⁻¹ := by
    intro c
    simp [FactorIndex.size, N, inv_pow]
  refine ⟨(⟨⌊(N : ℝ) * u 0⌋₊, hlt 0⟩, ⟨⌊(N : ℝ) * u 1⌋₊, hlt 1⟩), ?_⟩
  show dist (tproj x) _ ≤ _
  rw [hu, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
  rw [hsize]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hcoord : ∀ k : Fin 2, (FactorIndex.mk g l (⟨⌊(N : ℝ) * u 0⌋₊, hlt 0⟩,
      ⟨⌊(N : ℝ) * u 1⌋₊, hlt 1⟩)).centre k = (N : ℝ)⁻¹ * ⌊(N : ℝ) * u k⌋₊ := by
    intro k
    rw [FactorIndex.centre, hsize]
    fin_cases k <;> simp
  rw [Pi.sub_apply, hcoord k, Real.norm_eq_abs]
  have hv : 0 ≤ (N : ℝ) * u k := mul_nonneg hN.le (Int.fract_nonneg _)
  have h1 := Nat.floor_le hv
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * u k)
  have e : u k - (N : ℝ)⁻¹ * ⌊(N : ℝ) * u k⌋₊ = (N : ℝ)⁻¹ * ((N : ℝ) * u k - ⌊(N : ℝ) * u k⌋₊) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hN)]
  calc (N : ℝ)⁻¹ * |(N : ℝ) * u k - ⌊(N : ℝ) * u k⌋₊| ≤ (N : ℝ)⁻¹ * 1 := by
        gcongr
        rw [abs_le]
        constructor <;> linarith
    _ = (N : ℝ)⁻¹ := mul_one _

/-! ### Step 2: the parameter cube is almost sure -/

/-- Each factor's parameter lies in the cube `[−1,1]⁵` almost surely. -/
theorem paramLaw_not_cube (i : FactorIndex) :
    paramLaw {ω | ω i ∉ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)} = 0 := by
  have hs : {ω : ParamSpace | ω i ∉ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)} =
      (fun ω : ParamSpace => ω i) ⁻¹' (Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1))ᶜ := rfl
  rw [hs, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, paramLaw,
    Measure.infinitePi_map_eval, factorLaw, smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    smul_zero]

/-! ### Step 4: the scales -/

open Classical in
/-- The dyadic exponent `l_r` of `lem:short`: the least `l` with `2^{-l} ≤ δ²` (`0` if there
is none, which happens only for `δ = 0`). The size is `s_r = 2^{-l_r} ∈ (δ²/2, δ²]`. -/
noncomputable def shortExp (δ : ℝ) : ℕ :=
  if h : ∃ l : ℕ, (2⁻¹ : ℝ) ^ l ≤ δ ^ 2 then Nat.find h else 0

theorem exists_two_inv_pow_le {δ : ℝ} (hδ : 0 < δ) : ∃ l : ℕ, (2⁻¹ : ℝ) ^ l ≤ δ ^ 2 := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (pow_pos hδ 2) (by norm_num : (2⁻¹ : ℝ) < 1)
  exact ⟨l, hl.le⟩

theorem shortExp_spec {δ : ℝ} (hδ : 0 < δ) : (2⁻¹ : ℝ) ^ shortExp δ ≤ δ ^ 2 := by
  classical
  have h := exists_two_inv_pow_le hδ
  simp only [shortExp, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- Minimality: `2^{l_r} ≤ 2/δ²`. -/
theorem two_pow_shortExp_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ shortExp δ ≤ 2 / δ ^ 2 := by
  classical
  have h := exists_two_inv_pow_le hδ
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hle1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  simp only [shortExp, h, ↓reduceDIte]
  rcases hl : Nat.find h with _ | l
  · rw [pow_zero, le_div_iff₀ hδ2]
    linarith
  · have hmin := Nat.find_min h (show l < Nat.find h by omega)
    rw [not_le, inv_pow, lt_inv_comm₀ hδ2 (by positivity)] at hmin
    rw [pow_succ, le_div_iff₀ hδ2]
    have : (2 : ℝ) ^ l * δ ^ 2 ≤ 1 := by
      have := mul_lt_mul_of_pos_right hmin hδ2
      rw [inv_mul_cancel₀ hδ2.ne'] at this
      exact this.le
    nlinarith

theorem shortDelta_le_exp {B : ℝ} (hB : 1 ≤ B) (J r j : ℕ) :
    ConservativePair.treeDelta B J r j ≤ Real.exp (-(r : ℝ)) := by
  unfold ConservativePair.treeDelta
  apply Real.exp_le_exp.mpr
  have h1 : (1 : ℝ) ≤ B ^ ((j + J - 1) / J) := one_le_pow₀ hB
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem shortDelta_pos (B : ℝ) (J r j : ℕ) : 0 < ConservativePair.treeDelta B J r j :=
  Real.exp_pos _

/-- `δ_k → 0` along the scales. -/
theorem eventually_shortDelta_le {B : ℝ} (hB : 1 ≤ B) (K J : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ r : ℕ in atTop, ConservativePair.treeDelta B J r (K * r) ≤ θ := by
  have ht : Tendsto (fun r : ℕ => Real.exp (-(r : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hθ)] with r hr
  exact (shortDelta_le_exp hB J r (K * r)).trans hr.le

/-- (eq:order): `B^{⌈Kr/J⌉} ≤ B · 3^{r/2}` when `B^{2K} ≤ 3^J`, i.e. `B^{K/J} ≤ 3^{1/2}`. -/
theorem pow_ceil_le_sqrt_three {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) (r : ℕ) :
    B ^ ((K * r + J - 1) / J) ≤ B * Real.sqrt 3 ^ r := by
  set m := (K * r + J - 1) / J
  have hB0 : 0 ≤ B := by linarith
  have h1 : m * J ≤ K * r + J := (Nat.div_mul_le_self _ _).trans (by omega)
  have h2 : (B ^ (2 * m)) ^ J ≤ (3 ^ r * B ^ 2) ^ J :=
    calc (B ^ (2 * m)) ^ J = B ^ (2 * (m * J)) := by ring
      _ ≤ B ^ (2 * (K * r + J)) := pow_le_pow_right₀ hB (by omega)
      _ = (B ^ (2 * K)) ^ r * (B ^ 2) ^ J := by ring
      _ ≤ (3 ^ J) ^ r * (B ^ 2) ^ J := by gcongr
      _ = (3 ^ r * B ^ 2) ^ J := by ring
  have h3 : B ^ (2 * m) ≤ 3 ^ r * B ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : J ≠ 0)).1 h2
  have e : (B * Real.sqrt 3 ^ r) ^ 2 = 3 ^ r * B ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
    ring
  have h4 : (B ^ m) ^ 2 ≤ (B * Real.sqrt 3 ^ r) ^ 2 := by
    rw [e, ← pow_mul, mul_comm m 2]
    exact h3
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h4

/-- The side conditions of `short_private_bound` and `factor_ne_of_private` at a size
`s ≤ δ²`, once `δ` is small. -/
theorem short_side {ε κ mC d₀ L δ s : ℝ} (hε : 0 < ε) (hκ : 3 ≤ κ) (hL : 0 < L) (hs : 0 < s)
    (hsδ : s ≤ δ ^ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hθ2 : (|mC| + 1) * ε * δ ≤ 1 / 2)
    (hθ3 : ε * δ ≤ 1) (hθ4 : ε * δ ≤ d₀) (hθ5 : (5 + 2 * (|mC| + 1) * ε) * δ * (32 * L) ≤ 1) :
    s ≤ 1 / 2 ∧ mC * ampA ε κ s < s ∧ ampA ε κ s ≤ 1 ∧ ampD ε κ s ≤ d₀ ∧
      5 * s + 2 * mC * ampA ε κ s ≤ δ / 16 / 2 / L ∧ 2 * s ≤ δ / 16 / 2 / L := by
  have hδs : s ≤ δ := hsδ.trans (by nlinarith)
  have hs1 : s ≤ 1 := by linarith
  have hsk : s ^ κ ≤ s * s := by
    have := Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith : (2 : ℝ) ≤ κ)
    rw [Real.rpow_two, sq] at this
    exact this
  have hA0 : 0 ≤ ampA ε κ s := mul_nonneg hε.le (Real.rpow_nonneg hs.le _)
  have hA : ampA ε κ s ≤ ε * s * s := by
    unfold ampA
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsk hε.le
  have hmA : mC * ampA ε κ s ≤ (|mC| + 1) * ampA ε κ s :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self mC]) hA0
  have hεs : ε * s ≤ ε * δ := mul_le_mul_of_nonneg_left hδs hε.le
  have hm1 : 0 ≤ |mC| + 1 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · calc mC * ampA ε κ s ≤ (|mC| + 1) * ampA ε κ s := hmA
      _ ≤ (|mC| + 1) * (ε * s * s) := mul_le_mul_of_nonneg_left hA hm1
      _ = ((|mC| + 1) * (ε * s)) * s := by ring
      _ ≤ ((|mC| + 1) * (ε * δ)) * s := by gcongr
      _ ≤ (1 / 2) * s := by gcongr; linarith
      _ < s := by linarith
  · calc ampA ε κ s ≤ ε * s * s := hA
      _ ≤ ε * δ * 1 := by gcongr
      _ ≤ 1 := by linarith
  · unfold ampD
    rw [div_le_iff₀ hs]
    calc ampA ε κ s ≤ ε * s * s := hA
      _ ≤ ε * δ * s := by gcongr
      _ ≤ d₀ * s := by gcongr
  · rw [div_div, div_div, le_div_iff₀ (by positivity)]
    have h1 : 5 * s + 2 * mC * ampA ε κ s ≤ (5 + 2 * (|mC| + 1) * ε) * δ ^ 2 := by
      have : 2 * mC * ampA ε κ s ≤ 2 * ((|mC| + 1) * (ε * s * s)) := by
        have := hmA.trans (mul_le_mul_of_nonneg_left hA hm1)
        linarith
      have h5 : 2 * ((|mC| + 1) * (ε * s * s)) ≤ 2 * (|mC| + 1) * ε * δ ^ 2 := by
        have : s * s ≤ δ ^ 2 := by nlinarith
        calc 2 * ((|mC| + 1) * (ε * s * s)) = 2 * (|mC| + 1) * ε * (s * s) := by ring
          _ ≤ 2 * (|mC| + 1) * ε * δ ^ 2 := by gcongr
      nlinarith
    calc (5 * s + 2 * mC * ampA ε κ s) * (16 * (2 * L))
        ≤ (5 + 2 * (|mC| + 1) * ε) * δ ^ 2 * (32 * L) := by
          rw [show (16 : ℝ) * (2 * L) = 32 * L by ring]
          gcongr
      _ = ((5 + 2 * (|mC| + 1) * ε) * δ * (32 * L)) * δ := by ring
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  · rw [div_div, div_div, le_div_iff₀ (by positivity)]
    have h2 : 2 * δ * (32 * L) ≤ 1 := by
      have : 2 * δ * (32 * L) ≤ (5 + 2 * (|mC| + 1) * ε) * δ * (32 * L) := by
        gcongr
        nlinarith
      linarith
    calc 2 * s * (16 * (2 * L)) ≤ 2 * δ ^ 2 * (32 * L) := by
          rw [show (16 : ℝ) * (2 * L) = 32 * L by ring]
          gcongr
      _ = (2 * δ * (32 * L)) * δ := by ring
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ

/-- The cost per path at size `s = P⁻¹`, `P = 2^l ≥ 1`, without the time and contraction
factors: `P² a_s⁻² d_s⁻³ ≤ ε⁻⁵ (P^κ)⁵`. -/
theorem short_cost_algebra {ε κ P C c₀ N Λ E : ℝ} (hε : 0 < ε) (hP : 1 ≤ P) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) :
    N * (P * P) * (C * (ampA ε κ P⁻¹ ^ 2)⁻¹ * (ampD ε κ P⁻¹ ^ 3)⁻¹ * Λ * (c₀ * E) ^ 2) ≤
      N * (C * c₀ ^ 2 * ε⁻¹ ^ 5) * (P ^ κ) ^ 5 * Λ * E ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hQ : 0 < P ^ κ := Real.rpow_pos_of_pos hP0 κ
  have hA : ampA ε κ P⁻¹ = ε * (P ^ κ)⁻¹ := by rw [ampA, Real.inv_rpow hP0.le]
  have hD : ampD ε κ P⁻¹ = ε * (P ^ κ)⁻¹ * P := by rw [ampD, hA, div_inv_eq_mul]
  rw [hD, hA]
  set Q := P ^ κ
  have e : N * (P * P) * (C * ((ε * Q⁻¹) ^ 2)⁻¹ * ((ε * Q⁻¹ * P) ^ 3)⁻¹ * Λ * (c₀ * E) ^ 2) =
      (N * (C * c₀ ^ 2 * ε⁻¹ ^ 5) * Q ^ 5 * Λ * E ^ 2) * P⁻¹ := by
    field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hP)

/-- **The asymptotics of `lem:short`** (L854–856 with eq:order). The number of choices per
path (`⌊ηn⌋` times and `4^{l_r}` cores) times the cost `C a_s⁻² d_s⁻³ L^{2(⌊ηn⌋+1)}
(c₀ e^{−an})²` is at most `e^{−an}` for all large `r`. -/
theorem short_cost_eventually {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {ε κ L C c₀ a η : ℝ} (hε : 0 < ε) (hκ : 3 ≤ κ) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hηL : η * Real.log L < a / 4) :
    ∀ᶠ r : ℕ in atTop,
      (⌊η * (3 : ℝ) ^ r⌋₊ : ℝ) * ((2 : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r)) *
        2 ^ shortExp (ConservativePair.treeDelta B J r (K * r))) *
        (C * (ampA ε κ ((2⁻¹ : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r))) ^ 2)⁻¹ *
          (ampD ε κ ((2⁻¹ : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r))) ^ 3)⁻¹ *
          L ^ (2 * (⌊η * (3 : ℝ) ^ r⌋₊ + 1)) * (c₀ * Real.exp (-a * 3 ^ r)) ^ 2) ≤
        Real.exp (-a * 3 ^ r) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  set K₀ := C * c₀ ^ 2 * ε⁻¹ ^ 5 with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set A₁ := K₀ * (2 ^ κ) ^ 5 * L ^ 2 + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set M := |Real.log A₁| + 2 + 10 * κ * B with hM
  have hM0 : 0 < M := by positivity
  have hsq3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hsq3
  have hpos : 0 < a / (2 * M) := by positivity
  filter_upwards [ht.eventually (ge_mem_nhds hpos), eventually_ge_atTop 1] with r hr hr1
  simp only [pow_one] at hr
  set δ := ConservativePair.treeDelta B J r (K * r) with hδdef
  set l := shortExp δ
  set N := ⌊η * (3 : ℝ) ^ r⌋₊ with hNdef
  set n : ℝ := (3 : ℝ) ^ r with hn
  set u : ℝ := Real.sqrt 3 ^ r with hu
  set m := (K * r + J - 1) / J with hm
  set X : ℝ := r * B ^ m with hX
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu1 : 1 ≤ u := one_le_pow₀ hsq3.le
  have hnu : n = u * u := by
    rw [hn, hu, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hδX : δ = Real.exp (-X) := by
    rw [hδdef, ConservativePair.treeDelta, hX, neg_mul]
  have hδ0 : 0 < δ := shortDelta_pos B J r (K * r)
  have hδ1 : δ ≤ 1 := (shortDelta_le_exp hB J r (K * r)).trans
    (Real.exp_le_one_iff.2 (by simp))
  -- the size
  have hP1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hPδ : (2 : ℝ) ^ l ≤ 2 * Real.exp (2 * X) := by
    refine (two_pow_shortExp_le hδ0 hδ1).trans_eq ?_
    rw [hδX, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  have hPκ : (((2 : ℝ) ^ l) ^ κ) ^ 5 ≤ (2 ^ κ) ^ 5 * Real.exp (10 * κ * X) := by
    have h1 : ((2 : ℝ) ^ l) ^ κ ≤ 2 ^ κ * Real.exp (2 * X * κ) := by
      refine (Real.rpow_le_rpow (by positivity) hPδ hκ0).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul]
    calc (((2 : ℝ) ^ l) ^ κ) ^ 5 ≤ (2 ^ κ * Real.exp (2 * X * κ)) ^ 5 := by
          gcongr
      _ = (2 ^ κ) ^ 5 * Real.exp (10 * κ * X) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  -- the time factor
  have hn0 : 0 ≤ n := by positivity
  have hN : (N : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have hNn : (N : ℝ) ≤ n := hN.trans (by nlinarith)
  have hLN : L ^ (2 * (N + 1)) ≤ L ^ 2 * Real.exp (η * n * Real.log L) ^ 2 := by
    have h1 : L ^ N ≤ Real.exp (η * n * Real.log L) :=
      calc L ^ N = Real.exp (Real.log L) ^ N := by rw [Real.exp_log hL0]
        _ = Real.exp (N * Real.log L) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (η * n * Real.log L) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hN hlogL)
    calc L ^ (2 * (N + 1)) = L ^ 2 * (L ^ N) ^ 2 := by ring
      _ ≤ L ^ 2 * Real.exp (η * n * Real.log L) ^ 2 := by gcongr
  have hX' : X ≤ r * (B * u) :=
    mul_le_mul_of_nonneg_left (pow_ceil_le_sqrt_three hB hJ hBKJ r) (Nat.cast_nonneg r)
  have h2exp : ∀ y, Real.exp (2 * y) = Real.exp y ^ 2 := fun y => by
    rw [sq, ← Real.exp_add, two_mul]
  have hn3 : Real.exp (r * Real.log 3) = n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [show (2⁻¹ : ℝ) ^ l = ((2 : ℝ) ^ l)⁻¹ from inv_pow 2 l]
  refine (short_cost_algebra hε hP1 (Nat.cast_nonneg N) hC (by positivity)).trans ?_
  calc (N : ℝ) * K₀ * (((2 : ℝ) ^ l) ^ κ) ^ 5 * L ^ (2 * (N + 1)) * Real.exp (-a * n) ^ 2
      ≤ n * K₀ * ((2 ^ κ) ^ 5 * Real.exp (10 * κ * X)) *
          (L ^ 2 * Real.exp (η * n * Real.log L) ^ 2) * Real.exp (-a * n) ^ 2 := by
        gcongr
    _ = (K₀ * (2 ^ κ) ^ 5 * L ^ 2) * n *
          (Real.exp (10 * κ * X) * Real.exp (η * n * Real.log L) ^ 2 *
            Real.exp (-a * n) ^ 2) := by ring
    _ ≤ A₁ * n * (Real.exp (10 * κ * X) * Real.exp (η * n * Real.log L) ^ 2 *
            Real.exp (-a * n) ^ 2) := by
        gcongr
        linarith
    _ = Real.exp (Real.log A₁ + r * Real.log 3 +
          (10 * κ * X + 2 * (η * n * Real.log L) + 2 * (-a * n))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hA₁0, hn3,
          h2exp, h2exp]
    _ ≤ Real.exp (-a * n) := by
        apply Real.exp_le_exp.2
        have hru : 0 ≤ (r : ℝ) * u := by positivity
        have h1 : Real.log A₁ ≤ |Real.log A₁| * (r * u) :=
          (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
            (one_le_mul_of_one_le_of_one_le hr1' hu1))
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
          linarith
        have h2 : (r : ℝ) * Real.log 3 ≤ 2 * (r * u) := by
          have : (r : ℝ) * Real.log 3 ≤ r * 2 :=
            mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg r)
          nlinarith
        have h3 : 10 * κ * X ≤ 10 * κ * B * (r * u) := by
          have : 10 * κ * X ≤ 10 * κ * (r * (B * u)) :=
            mul_le_mul_of_nonneg_left hX' (by positivity)
          linarith
        have h4 : M * (r * u) ≤ a / 2 * n := by
          have hu0 : 0 < u := by linarith
          rw [div_le_iff₀ hu0] at hr
          have : M * r ≤ a / 2 * u := by
            calc M * r ≤ M * (a / (2 * M) * u) := mul_le_mul_of_nonneg_left hr hM0.le
              _ = a / 2 * u := by field_simp
          have h' := mul_le_mul_of_nonneg_right this hu0.le
          calc M * (r * u) = M * r * u := by ring
            _ ≤ a / 2 * u * u := h'
            _ = a / 2 * (u * u) := by ring
            _ = a / 2 * n := congrArg (a / 2 * ·) hnu.symm
        have h5 : 2 * (η * n * Real.log L) ≤ a / 2 * n := by
          have : η * Real.log L * n ≤ a / 4 * n := mul_le_mul_of_nonneg_right hηL.le hn0
          have e : η * n * Real.log L = η * Real.log L * n := by ring
          linarith
        have hMe : M * (r * u) = |Real.log A₁| * (r * u) + 2 * (r * u) + 10 * κ * B * (r * u) := by
          rw [hM]
          ring
        linarith

/-! ### Step 3a: `short_private_bound` indexed by the paths -/

namespace FactorScheme

/-- **`short_private_bound` indexed by the paths.** As `short_private_bound`, with the `q`
paths indexed by `Fin q` and an injective choice `ι` of designated factors (the reindexing
`Fin q ≃ ι(Fin q)`). -/
theorem short_private_bound_fin :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (Sc : FactorScheme) {q : ℕ} (ι : Fin q → FactorIndex),
      Function.Injective ι → ∀ {τ : ℝ},
      (∀ p, (ι p).size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ (ι p).size < (ι p).size ∧
        ampA Sc.ε Sc.κ (ι p).size ≤ 1 ∧ ampD Sc.ε Sc.κ (ι p).size ≤ d₀ ∧
        5 * (ι p).size + 2 * Sc.motionC * ampA Sc.ε Sc.κ (ι p).size ≤ τ / 2 / Sc.L) →
      ∀ (x : Torus) (v : R2), ‖v‖ = 1 → ∀ (w : Fin q → List (Bool × Bool)) (t : Fin q → ℕ)
        (ht : ∀ p, t p < (w p).length),
      (∀ p k (hk : k < (w p).length), ((w p)[k]).2 = true) →
      (∀ p, (w p)[t p]'(ht p) = ((ι p).gen, true)) → ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw ({ω | ∀ p,
          ω (ι p) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((ι p).gen, true)
            (((Sc.pair ω).signedCM ((w p).take (t p))).torusMap x))
            (tproj (ι p).centre) ≤ (ι p).size ∧
          ∀ p' k, k < (w p').length → (p', k) ≠ (p, t p) →
            τ / 2 < dist (((Sc.pair ω).signedCM ((w p).take (t p))).torusMap x)
              (((Sc.pair ω).signedCM ((w p').take k)).torusMap x)} ∩
          {ω | ∀ p, ‖((Sc.pair ω).signedCM (w p)).derT x v‖ ≤ ε₀}) ≤
        ∏ p, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (ι p).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (ι p).size ^ 3)⁻¹ *
          ENNReal.ofReal (Sc.L ^ (2 * (t p + 1))) * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_private_bound
  refine ⟨C, d₀, hd₀, fun Sc q ι hι τ hS x v hv w t ht hfwd hti ε₀ hε₀ => ?_⟩
  classical
  set S : Finset FactorIndex := Finset.univ.image ι with hSdef
  let e : Fin q ≃ S := Equiv.ofBijective
    (fun p => ⟨ι p, Finset.mem_image_of_mem ι (Finset.mem_univ p)⟩)
    ⟨fun p p' h => hι (congrArg Subtype.val h), fun i => by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 i.2
      exact ⟨p, Subtype.ext hp⟩⟩
  have he : ∀ i : S, ι (e.symm i) = i := fun i => congrArg Subtype.val (e.apply_symm_apply i)
  have hS' : ∀ f ∈ S, f.size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ f.size < f.size ∧
      ampA Sc.ε Sc.κ f.size ≤ 1 ∧ ampD Sc.ε Sc.κ f.size ≤ d₀ ∧
      5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ τ / 2 / Sc.L := by
    intro f hf
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
    exact hS p
  have key := H Sc S hS' x v hv (fun i => w (e.symm i)) (fun i => t (e.symm i))
    (fun i => ht _) (fun j k hk => hfwd _ k hk) (fun i => by
      have := hti (e.symm i)
      rwa [he] at this) ε₀ hε₀
  refine (measure_mono (Set.inter_subset_inter ?_ ?_)).trans (key.trans_eq ?_)
  · intro ω hω i
    obtain ⟨h1, h2, h3⟩ := hω (e.symm i)
    rw [he] at h1 h2
    refine ⟨h1, h2, fun j k hk hne => h3 (e.symm j) k hk ?_⟩
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨e.symm.injective h.1, h.2⟩
  · intro ω hω i
    exact hω (e.symm i)
  · refine (Fintype.prod_equiv e _ _ fun p => ?_).symm
    rw [Equiv.symm_apply_apply]
    rfl

/-! ### `lem:short` -/

/-- **`lem:short`** (L831–857). Fix `a > 0`, `0 < η < 1/2` with `η log L < a/4`, a constant
`c₀ ≥ 0` (the paper's `2`) and `q`. Use the scales `n = 3^r`, `k = K r`, `τ = δ_k / 16`
(eq:n) with `δ_j = exp(−r B^{⌈j/J⌉})` (eq:delta), where `B ≥ 1`, `J ≥ 1` and
`B^{2K} ≤ 3^J`, i.e. `B^{K/J} ≤ 3^{1/2}` (eq:scales). Then for all large `r`, every bundle
point `z = (x, d)` and every tuple of `q` forward words of length `n`, the probability that
* every path has an early vertex `t` (`1 ≤ t ≤ ⌊ηn⌋`) private in the tuple at radius `τ/2`
  (farther than `τ/2` from every other vertex occurrence `(p', k)`, `0 ≤ k ≤ n`), and
* every path satisfies `‖D_x w d‖ ≤ c₀ e^{−an}`
is at most `e^{−aqn}`.

Norms: `d` is a unit vector of the sup norm (a `Dir` point) and `‖D_x w d‖` is the sup norm.
The paper's Euclidean version (unit Euclidean `v`, `|D_x w v| ≤ 2 e^{−an}`) follows with
`c₀ = 2√2`, applied to `d = v / ‖v‖_∞`. -/
theorem short_lemma (Sc : FactorScheme) {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {a η c₀ : ℝ} (ha : 0 < a) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hηL : η * Real.log Sc.L < a / 4) (hc₀ : 0 ≤ c₀) (q : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (z : Bundle) (w : Fin q → List (Bool × Bool)),
      (∀ p, (w p).length = 3 ^ r) → (∀ p k (hk : k < (w p).length), ((w p)[k]).2 = true) →
      paramLaw ({ω | ∀ p, ∃ t, 1 ≤ t ∧ t ≤ ⌊η * (3 : ℝ) ^ r⌋₊ ∧
          ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, t) →
            ConservativePair.treeDelta B J r (K * r) / 16 / 2 <
              dist (((Sc.pair ω).signedCM ((w p).take t)).torusMap z.1)
                (((Sc.pair ω).signedCM ((w p').take k)).torusMap z.1)} ∩
        {ω | ∀ p, ‖((Sc.pair ω).signedCM (w p)).derT z.1 z.2‖ ≤
          c₀ * Real.exp (-a * 3 ^ r)}) ≤
      ENNReal.ofReal (Real.exp (-a * q * 3 ^ r)) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_private_bound_fin
  have hL2 := Sc.hL
  have hL0 : 0 < Sc.L := by linarith
  have hε := Sc.hε
  have hm1 : 0 < |Sc.motionC| + 1 := by positivity
  have hev := (eventually_shortDelta_le hB K J (θ := 1 / 8) (by norm_num)).and <|
    (eventually_shortDelta_le hB K J (θ := 1 / (2 * ((|Sc.motionC| + 1) * Sc.ε)))
      (by positivity)).and <|
    (eventually_shortDelta_le hB K J (θ := 1 / Sc.ε) (by positivity)).and <|
    (eventually_shortDelta_le hB K J (θ := d₀ / Sc.ε) (by positivity)).and <|
    (eventually_shortDelta_le hB K J
      (θ := 1 / ((5 + 2 * (|Sc.motionC| + 1) * Sc.ε) * (32 * Sc.L))) (by positivity)).and <|
    short_cost_eventually hB hJ hBKJ Sc.hε Sc.hκ (by linarith) C.2 ha hη.le (by linarith) hηL
      (c₀ := c₀)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨r₀, fun r hr z w hlen hfwd => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hcost⟩ := hr₀ r hr
  set δ := ConservativePair.treeDelta B J r (K * r) with hδdef
  set l := shortExp δ with hldef
  set s : ℝ := (2⁻¹ : ℝ) ^ l with hsdef
  have hδ0 : 0 < δ := shortDelta_pos B J r (K * r)
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ δ ^ 2 := shortExp_spec hδ0
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4 h5
  have hside := short_side (mC := Sc.motionC) (d₀ := d₀) hε Sc.hκ hL0 hs0 hsδ hδ0
    (h1.trans (by norm_num)) (by linarith) (by linarith) (by linarith) (by linarith)
  -- `δ ≤ 1/8` gives `s ≤ δ² ≤ 1/64`, so the designated factors have `l ≥ 5`
  have hs32 : s ≤ 1 / 32 := hsδ.trans (by nlinarith)
  set N := ⌊η * (3 : ℝ) ^ r⌋₊ with hNdef
  have hNn : N < 3 ^ r := (Nat.floor_lt (by positivity)).2 (by
    push_cast
    have : (0 : ℝ) < 3 ^ r := by positivity
    nlinarith)
  set ε₀ := c₀ * Real.exp (-a * 3 ^ r) with hε₀def
  have hε₀ : 0 ≤ ε₀ := mul_nonneg hc₀ (Real.exp_pos _).le
  have hv : ‖(z.2 : R2)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
  set Y : ℝ := C * (ampA Sc.ε Sc.κ s ^ 2)⁻¹ * (ampD Sc.ε Sc.κ s ^ 3)⁻¹ *
    Sc.L ^ (2 * (N + 1)) * ε₀ ^ 2 with hYdef
  have hA0 : 0 ≤ ampA Sc.ε Sc.κ s := mul_nonneg hε.le (Real.rpow_nonneg hs0.le _)
  have hD0 : 0 ≤ ampD Sc.ε Sc.κ s := div_nonneg hA0 hs0.le
  have hY0 : 0 ≤ Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg C)
      (inv_nonneg.2 (sq_nonneg _))) (inv_nonneg.2 (pow_nonneg hD0 3)))
      (pow_nonneg hL0.le _)) (sq_nonneg _)
  -- the lists
  let X : ParamSpace → Fin q → ℕ → Torus := fun ω p t =>
    ((Sc.pair ω).signedCM ((w p).take t)).torusMap z.1
  let tL : (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → ℕ :=
    fun lst p => (lst p).1.val + 1
  let iL : (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → FactorIndex :=
    fun lst p => ⟨((w p).getD (tL lst p) (true, true)).1, l, (lst p).2⟩
  have htL : ∀ lst p, tL lst p < (w p).length := fun lst p => by
    rw [hlen p]
    have := (lst p).1.2
    simp only [tL]
    omega
  let E : (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))) → Set ParamSpace := fun lst =>
    {ω | ∀ p,
          ω (iL lst p) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((iL lst p).gen, true)
            (((Sc.pair ω).signedCM ((w p).take (tL lst p))).torusMap z.1))
            (tproj (iL lst p).centre) ≤ (iL lst p).size ∧
          ∀ p' k, k < (w p').length → (p', k) ≠ (p, tL lst p) →
            δ / 16 / 2 < dist (((Sc.pair ω).signedCM ((w p).take (tL lst p))).torusMap z.1)
              (((Sc.pair ω).signedCM ((w p').take k)).torusMap z.1)} ∩
          {ω | ∀ p, ‖((Sc.pair ω).signedCM (w p)).derT z.1 z.2‖ ≤ ε₀}
  let Nul : (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))) → Set ParamSpace := fun lst =>
    ⋃ p, {ω | ω (iL lst p) ∉ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)}
  have hNul : ∀ lst, paramLaw (Nul lst) = 0 := fun lst =>
    measure_iUnion_null fun p => paramLaw_not_cube _
  have hE : ∀ lst, paramLaw (E lst) ≤ ENNReal.ofReal Y ^ q := by
    intro lst
    by_cases hinj : Function.Injective (iL lst)
    · have hti : ∀ p, (w p)[tL lst p]'(htL lst p) = ((iL lst p).gen, true) := fun p => by
        show _ = (((w p).getD (tL lst p) (true, true)).1, true)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (htL lst p), Option.getD_some]
        exact Prod.ext rfl (hfwd p _ (htL lst p))
      refine (H Sc (iL lst) hinj (τ := δ / 16)
        (fun p => ⟨hs32, hside.2.1, hside.2.2.1, hside.2.2.2.1, hside.2.2.2.2.1⟩)
        z.1 z.2 hv w (tL lst) (htL lst) hfwd hti ε₀ hε₀).trans ?_
      have hA' : 0 ≤ (ampA Sc.ε Sc.κ s ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      have hD' : 0 ≤ (ampD Sc.ε Sc.κ s ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg hD0 3)
      have hLp : 0 ≤ Sc.L ^ (2 * (N + 1)) := pow_nonneg hL0.le _
      calc _ ≤ ∏ _p : Fin q, ENNReal.ofReal Y := by
            refine Finset.prod_le_prod fun p _ => ?_
            have hLt : Sc.L ^ (2 * (tL lst p + 1)) ≤ Sc.L ^ (2 * (N + 1)) :=
              pow_le_pow_right₀ (by linarith) (by have := (lst p).1.2; simp only [tL]; omega)
            rw [hYdef, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
              (NNReal.coe_nonneg C) hA') hD') hLp), ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
              (NNReal.coe_nonneg C) hA') hD'), ENNReal.ofReal_mul (mul_nonneg
              (NNReal.coe_nonneg C) hA'), ENNReal.ofReal_mul (NNReal.coe_nonneg C),
              ENNReal.ofReal_coe_nnreal]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal hLt) (by positivity)) (by positivity)
        _ = ENNReal.ofReal Y ^ q := by simp
    · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
      exfalso
      obtain ⟨hω, -⟩ := hω
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨p, p', heq, hne⟩ := hinj
      have hgen : (iL lst p').gen = (iL lst p).gen := congrArg FactorIndex.gen heq.symm
      have hc' := (hω p').2.1
      rw [hgen] at hc'
      exact Sc.factor_ne_of_private ω (iL lst p).gen _ _ (iL lst p) (iL lst p') (τ := δ / 16)
        hside.2.2.2.2.2 (hω p).2.1 hc'
        ((hω p).2.2 p' (tL lst p') (htL lst p') fun h => hne (congrArg Prod.fst h).symm) heq
  have hsub : ({ω | ∀ p, ∃ t, 1 ≤ t ∧ t ≤ N ∧
          ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, t) →
            δ / 16 / 2 < dist (((Sc.pair ω).signedCM ((w p).take t)).torusMap z.1)
                (((Sc.pair ω).signedCM ((w p').take k)).torusMap z.1)} ∩
        {ω | ∀ p, ‖((Sc.pair ω).signedCM (w p)).derT z.1 z.2‖ ≤ ε₀}) ⊆ ⋃ lst, (E lst ∪ Nul lst) := by
    rintro ω ⟨hω1, hω2⟩
    choose T hT1 hTN hTpriv using hω1
    let lt : Fin q → Fin N := fun p => ⟨T p - 1, by have := hT1 p; have := hTN p; omega⟩
    have htt : ∀ p, (lt p).val + 1 = T p := fun p => by have := hT1 p; simp only [lt]; omega
    have hcov := fun p => exists_core_centre
      (Sc.chiS ω (((w p).getD ((lt p).val + 1) (true, true)).1, true)
        (((Sc.pair ω).signedCM ((w p).take ((lt p).val + 1))).torusMap z.1))
      (((w p).getD ((lt p).val + 1) (true, true)).1) l
    choose c hc using hcov
    refine Set.mem_iUnion.2 ⟨fun p => (lt p, c p), ?_⟩
    by_cases hcube : ∀ p, ω (iL (fun p => (lt p, c p)) p) ∈
        Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)
    · left
      refine ⟨fun p => ⟨hcube p, hc p, fun p' k hk hne => ?_⟩, hω2⟩
      have := hTpriv p p' k hk.le (by rw [← htt p]; exact hne)
      rw [← htt p] at this
      exact this
    · right
      push Not at hcube
      obtain ⟨p, hp⟩ := hcube
      exact Set.mem_iUnion.2 ⟨p, hp⟩
  have hcard : Fintype.card (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))) =
      (N * (2 ^ l * 2 ^ l)) ^ q := by
    simp [Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ paramLaw (⋃ lst, (E lst ∪ Nul lst)) := measure_mono hsub
    _ ≤ ∑ lst, paramLaw (E lst ∪ Nul lst) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _lst : (Fin q → Fin N × (Fin (2 ^ l) × Fin (2 ^ l))), ENNReal.ofReal Y ^ q :=
        Finset.sum_le_sum fun lst _ => (measure_union_le _ _).trans (by rw [hNul, add_zero]; exact hE lst)
    _ = ENNReal.ofReal (((N : ℝ) * (2 ^ l * 2 ^ l) * Y) ^ q) := by
        have e1 : (((N * (2 ^ l * 2 ^ l)) ^ q : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (((N : ℝ) * (2 ^ l * 2 ^ l)) ^ q) := by
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, e1,
          ← ENNReal.ofReal_pow hY0, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    _ ≤ ENNReal.ofReal (Real.exp (-a * 3 ^ r) ^ q) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ q)
        exact hcost
    _ = ENNReal.ofReal (Real.exp (-a * q * 3 ^ r)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

end FactorScheme

end TorusEoA

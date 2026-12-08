import TorusEoA.BirkhoffStatement
import TorusEoA.SkewProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kingman's subadditive ergodic theorem from Birkhoff's theorem

`kingman_of_birkhoff : BirkhoffBoundedStatement → KingmanStatement` (linearly bounded case),
by the Katznelson–Weiss / Steele stopping-time argument:

* `lowerRate g x = liminf g n x / n` is measurable, bounded by `C`, and nondecreasing along `T`
  (`lowerRate_le_comp`), hence `T`-invariant a.e. (`ae_comp_eq_of_le`, `ae_iterate_eq`);
* `badSet g ε M`: no `n ∈ [1, M]` has `g n y ≤ n (lowerRate g y + ε)`; it decreases to `∅`;
* `block_bound`: greedy decomposition of `[0, N)` into good blocks and single steps,
  `g N x ≤ N (γ + ε) + 2C · #{k < N | T^k x ∈ badSet} + 2CM`;
* `ae_exists_limAvg_lt`: the Birkhoff limits of `1_{badSet}` have integral `μ (badSet)`
  (dominated convergence), so by Markov they become small a.e. as `M → ∞`;
* hence `limsup ≤ liminf + ε` a.e. for every `ε = 1/(j+1)`, and `g n x / n → lowerRate g x`.
-/

open MeasureTheory Filter Topology

namespace TorusEoA
namespace KingmanProof

variable {Ω : Type} [MeasurableSpace Ω]
set_option linter.unusedSectionVars false

/-- The lower rate `liminf g n x / n`. -/
noncomputable def lowerRate (g : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  liminf (fun n : ℕ => g n x / n) atTop

section Bounds

variable {g : ℕ → Ω → ℝ} {C : ℝ}

lemma abs_rate_le (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (n : ℕ) (x : Ω) :
    |g n x / n| ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hC]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact hg n x

lemma rate_bddAbove (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => g n x / n) :=
  isBoundedUnder_of ⟨C, fun n => (abs_le.1 (abs_rate_le hC hg n x)).2⟩

lemma rate_bddBelow (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => g n x / n) :=
  isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (abs_rate_le hC hg n x)).1⟩

lemma rate_cobdd (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => g n x / n) :=
  (rate_bddAbove hC hg x).isCoboundedUnder_flip

lemma lowerRate_ge (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    -C ≤ lowerRate g x :=
  le_liminf_of_le (rate_cobdd hC hg x)
    (Eventually.of_forall fun n => (abs_le.1 (abs_rate_le hC hg n x)).1)

lemma lowerRate_le (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    lowerRate g x ≤ C :=
  liminf_le_of_frequently_le
    (Frequently.of_forall fun n => (abs_le.1 (abs_rate_le hC hg n x)).2)
    (rate_bddBelow hC hg x)

lemma abs_lowerRate_le (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) (x : Ω) :
    |lowerRate g x| ≤ C :=
  abs_le.2 ⟨lowerRate_ge hC hg x, lowerRate_le hC hg x⟩

lemma measurable_lowerRate (hgm : ∀ n, Measurable (g n)) : Measurable (lowerRate g) :=
  Measurable.liminf fun n => (hgm n).div_const _

/-- Subadditivity with `m = 1` makes the lower rate nondecreasing along orbits. -/
lemma lowerRate_le_comp {T : Ω → Ω} (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n)
    (hsub : ∀ m n ω, g (m + n) ω ≤ g m ω + g n (T^[m] ω)) (x : Ω) :
    lowerRate g x ≤ lowerRate g (T x) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  set r' := (lowerRate g (T x) + r) / 2 with hr'
  have h1 : lowerRate g (T x) < r' := by rw [hr']; linarith
  have h2 : r' < r := by rw [hr']; linarith
  have hfreq : ∃ᶠ n in atTop, g n (T x) / n < r' :=
    frequently_lt_of_liminf_lt (rate_cobdd hC hg (T x)) h1
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((C - r) / (r - r'))
  have hfreq2 : ∃ᶠ n in atTop, g (n + 1) x / (n + 1 : ℕ) ≤ r := by
    refine (hfreq.and_eventually (eventually_ge_atTop (max N0 1))).mono ?_
    rintro n ⟨hn, hnN⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
    have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hnN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlt : g n (T x) < n * r' := by
      rw [div_lt_iff₀ hnpos] at hn; linarith
    have hs := hsub 1 n x
    rw [add_comm 1 n, Function.iterate_one] at hs
    have hg1 : g 1 x ≤ C := by
      have := hg 1 x; rw [Nat.cast_one, mul_one] at this; exact (abs_le.1 this).2
    have hrr : 0 < r - r' := by linarith
    have hN0' : (C - r) / (r - r') < n := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    rw [div_lt_iff₀ hrr] at hN0'
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
  refine liminf_le_of_frequently_le ?_ (rate_bddBelow hC hg x)
  rw [frequently_atTop] at hfreq2 ⊢
  intro a
  obtain ⟨b, hb, hb'⟩ := hfreq2 a
  exact ⟨b + 1, by omega, hb'⟩

end Bounds

section Invariance

variable {μ : Measure Ω} {T : Ω → Ω}

lemma integral_comp_of_mp (hT : MeasurePreserving T μ μ) {h : Ω → ℝ} (hm : Measurable h) :
    ∫ x, h (T x) ∂μ = ∫ x, h x ∂μ := by
  have := integral_map (μ := μ) hT.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := Measure.map T μ))
  rw [hT.map_eq] at this
  exact this.symm

lemma integrable_of_abs_le [IsFiniteMeasure μ] {h : Ω → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) : Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- A bounded measurable function that does not decrease along `T` is invariant a.e. -/
lemma ae_comp_eq_of_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {h : Ω → ℝ}
    (hm : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) (hle : ∀ x, h x ≤ h (T x)) :
    (h ∘ T) =ᵐ[μ] h := by
  have hi : Integrable h μ := integrable_of_abs_le hm hb
  have hiT : Integrable (fun x => h (T x)) μ :=
    integrable_of_abs_le (hm.comp hT.measurable) (fun x => hb (T x))
  have hint : ∫ x, (h (T x) - h x) ∂μ = 0 := by
    rw [integral_sub hiT hi, integral_comp_of_mp hT hm, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hle x))
    (hiT.sub hi)).1 hint
  filter_upwards [hz] with x hx
  simp only [Pi.zero_apply] at hx
  simp only [Function.comp]
  linarith

lemma ae_iterate_eq (hT : MeasurePreserving T μ μ) {h : Ω → ℝ} (hinv : (h ∘ T) =ᵐ[μ] h) :
    ∀ᵐ x ∂μ, ∀ k, h (T^[k] x) = h x := by
  rw [ae_all_iff]
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun x => rfl
  | succ k ih =>
    have h1 : (h ∘ T) ∘ T^[k] =ᵐ[μ] h ∘ T^[k] :=
      (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hinv
    filter_upwards [h1, ih] with x h1x ihx
    simp only [Function.comp] at h1x
    rw [Function.iterate_succ_apply', h1x, ihx]

end Invariance

section Blocks

variable {g : ℕ → Ω → ℝ} {C : ℝ} {T : Ω → Ω}

/-- Points whose stopping time for level `lowerRate + ε` exceeds `M`. -/
def badSet (g : ℕ → Ω → ℝ) (ε : ℝ) (M : ℕ) : Set Ω :=
  {y | ∀ n : ℕ, 1 ≤ n → n ≤ M → (n : ℝ) * (lowerRate g y + ε) < g n y}

lemma measurableSet_badSet (hgm : ∀ n, Measurable (g n)) (ε : ℝ) (M : ℕ) :
    MeasurableSet (badSet g ε M) := by
  have : badSet g ε M = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n ∧ n ≤ M),
      {y | (n : ℝ) * (lowerRate g y + ε) < g n y} := by
    ext y; simp [badSet, and_imp]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_const.mul ((measurable_lowerRate hgm).add_const ε)) (hgm n)

lemma badSet_anti (ε : ℝ) : Antitone (badSet g ε) := by
  intro M M' hMM' y hy n h1 h2
  exact hy n h1 (le_trans h2 hMM')

lemma iInter_badSet (hC : 0 ≤ C) (hg : ∀ n ω, |g n ω| ≤ C * n) {ε : ℝ} (hε : 0 < ε) :
    ⋂ M, badSet g ε M = ∅ := by
  ext y
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hy
  have hfreq : ∃ᶠ n in atTop, g n y / n < lowerRate g y + ε :=
    frequently_lt_of_liminf_lt (rate_cobdd hC hg y) (by unfold lowerRate; linarith)
  obtain ⟨n, hn, hn1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have := hy n n hn1 le_rfl
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma birkhoffSum_indicator_nonneg (B : Set Ω) (n : ℕ) (z : Ω) :
    0 ≤ birkhoffSum T (B.indicator (1 : Ω → ℝ)) n z :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Greedy block decomposition.** -/
lemma block_bound (hg : ∀ n ω, |g n ω| ≤ C * n)
    (hsub : ∀ m n ω, g (m + n) ω ≤ g m ω + g n (T^[m] ω)) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : -C ≤ γ) (M : ℕ) :
    ∀ N y, (∀ k, lowerRate g (T^[k] y) = γ) →
      g N y ≤ N * (γ + ε) + 2 * C * birkhoffSum T ((badSet g ε M).indicator 1) N y
        + 2 * C * M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro y hy
  have hC : 0 ≤ C := by
    have h1 := hg 1 y; have h2 := abs_nonneg (g 1 y)
    rw [Nat.cast_one, mul_one] at h1; linarith
  have hS := birkhoffSum_indicator_nonneg (T := T) (badSet g ε M)
  have hγy : lowerRate g y = γ := by simpa using hy 0
  have hyT : ∀ n k, lowerRate g (T^[k] (T^[n] y)) = γ := fun n k => by
    rw [← Function.iterate_add_apply]; exact hy _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 := hg 0 y
    rw [Nat.cast_zero, mul_zero] at h0
    have h0' := (abs_le.1 h0).2
    have := mul_nonneg (mul_nonneg zero_le_two hC) (hS 0 y)
    have := mul_nonneg (mul_nonneg zero_le_two hC) hM0
    push_cast
    linarith
  by_cases hyB : y ∈ badSet g ε M
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 := hsub 1 N' y
    rw [add_comm 1 N', Function.iterate_one] at h1
    have h2 := ih N' (by omega) (T y) (fun k => by simpa using hyT 1 k)
    have h3 : birkhoffSum T ((badSet g ε M).indicator (1 : Ω → ℝ)) (N' + 1) y
        = 1 + birkhoffSum T ((badSet g ε M).indicator (1 : Ω → ℝ)) N' (T y) := by
      rw [birkhoffSum_succ_apply', Set.indicator_of_mem hyB]; rfl
    have h4 : g 1 y ≤ C := by
      have := hg 1 y; rw [Nat.cast_one, mul_one] at this; exact (abs_le.1 this).2
    rw [h3]
    push_cast
    nlinarith
  · simp only [badSet, Set.mem_ofPred_eq, not_forall, not_lt] at hyB
    obtain ⟨n, hn1, hnM, hn⟩ := hyB
    rw [hγy] at hn
    by_cases hnN : n ≤ N
    · obtain ⟨K, rfl⟩ : ∃ K, N = n + K := ⟨N - n, by omega⟩
      have h1 := hsub n K y
      have h2 := ih K (by omega) (T^[n] y) (hyT n)
      have h3 := birkhoffSum_add_right_apply T ((badSet g ε M).indicator (1 : Ω → ℝ)) n K y
      have h4 := mul_nonneg (mul_nonneg zero_le_two hC) (hS n y)
      rw [h3]
      push_cast
      nlinarith
    · have hNM : (N : ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
      have h1 := (abs_le.1 (hg N y)).2
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h2 : (N : ℝ) * (C - γ - ε) ≤ N * (2 * C) :=
        mul_le_mul_of_nonneg_left (by linarith) hN0
      have h3 : (N : ℝ) * (2 * C) ≤ M * (2 * C) :=
        mul_le_mul_of_nonneg_right hNM (by linarith)
      have h4 := mul_nonneg (mul_nonneg zero_le_two hC) (hS N y)
      nlinarith

end Blocks

section Limits

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

lemma birkhoffAverage_indicator_mem (B : Set Ω) (N : ℕ) (x : Ω) :
    0 ≤ birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x ∧
      birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x ≤ 1 := by
  have h0 : 0 ≤ birkhoffSum T (B.indicator (1 : Ω → ℝ)) N x :=
    birkhoffSum_indicator_nonneg B N x
  have h1 : birkhoffSum T (B.indicator (1 : Ω → ℝ)) N x ≤ N := by
    unfold birkhoffSum
    calc ∑ k ∈ Finset.range N, B.indicator (1 : Ω → ℝ) (T^[k] x)
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => by by_cases h : T^[k] x ∈ B <;> simp [h]
      _ = N := by simp
  unfold birkhoffAverage
  rw [smul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨mul_nonneg (inv_nonneg.2 hNpos.le) h0, ?_⟩
    rw [inv_mul_le_iff₀ hNpos]; linarith

lemma measurable_indicator_one {B : Set Ω} (hB : MeasurableSet B) :
    Measurable (B.indicator (1 : Ω → ℝ)) :=
  (show Measurable (1 : Ω → ℝ) from measurable_one).indicator hB

lemma measurable_birkhoffAverage_indicator (hT : Measurable T) {B : Set Ω}
    (hB : MeasurableSet B) (N : ℕ) :
    Measurable (birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N) := by
  unfold birkhoffAverage birkhoffSum
  exact (Finset.measurable_sum _ fun k _ =>
    (measurable_indicator_one hB).comp (hT.iterate k)).const_smul ((N : ℝ)⁻¹)

lemma integral_birkhoffAverage_indicator (hT : MeasurePreserving T μ μ) {B : Set Ω}
    (hB : MeasurableSet B) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x ∂μ = μ.real B := by
  have hterm : ∀ k, ∫ x, B.indicator (1 : Ω → ℝ) (T^[k] x) ∂μ = μ.real B := fun k => by
    rw [integral_comp_of_mp (hT.iterate k) (measurable_indicator_one hB),
      integral_indicator_one hB]
  have hint : ∀ k ∈ Finset.range N,
      Integrable (fun x => B.indicator (1 : Ω → ℝ) (T^[k] x)) μ := fun k _ =>
    integrable_of_abs_le ((measurable_indicator_one hB).comp (hT.measurable.iterate k))
      (C := 1) (fun x => by by_cases h : T^[k] x ∈ B <;> simp [h])
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ hint]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNpos : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                 exact this.ne'
  field_simp

/-- The a.e. limit of the Birkhoff averages of `1_B`. -/
noncomputable def limAvg (T : Ω → Ω) (B : Set Ω) (x : Ω) : ℝ :=
  limUnder atTop (fun N : ℕ => birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x)

lemma ae_tendsto_limAvg (hB' : BirkhoffBoundedStatement) (hT : MeasurePreserving T μ μ)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x) atTop
      (𝓝 (limAvg T B x)) := by
  have := hB' Ω μ T hT (B.indicator 1) 1 (measurable_indicator_one hB)
    (fun x => by by_cases h : x ∈ B <;> simp [h])
  filter_upwards [this] with x hx
  exact tendsto_nhds_limUnder hx

lemma integral_limAvg (hB' : BirkhoffBoundedStatement) (hT : MeasurePreserving T μ μ)
    {B : Set Ω} (hB : MeasurableSet B) : ∫ x, limAvg T B x ∂μ = μ.real B := by
  have hlim := ae_tendsto_limAvg hB' hT hB
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun N => (measurable_birkhoffAverage_indicator hT.measurable hB N).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      have := birkhoffAverage_indicator_mem (T := T) B N x
      constructor <;> linarith [this.1, this.2])
    hlim
  have h2 : Tendsto (fun N : ℕ => ∫ x, birkhoffAverage ℝ T (B.indicator (1 : Ω → ℝ)) N x ∂μ)
      atTop (𝓝 (μ.real B)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (integral_birkhoffAverage_indicator hT hB hN).symm)
  exact tendsto_nhds_unique h h2

/-- Markov's inequality and `μ (B M) → 0`: a.e., some `limAvg T (B M)` is below `δ`. -/
lemma ae_exists_limAvg_lt (hB' : BirkhoffBoundedStatement) (hT : MeasurePreserving T μ μ)
    {B : ℕ → Set Ω} (hBm : ∀ M, MeasurableSet (B M)) (hanti : Antitone B)
    (hempty : ⋂ M, B M = ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, ∃ M, limAvg T (B M) x < δ := by
  set E := {x | ∀ M, δ ≤ limAvg T (B M) x} with hE
  have hbound : ∀ M, δ * μ.real E ≤ μ.real (B M) := by
    intro M
    have hlim := ae_tendsto_limAvg hB' hT (hBm M)
    have hnn : 0 ≤ᵐ[μ] limAvg T (B M) := by
      filter_upwards [hlim] with x hx
      exact ge_of_tendsto' hx fun N => (birkhoffAverage_indicator_mem (B M) N x).1
    have hle1 : ∀ᵐ x ∂μ, ‖limAvg T (B M) x‖ ≤ 1 := by
      filter_upwards [hlim] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [ge_of_tendsto' hx fun N => (birkhoffAverage_indicator_mem (B M) N x).1]
      · exact le_of_tendsto' hx fun N => (birkhoffAverage_indicator_mem (B M) N x).2
    have hint : Integrable (limAvg T (B M)) μ :=
      Integrable.of_bound (aemeasurable_of_tendsto_metrizable_ae' (fun N =>
        (measurable_birkhoffAverage_indicator hT.measurable (hBm M) N).aemeasurable)
        hlim).aestronglyMeasurable 1 hle1
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint δ
    rw [integral_limAvg hB' hT (hBm M)] at hmk
    have hsub : μ.real E ≤ μ.real {x | δ ≤ limAvg T (B M) x} :=
      measureReal_mono (fun x hx => hx M)
    nlinarith
  have htend : Tendsto (fun M => μ.real (B M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun M => (hBm M).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [measureReal_def, Function.comp_def] using this
  have h0 : δ * μ.real E ≤ 0 := ge_of_tendsto' htend hbound
  have hE0 : μ.real E = 0 :=
    le_antisymm (by nlinarith [measureReal_nonneg (μ := μ) (s := E)]) measureReal_nonneg
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem] at hE0
  filter_upwards [hE0] with x hx
  simp only [hE, Set.mem_ofPred_eq, not_forall, not_le] at hx
  exact hx

/-- For fixed `ε > 0`: a.e., `g N x / N` is eventually below any `r > lowerRate g x + ε`. -/
lemma ae_eventually_lt (hB' : BirkhoffBoundedStatement) (hT : MeasurePreserving T μ μ)
    {g : ℕ → Ω → ℝ} {C : ℝ} (hgm : ∀ n, Measurable (g n)) (hg : ∀ n ω, |g n ω| ≤ C * n)
    (hsub : ∀ m n ω, g (m + n) ω ≤ g m ω + g n (T^[m] ω)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ r, lowerRate g x + ε < r → ∀ᶠ N in atTop, g N x / N < r := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x0⟩⟩
  · exact Eventually.of_forall fun x => isEmptyElim x
  have hC : 0 ≤ C := by
    have h1 := hg 1 x0; have h2 := abs_nonneg (g 1 x0)
    rw [Nat.cast_one, mul_one] at h1; linarith
  have hinv := ae_iterate_eq hT (ae_comp_eq_of_le hT (measurable_lowerRate hgm)
    (abs_lowerRate_le hC hg) (lowerRate_le_comp hC hg hsub))
  have hlim : ∀ᵐ x ∂μ, ∀ M, Tendsto (fun N : ℕ =>
      birkhoffAverage ℝ T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x) atTop
        (𝓝 (limAvg T (badSet g ε M) x)) :=
    ae_all_iff.2 fun M => ae_tendsto_limAvg hB' hT (measurableSet_badSet hgm ε M)
  have hsmall : ∀ᵐ x ∂μ, ∀ i : ℕ, ∃ M, limAvg T (badSet g ε M) x < 1 / ((i : ℝ) + 1) :=
    ae_all_iff.2 fun i => ae_exists_limAvg_lt hB' hT (measurableSet_badSet hgm ε)
      (badSet_anti ε) (iInter_badSet hC hg hε) (by positivity)
  filter_upwards [hinv, hlim, hsmall] with x hxinv hxlim hxsmall
  intro r hr
  have hγ : -C ≤ lowerRate g x := lowerRate_ge hC hg x
  have hη : 0 < r - lowerRate g x - ε := by linarith
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt
    (show 0 < (r - lowerRate g x - ε) / (2 * C + 1) by positivity)
  obtain ⟨M, hM⟩ := hxsmall i
  have hlimx := hxlim M
  have hkey : lowerRate g x + ε + 2 * C * limAvg T (badSet g ε M) x + 0 < r := by
    have hh0 : 0 ≤ limAvg T (badSet g ε M) x :=
      ge_of_tendsto' hlimx fun N => (birkhoffAverage_indicator_mem _ N x).1
    have h1 : 2 * C * limAvg T (badSet g ε M) x ≤ (2 * C + 1) * (1 / ((i : ℝ) + 1)) := by
      nlinarith
    have h2 : (2 * C + 1) * (1 / ((i : ℝ) + 1)) < r - lowerRate g x - ε := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at hi
    linarith
  have hRHS : Tendsto (fun N : ℕ => lowerRate g x + ε
      + 2 * C * birkhoffAverage ℝ T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x
      + 2 * C * M / N) atTop
      (𝓝 (lowerRate g x + ε + 2 * C * limAvg T (badSet g ε M) x + 0)) :=
    (tendsto_const_nhds.add (hlimx.const_mul (2 * C))).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * C * M))
  filter_upwards [hRHS.eventually_lt_const hkey, eventually_ge_atTop 1] with N hN hN1
  have hb := block_bound hg hsub hε hγ M N x hxinv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  refine lt_of_le_of_lt ?_ hN
  rw [div_le_iff₀ hNpos]
  have hS : birkhoffAverage ℝ T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x * N
      = birkhoffSum T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x := by
    simp only [birkhoffAverage, smul_eq_mul]; field_simp
  have hE : (lowerRate g x + ε
      + 2 * C * birkhoffAverage ℝ T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x
      + 2 * C * M / N) * N = N * (lowerRate g x + ε)
      + 2 * C * birkhoffSum T ((badSet g ε M).indicator (1 : Ω → ℝ)) N x + 2 * C * M := by
    rw [← hS]; field_simp
  rw [hE]; exact hb

end Limits

end KingmanProof

open KingmanProof in
/-- **Kingman's subadditive ergodic theorem (linearly bounded case) from Birkhoff's theorem
for bounded functions**, by the Katznelson–Weiss / Steele stopping-time argument: a.e.,
`g n x / n` converges (to `liminf g n x / n`). -/
theorem kingman_of_birkhoff (hB : BirkhoffBoundedStatement) : KingmanStatement := by
  intro Ω _ μ _ T hT g C hgm hg hsub
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x0⟩⟩
  · exact Eventually.of_forall fun x => isEmptyElim x
  have hC : 0 ≤ C := by
    have h1 := hg 1 x0; have h2 := abs_nonneg (g 1 x0)
    rw [Nat.cast_one, mul_one] at h1; linarith
  have hA : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ r, lowerRate g x + 1 / ((j : ℝ) + 1) < r →
      ∀ᶠ N in atTop, g N x / N < r :=
    ae_all_iff.2 fun j => ae_eventually_lt hB hT hgm hg hsub (by positivity)
  filter_upwards [hA] with x hx
  refine ⟨lowerRate g x, tendsto_order.2 ⟨fun r hr =>
    eventually_lt_of_lt_liminf hr (rate_bddBelow hC hg x), fun r hr => ?_⟩⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < r - lowerRate g x by linarith)
  exact hx j r (by linarith)

end TorusEoA

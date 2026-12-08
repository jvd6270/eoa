import TorusEoA.SkewProduct
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The derivative cocycle on the skew product and Kingman's theorem

Torus paper, L297–299.

* `ConservativePair.wordDer w q = D_q W_w` on the torus, with the chain rule `wordDer_cons`.
* `ConservativePair.logNorm n (x, ω) = log ‖D_x W_n(ω)‖` is subadditive along the skew
  product (`logNorm_add_le`) and linearly bounded (`exists_abs_logNorm_le`).
* `topRate = limsup (1/n) log ‖D_x W_n‖` is invariant under the skew product and, by Kingman
  (Assumption E2), is an almost sure limit (`ae_tendsto_topRate`).
* `S_eq_stretch`: `S_l` is the stretch of `D W_l`.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

/-- Two bounded sequences whose shifted difference tends to `0` satisfy
`limsup u ≤ limsup v`. -/
lemma limsup_le_limsup_of_tendsto_sub (u v : ℕ → ℝ) (B : ℝ) (k j : ℕ)
    (hu : ∀ n, |u n| ≤ B) (hv : ∀ n, |v n| ≤ B)
    (h : Tendsto (fun n => u (n + k) - v (n + j)) atTop (𝓝 0)) :
    limsup u atTop ≤ limsup v atTop := by
  rw [le_iff_forall_pos_lt_add]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, u (n + k) - v (n + j) < ε / 4 :=
    h.eventually (Iio_mem_nhds (by positivity))
  have h2 : ∀ᶠ m in atTop, v m < limsup v atTop + ε / 4 :=
    eventually_lt_of_limsup_lt (by linarith)
      (isBoundedUnder_of ⟨B, fun n => (abs_le.1 (hv n)).2⟩)
  have h3 : ∀ᶠ n in atTop, v (n + j) < limsup v atTop + ε / 4 :=
    (tendsto_add_atTop_nat j).eventually h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h3)
  have h4 : ∀ᶠ m in atTop, u m ≤ limsup v atTop + ε / 2 := by
    refine eventually_atTop.2 ⟨N + k, fun m hm => ?_⟩
    obtain ⟨hA, hB⟩ := hN (m - k) (by omega)
    rw [Nat.sub_add_cancel (by omega : k ≤ m)] at hA
    linarith
  calc limsup u atTop ≤ limsup v atTop + ε / 2 :=
        limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => (abs_le.1 (hu n)).1) h4
    _ < limsup v atTop + ε := by linarith

/-- A linear map of the plane with `|det| = 1` has sup operator norm at least `1/2`. -/
lemma half_le_norm_of_abs_det (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) : 1 / 2 ≤ ‖M‖ := by
  set v : R2 := ![1, 0] with hv
  have hev : euclNorm v = 1 := by simp [euclNorm, hv]
  have h1 := abs_det_le_euclNorm_apply_mul M v hev
  rw [hM] at h1
  have hnv : ‖v‖ ≤ 1 := hev ▸ norm_le_euclNorm v
  have h2 : euclNorm (M v) ≤ Real.sqrt 2 * ‖M‖ := by
    calc euclNorm (M v) ≤ Real.sqrt 2 * ‖M v‖ := euclNorm_le_sqrt_two_mul_norm _
      _ ≤ Real.sqrt 2 * (‖M‖ * ‖v‖) := by gcongr; exact M.le_opNorm v
      _ ≤ Real.sqrt 2 * (‖M‖ * 1) := by gcongr
      _ = Real.sqrt 2 * ‖M‖ := by rw [mul_one]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
  have h3 : 1 ≤ 2 * ‖M‖ ^ 2 := by
    calc (1 : ℝ) ≤ euclNorm (M v) * (Real.sqrt 2 * ‖M‖) := h1
      _ ≤ (Real.sqrt 2 * ‖M‖) * (Real.sqrt 2 * ‖M‖) := by
          gcongr
      _ = 2 * ‖M‖ ^ 2 := by rw [show (Real.sqrt 2 * ‖M‖) * (Real.sqrt 2 * ‖M‖) =
            (Real.sqrt 2 * Real.sqrt 2) * ‖M‖ ^ 2 by ring, hs]
  nlinarith

namespace ConservativePair
variable (F : ConservativePair)

lemma wordMap_add_lat_fderiv (w : List Bool) (x : R2) (n : Fin 2 → ℤ) :
    fderiv ℝ (wordMap F w) (x + lat n) = fderiv ℝ (wordMap F w) x := by
  rw [← wordLift_toFun]; exact (wordLift F w).fderiv_add_lat x n

/-- `D_x W_w` as a function of the base point on the torus. -/
noncomputable def wordDer (w : List Bool) : Torus → (R2 →L[ℝ] R2) :=
  descend (fderiv ℝ (wordMap F w)) (F.wordMap_add_lat_fderiv w)

lemma wordDer_tproj (w : List Bool) (x : R2) :
    F.wordDer w (tproj x) = fderiv ℝ (wordMap F w) x := rfl

lemma continuous_wordDer (w : List Bool) : Continuous (F.wordDer w) := by
  refine continuous_descend _ _ ?_
  rw [← wordLift_toFun]; exact (wordLift F w).continuous_fderiv

lemma wordDer_nil (q : Torus) : F.wordDer [] q = ContinuousLinearMap.id ℝ R2 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rw [wordDer_tproj]; exact fderiv_id

lemma wordDer_cons (b : Bool) (w : List Bool) (q : Torus) :
    F.wordDer (b :: w) q = (F.wordDer w ((F.sel b).torusMap q)).comp ((F.sel b).derT q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hdiff : DifferentiableAt ℝ (wordMap F w) ((F.sel b).toFun x) :=
      (differentiable_wordMap F w) _
    have hdiffh : DifferentiableAt ℝ (F.sel b).toFun x :=
      ((F.sel b).contDiff_toFun.differentiable (by norm_num)) x
    have hcomp : wordMap F (b :: w) = wordMap F w ∘ (F.sel b).toFun := by
      rw [wordMap, F.gen_eq_sel]
    change fderiv ℝ (wordMap F (b :: w)) x = _
    rw [hcomp, fderiv_comp x hdiff hdiffh]
    rfl

lemma abs_det_wordDer (w : List Bool) (q : Torus) : |(F.wordDer w q).det| = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact abs_det_fderiv_wordMap F w x

lemma norm_wordDer_pos (w : List Bool) (q : Torus) : 0 < ‖F.wordDer w q‖ :=
  lt_of_lt_of_le (by norm_num) (half_le_norm_of_abs_det _ (F.abs_det_wordDer w q))

/-- The torus map along a word. -/
noncomputable def wordTorus : List Bool → Torus → Torus
  | [] => id
  | b :: w => wordTorus w ∘ (F.sel b).torusMap

lemma wordDer_append (w v : List Bool) (q : Torus) :
    F.wordDer (w ++ v) q = (F.wordDer v (F.wordTorus w q)).comp (F.wordDer w q) := by
  induction w generalizing q with
  | nil => rw [wordDer_nil]; rfl
  | cons b w ih =>
    rw [List.cons_append, wordDer_cons, ih, wordDer_cons, ContinuousLinearMap.comp_assoc]
    rfl

/-- The first `n` letters of `ω`. -/
def prefixWord (n : ℕ) (ω : ℕ → Bool) : List Bool := List.ofFn fun i : Fin n => ω i

lemma prefixWord_add (m n : ℕ) (ω : ℕ → Bool) :
    prefixWord (m + n) ω = prefixWord m ω ++ prefixWord n (fun k => ω (k + m)) := by
  unfold prefixWord
  rw [List.ofFn_add]
  congr 2
  funext i
  simp [Fin.natAdd, add_comm]

lemma prefixWord_succ (n : ℕ) (ω : ℕ → Bool) :
    prefixWord (n + 1) ω = ω 0 :: prefixWord n (fun k => ω (k + 1)) := by
  unfold prefixWord
  rw [List.ofFn_succ]
  rfl

lemma skew_iterate (m : ℕ) (p : Torus × (ℕ → Bool)) :
    F.skew^[m] p = (F.wordTorus (prefixWord m p.2) p.1, fun k => p.2 (k + m)) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, prefixWord_succ]
    refine Prod.ext rfl ?_
    funext k
    simp only [skew]
    congr 1

/-- `L_n(x, ω) = log ‖D_x W_n(ω)‖` (sup-norm operator norm). -/
noncomputable def logNorm (n : ℕ) (p : Torus × (ℕ → Bool)) : ℝ :=
  Real.log ‖F.wordDer (prefixWord n p.2) p.1‖

theorem measurable_logNorm (n : ℕ) : Measurable (F.logNorm n) := by
  have hG : Measurable fun q : Torus × (Fin n → Bool) =>
      Real.log ‖F.wordDer (List.ofFn q.2) q.1‖ :=
    measurable_from_prod_countable_left fun w => by
      have h1 := (F.continuous_wordDer (List.ofFn w)).norm.measurable
      exact Real.measurable_log.comp h1
  show Measurable fun p : Torus × (ℕ → Bool) =>
    Real.log ‖F.wordDer (List.ofFn (prefixMap n p.2)) p.1‖
  have h2 : Measurable fun p : Torus × (ℕ → Bool) => (p.1, prefixMap n p.2) :=
    measurable_fst.prodMk ((measurable_prefixMap n).comp measurable_snd)
  have h3 := hG.comp h2
  exact h3

lemma log_norm_comp_le (A B : R2 →L[ℝ] R2) (hA : 0 < ‖A‖) (hB : 0 < ‖B‖)
    (hAB : 0 < ‖A.comp B‖) : Real.log ‖A.comp B‖ ≤ Real.log ‖A‖ + Real.log ‖B‖ := by
  rw [← Real.log_mul hA.ne' hB.ne']
  exact Real.log_le_log hAB (A.opNorm_comp_le B)

theorem logNorm_add_le (m n : ℕ) (p : Torus × (ℕ → Bool)) :
    F.logNorm (m + n) p ≤ F.logNorm m p + F.logNorm n (F.skew^[m] p) := by
  rw [skew_iterate]
  unfold logNorm
  rw [prefixWord_add, wordDer_append, add_comm (Real.log _)]
  refine log_norm_comp_le _ _ (F.norm_wordDer_pos _ _) (F.norm_wordDer_pos _ _) ?_
  rw [← wordDer_append]
  exact F.norm_wordDer_pos _ _

lemma exists_norm_derT_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ b q, ‖(F.sel b).derT q‖ ≤ K := by
  obtain ⟨C1, -, hC1⟩ := F.1.toLift.exists_bound
  obtain ⟨C2, -, hC2⟩ := F.2.toLift.exists_bound
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun b q => ?_⟩
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    cases b
    · exact (hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma norm_wordDer_le {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ b q, ‖(F.sel b).derT q‖ ≤ K)
    (w : List Bool) (q : Torus) : ‖F.wordDer w q‖ ≤ K ^ w.length := by
  induction w generalizing q with
  | nil => rw [wordDer_nil]; simp
  | cons b w ih =>
    rw [wordDer_cons, List.length_cons, pow_succ]
    calc _ ≤ ‖F.wordDer w ((F.sel b).torusMap q)‖ * ‖(F.sel b).derT q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K ^ w.length * K := by
          gcongr
          · exact ih _
          · exact hK b q

lemma length_prefixWord (n : ℕ) (ω : ℕ → Bool) : (prefixWord n ω).length = n := by
  simp [prefixWord]

theorem exists_abs_logNorm_le : ∃ C : ℝ, ∀ n p, |F.logNorm n p| ≤ C * n := by
  obtain ⟨K, hK1, hK⟩ := F.exists_norm_derT_le
  refine ⟨max (Real.log K) (Real.log 2), fun n p => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logNorm, prefixWord, wordDer_nil]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hup : F.logNorm n p ≤ Real.log K * n := by
      unfold logNorm
      calc Real.log ‖F.wordDer (prefixWord n p.2) p.1‖ ≤ Real.log (K ^ n) := by
            refine Real.log_le_log (F.norm_wordDer_pos _ _) ?_
            have := F.norm_wordDer_le hK1 hK (prefixWord n p.2) p.1
            rwa [length_prefixWord] at this
        _ = Real.log K * n := by rw [Real.log_pow]; ring
    have hlow : -Real.log 2 ≤ F.logNorm n p := by
      unfold logNorm
      have h := half_le_norm_of_abs_det _ (F.abs_det_wordDer (prefixWord n p.2) p.1)
      calc -Real.log 2 = Real.log (1 / 2) := by
            rw [one_div, Real.log_inv]
        _ ≤ _ := Real.log_le_log (by norm_num) h
    rw [abs_le]
    constructor
    · have : Real.log 2 ≤ max (Real.log K) (Real.log 2) * n :=
        calc Real.log 2 ≤ max (Real.log K) (Real.log 2) := le_max_right _ _
          _ = max (Real.log K) (Real.log 2) * 1 := (mul_one _).symm
          _ ≤ _ := by gcongr
      linarith
    · calc F.logNorm n p ≤ Real.log K * n := hup
        _ ≤ _ := by gcongr; exact le_max_left _ _

/-- The inverse of a generator, as a lift. -/
def invLift (h : ConservativeMap) : LiftMap :=
  ⟨h.invFun, h.contDiff_invFun.of_le (by norm_num), h.B, h.invFun_add_lat⟩

lemma exists_norm_le_norm_comp_derT : ∃ K' : ℝ, 1 ≤ K' ∧ ∀ b q (A : R2 →L[ℝ] R2),
    ‖A‖ ≤ K' * ‖A.comp ((F.sel b).derT q)‖ := by
  obtain ⟨C1, -, hC1⟩ := (invLift F.1).exists_bound
  obtain ⟨C2, -, hC2⟩ := (invLift F.2).exists_bound
  have hbound : ∀ b x, ‖fderiv ℝ (F.sel b).invFun x‖ ≤ max 1 (max C1 C2) := by
    intro b x
    cases b
    · exact (hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun b q A => ?_⟩
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    set h := F.sel b
    have hid : h.toFun ∘ h.invFun = id := funext h.right_inv
    have hd1 : DifferentiableAt ℝ h.toFun (h.invFun (h.toFun x)) :=
      (h.contDiff_toFun.differentiable (by norm_num)) _
    have hd2 : DifferentiableAt ℝ h.invFun (h.toFun x) :=
      (h.contDiff_invFun.differentiable (by norm_num)) _
    have key := fderiv_comp (h.toFun x) hd1 hd2
    rw [hid, fderiv_id, h.left_inv] at key
    change ‖A‖ ≤ _ * ‖A.comp (fderiv ℝ h.toFun x)‖
    calc ‖A‖ = ‖(A.comp (fderiv ℝ h.toFun x)).comp (fderiv ℝ h.invFun (h.toFun x))‖ := by
          rw [ContinuousLinearMap.comp_assoc, ← key, ContinuousLinearMap.comp_id]
      _ ≤ ‖A.comp (fderiv ℝ h.toFun x)‖ * ‖fderiv ℝ h.invFun (h.toFun x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A.comp (fderiv ℝ h.toFun x)‖ * max 1 (max C1 C2) := by
          gcongr; exact hbound b _
      _ = _ := mul_comm _ _

lemma exists_abs_logNorm_succ_sub_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n p,
    |F.logNorm (n + 1) p - F.logNorm n (F.skew p)| ≤ C₀ := by
  obtain ⟨K, hK1, hK⟩ := F.exists_norm_derT_le
  obtain ⟨K', hK'1, hK'⟩ := F.exists_norm_le_norm_comp_derT
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlK' : 0 ≤ Real.log K' := Real.log_nonneg hK'1
  refine ⟨Real.log K + Real.log K', by positivity, fun n p => ?_⟩
  set A := F.wordDer (prefixWord n (fun k => p.2 (k + 1))) ((F.sel (p.2 0)).torusMap p.1)
  set B := (F.sel (p.2 0)).derT p.1
  have h1 : F.logNorm (n + 1) p = Real.log ‖A.comp B‖ := by
    unfold logNorm
    rw [prefixWord_succ, wordDer_cons]
  have h2 : F.logNorm n (F.skew p) = Real.log ‖A‖ := rfl
  have hA : 0 < ‖A‖ := F.norm_wordDer_pos _ _
  have hAB : 0 < ‖A.comp B‖ := by
    have := F.norm_wordDer_pos (prefixWord (n + 1) p.2) p.1
    rwa [prefixWord_succ, wordDer_cons] at this
  have hB : 0 < ‖B‖ := lt_of_lt_of_le (by norm_num)
    (half_le_norm_of_abs_det _ (by
      have := F.abs_det_wordDer [p.2 0] p.1
      rwa [wordDer_cons, wordDer_nil, ContinuousLinearMap.id_comp] at this))
  have hup : Real.log ‖A.comp B‖ ≤ Real.log ‖A‖ + Real.log K := by
    calc Real.log ‖A.comp B‖ ≤ Real.log ‖A‖ + Real.log ‖B‖ := log_norm_comp_le A B hA hB hAB
      _ ≤ _ := by gcongr; exact hK _ _
  have hlow : Real.log ‖A‖ ≤ Real.log K' + Real.log ‖A.comp B‖ := by
    rw [← Real.log_mul (by positivity) hAB.ne']
    exact Real.log_le_log hA (hK' _ _ A)
  rw [h1, h2, abs_le]
  constructor <;> linarith

lemma abs_div_succ_sub_div_le (a b C C₀ : ℝ) (n : ℕ) (hab : |a - b| ≤ C₀)
    (hb : |b| ≤ C * n) : |a / ((n : ℝ) + 1) - b / n| ≤ (C₀ + |C|) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp only [Nat.cast_zero, zero_add, div_one, div_zero, sub_zero] at hab ⊢
    linarith [abs_nonneg C]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hbn : |b / n| ≤ |C| := by
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hn']
      exact hb.trans (by gcongr; exact le_abs_self C)
    have e : a / ((n : ℝ) + 1) - b / n = ((a - b) - b / n) / (n + 1) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hn1]
    gcongr
    calc |(a - b) - b / n| ≤ |a - b| + |b / n| := abs_sub _ _
      _ ≤ C₀ + |C| := add_le_add hab hbn

/-- The top rate `λ₊ = limsup (1/n) log ‖D_x W_n‖`. -/
noncomputable def topRate (p : Torus × (ℕ → Bool)) : ℝ :=
  Filter.limsup (fun n : ℕ => F.logNorm n p / n) Filter.atTop

/-- Removing the first letter changes `L_n` by a bounded amount, so `λ₊` is exactly
invariant under the skew product (L387). -/
theorem topRate_skew (p : Torus × (ℕ → Bool)) : F.topRate (F.skew p) = F.topRate p := by
  obtain ⟨C, hC⟩ := F.exists_abs_logNorm_le
  obtain ⟨C₀, -, hC₀⟩ := F.exists_abs_logNorm_succ_sub_le
  have hbd : ∀ q n, |F.logNorm n q / n| ≤ |C| := by
    intro q n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hn']
      exact (hC n q).trans (by gcongr; exact le_abs_self C)
  have ht0 : Tendsto (fun n : ℕ => (C₀ + |C|) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C₀ + |C|)
    simpa [div_eq_mul_inv] using this
  have ht : Tendsto (fun n : ℕ =>
      F.logNorm (n + 1) p / ((n + 1 : ℕ) : ℝ) - F.logNorm n (F.skew p) / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ht0
    rw [Real.norm_eq_abs]
    push_cast
    exact abs_div_succ_sub_div_le _ _ C C₀ n (hC₀ n p) (hC n _)
  unfold topRate
  apply le_antisymm
  · refine limsup_le_limsup_of_tendsto_sub _ _ |C| 0 1 (hbd _) (hbd _) ?_
    have := ht.neg
    rw [neg_zero] at this
    refine this.congr fun n => ?_
    rw [neg_sub]
    rfl
  · exact limsup_le_limsup_of_tendsto_sub _ _ |C| 1 0 (hbd _) (hbd _) ht

theorem measurable_topRate : Measurable F.topRate :=
  Measurable.limsup (f := fun n p => F.logNorm n p / n)
    fun n => (F.measurable_logNorm n).div_const _

/-- Kingman (E2) applied to the derivative cocycle. -/
theorem ae_tendsto_topRate (hK : KingmanStatement) (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    ∀ᵐ p ∂(ν.prod bernoulli),
      Filter.Tendsto (fun n : ℕ => F.logNorm n p / n) Filter.atTop (nhds (F.topRate p)) := by
  obtain ⟨C, hC⟩ := F.exists_abs_logNorm_le
  have hk := hK (Torus × (ℕ → Bool)) (ν.prod bernoulli) F.skew (F.measurePreserving_skew ν hν)
    F.logNorm C F.measurable_logNorm hC F.logNorm_add_le
  filter_upwards [hk] with p hp
  obtain ⟨L, hL⟩ := hp
  have hT : F.topRate p = L := hL.limsup_eq
  rw [hT]
  exact hL

lemma wordStretch_eq_stretch (w : List Bool) (q : Torus) (d : Dir) :
    F.wordStretch w (q, d) = stretch (F.wordDer w q) d := by
  induction w generalizing q d with
  | nil =>
    rw [wordDer_nil]
    simp only [wordStretch, stretch, ContinuousLinearMap.id_apply]
    rw [div_self (euclNorm_pos (Dir.ne_zero d)).ne', Real.log_one]
  | cons b w ih =>
    have hd := Dir.ne_zero d
    have hD : (F.sel b).derT q d ≠ 0 := (F.sel b).derT_apply_ne_zero q hd
    have hW : F.wordDer w ((F.sel b).torusMap q) ((F.sel b).derT q d) ≠ 0 :=
      apply_ne_zero_of_abs_det _ (F.abs_det_wordDer _ _) hD
    rw [wordDer_cons, stretch_comp _ _ _ hd hD hW]
    change (F.sel b).gamma (q, d) +
      F.wordStretch w ((F.sel b).torusMap q, toDir _ hD) = _
    rw [ih]
    congr 1
    rw [coe_toDir]
    exact stretch_smul _ _ (inv_pos.mpr (norm_pos_iff.mpr hD)).ne'

/-- `S_l` is the stretch of `D W_l`. -/
theorem S_eq_stretch (l : ℕ) (q : Torus) (d : Dir) (ω : ℕ → Bool) :
    F.S l (q, d) ω = stretch (F.wordDer (prefixWord l ω) q) d :=
  F.wordStretch_eq_stretch _ q d

end ConservativePair

end TorusEoA

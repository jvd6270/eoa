import TorusEoA.FreeWalk
import TorusEoA.SignedWord

/-!
# A reversible estimate for a transported line (`lem:rev`, Kolmogorov form)

Torus paper L926–942. Sample i.i.d. uniform signed letters `ω`, start from `Z_0 = z` and put
`Z_{i+1} = ĥ_{ω i} Z_i`. The log-stretch `S_j = Σ_{i<j} γ_{ω i}(Z_i)` has bounded increments,
and `Y_j = S_j - Σ_{i<j} b₀(Z_i)` (with `b₀ = ¼ Σ_a γ_a`) has increments orthogonal to the past.

* `OrthIncr.kolmogorov`: Kolmogorov's maximal inequality for bounded increments under
  `freeWalk` that are orthogonal to every function of the earlier letters. The proof stops the
  sum at the first passage above `λ` (the stopped increments are still orthogonal to the past)
  and applies Chebyshev to the stopped sum, so Doob's `L²` inequality is not needed.
* `freeMart_max_ge_le`: the maximal bound for `Y`, for any starting law (slice by slice in `z`).
* `measurePreserving_revMap`: reversing the first `l` steps and inverting their labels,
  `(z, ω) ↦ (Z_l, ω̌)`, preserves `ρ ⊗ freeWalk` when `ρ` is a common lift.
* `two_freeStretch_eq`: `2 S_j = Y_j - Y̌_l + Y̌_{l-j} + b₀(Z_0) - b₀(Z_j)` (L940), using
  `γ_{a⁻¹}(â z) = -γ_a(z)` (`letter_inv_gamma`).
* `freeStretch_max_ge_le`: `lem:rev` in the Kolmogorov form
  `P(max_{j≤l} |S_j| ≥ λ) ≤ C l / λ²`.
-/

open MeasureTheory ProbabilityTheory

namespace TorusEoA

lemma DependsBelow.mono {N M : ℕ} {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow N G)
    (h : N ≤ M) : DependsBelow M G :=
  fun ω ω' hω => hG ω ω' fun i hi => hω i (by omega)

/-- A letter-centred increment `ψ (ω i) (V ω)`, with `V` a function of the first `i` letters
and `Σ_a ψ a v = 0`, is orthogonal to every function of the first `i` letters. -/
lemma integral_mul_centred {α : Type*} {i : ℕ} {V : (ℕ → Bool × Bool) → α}
    (hV : ∀ ω ω' : ℕ → Bool × Bool, (∀ m < i, ω m = ω' m) → V ω = V ω')
    (ψ : Bool × Bool → α → ℝ) (hψ : ∀ v, ∑ a, ψ a v = 0)
    {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow i G) :
    ∫ ω, G ω * ψ (ω i) (V ω) ∂freeWalk = 0 := by
  have hH : ∀ a, DependsBelow i (fun ω => G ω * ψ a (V ω)) := fun a ω ω' h => by
    simp only; rw [hG ω ω' h, hV ω ω' h]
  have hdec : ∀ ω, G ω * ψ (ω i) (V ω) =
      ∑ a : Bool × Bool, (G ω * ψ a (V ω)) * (if ω i = a then 1 else 0) := by
    intro ω
    simp [mul_ite]
  have hint : ∀ a : Bool × Bool, Integrable
      (fun ω => (G ω * ψ a (V ω)) * (if ω i = a then (1 : ℝ) else 0)) freeWalk := by
    intro a
    refine DependsBelow.integrable (N := i + 1) fun ω ω' h => ?_
    rw [show G ω * ψ a (V ω) = G ω' * ψ a (V ω') from (hH a).mono (Nat.le_succ i) ω ω' h,
      h i (by omega)]
  simp_rw [hdec]
  rw [integral_finsetSum _ fun a _ => hint a]
  have hone : ∀ a : Bool × Bool,
      ∫ ω, (G ω * ψ a (V ω)) * (if ω i = a then (1 : ℝ) else 0) ∂freeWalk
        = (1 / 4) * ∫ ω, G ω * ψ a (V ω) ∂freeWalk := by
    intro a
    have hind := (hH a).indepFun (fun b => if b = a then (1 : ℝ) else 0)
    have := hind.integral_mul_eq_mul_integral (hH a).measurable.aestronglyMeasurable
      ((Measurable.of_discrete (f := fun b : Bool × Bool => if b = a then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    have hl := integral_letter (fun b => if b = a then (1 : ℝ) else 0) i
    rw [this, hl]
    simp
    ring
  simp_rw [hone]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun a _ => (hH a).integrable]
  simp_rw [← Finset.mul_sum, hψ]
  simp

/-! ### Kolmogorov's maximal inequality for orthogonal bounded increments -/

/-- Bounded increments under `freeWalk`, each a function of the letters up to its own,
orthogonal to every function of the strictly earlier letters. -/
structure OrthIncr (X : ℕ → (ℕ → Bool × Bool) → ℝ) (K : ℝ) : Prop where
  dep : ∀ i, DependsBelow (i + 1) (X i)
  bound : ∀ i ω, |X i ω| ≤ K
  orth : ∀ i G, DependsBelow i G → ∫ ω, G ω * X i ω ∂freeWalk = 0

/-- Partial sums `Σ_{i<j} X i`. -/
noncomputable def psum (X : ℕ → (ℕ → Bool × Bool) → ℝ) (j : ℕ) (ω : ℕ → Bool × Bool) : ℝ :=
  ∑ i ∈ Finset.range j, X i ω

variable {X : ℕ → (ℕ → Bool × Bool) → ℝ} {K : ℝ}

lemma OrthIncr.dependsBelow_psum (hX : OrthIncr X K) (j : ℕ) : DependsBelow j (psum X j) := by
  intro ω ω' h
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (hX.dep i).mono (Nat.succ_le_of_lt (Finset.mem_range.1 hi)) ω ω' h

/-- Orthogonality of increments gives `E[(Σ_{i<l} X i)²] ≤ l K²`. -/
lemma OrthIncr.integral_sq_le (hX : OrthIncr X K) (l : ℕ) :
    ∫ ω, (psum X l ω) ^ 2 ∂freeWalk ≤ l * K ^ 2 := by
  induction l with
  | zero => simp [psum]
  | succ m ih =>
    have hexp : ∀ ω, (psum X (m + 1) ω) ^ 2 =
        (psum X m ω) ^ 2 + 2 * (psum X m ω * X m ω) + (X m ω) ^ 2 := by
      intro ω; simp only [psum, Finset.sum_range_succ]; ring
    simp_rw [hexp]
    have hS := hX.dependsBelow_psum m
    have hI := hX.dep m
    have i1 : Integrable (fun ω => (psum X m ω) ^ 2) freeWalk :=
      DependsBelow.integrable (N := m) fun ω ω' h => by rw [hS ω ω' h]
    have i2 : Integrable (fun ω => 2 * (psum X m ω * X m ω)) freeWalk :=
      DependsBelow.integrable (N := m + 1) fun ω ω' h => by
        rw [hS.mono (Nat.le_succ m) ω ω' h, hI ω ω' h]
    have i3 : Integrable (fun ω => (X m ω) ^ 2) freeWalk :=
      DependsBelow.integrable (N := m + 1) fun ω ω' h => by rw [hI ω ω' h]
    rw [integral_add (f := fun ω => psum X m ω ^ 2 + 2 * (psum X m ω * X m ω)) (i1.add i2) i3, integral_add i1 i2, integral_const_mul, hX.orth m _ hS]
    have h3 : ∫ ω, (X m ω) ^ 2 ∂freeWalk ≤ K ^ 2 := by
      calc ∫ ω, (X m ω) ^ 2 ∂freeWalk ≤ ∫ _ω, K ^ 2 ∂freeWalk :=
            integral_mono i3 (integrable_const _) fun ω => by
              simp only
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hX.bound m ω) 2
        _ = K ^ 2 := by simp
    push_cast
    linarith

open Classical in
/-- The increments stopped at the first passage of `|Σ_{m<j} X m|` above `λ`. -/
noncomputable def stopIncr (X : ℕ → (ℕ → Bool × Bool) → ℝ) (lam : ℝ) (i : ℕ)
    (ω : ℕ → Bool × Bool) : ℝ :=
  if ∀ j ≤ i, |psum X j ω| < lam then X i ω else 0

lemma OrthIncr.stopped (hX : OrthIncr X K) (hK : 0 ≤ K) (lam : ℝ) :
    OrthIncr (stopIncr X lam) K where
  dep i ω ω' h := by
    have hc : (∀ j ≤ i, |psum X j ω| < lam) ↔ (∀ j ≤ i, |psum X j ω'| < lam) := by
      have : ∀ j ≤ i, psum X j ω = psum X j ω' := fun j hj =>
        (hX.dependsBelow_psum j).mono (by omega) ω ω' h
      exact forall₂_congr fun j hj => by rw [this j hj]
    simp only [TorusEoA.stopIncr, hc, hX.dep i ω ω' h]
  bound i ω := by
    unfold TorusEoA.stopIncr
    split_ifs
    · exact hX.bound i ω
    · simpa using hK
  orth i G hG := by
    classical
    have hrw : ∀ ω, G ω * TorusEoA.stopIncr X lam i ω =
        (G ω * if ∀ j ≤ i, |psum X j ω| < lam then 1 else 0) * X i ω := by
      intro ω; unfold TorusEoA.stopIncr; split_ifs <;> ring
    simp_rw [hrw]
    refine hX.orth i _ fun ω ω' h => ?_
    have hc : (∀ j ≤ i, |psum X j ω| < lam) ↔ (∀ j ≤ i, |psum X j ω'| < lam) := by
      have : ∀ j ≤ i, psum X j ω = psum X j ω' := fun j hj =>
        (hX.dependsBelow_psum j).mono hj ω ω' h
      exact forall₂_congr fun j hj => by rw [this j hj]
    simp only [hG ω ω' h, hc]

/-- After the first passage time `k`, the stopped sum is frozen at `Σ_{i<k} X i`. -/
lemma psum_stopIncr_of_first (X : ℕ → (ℕ → Bool × Bool) → ℝ) (lam : ℝ)
    (ω : ℕ → Bool × Bool) {k : ℕ} (hk : lam ≤ |psum X k ω|)
    (hfirst : ∀ j < k, |psum X j ω| < lam) :
    ∀ l, k ≤ l → psum (stopIncr X lam) l ω = psum X k ω := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    unfold psum
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [stopIncr]
    split_ifs with hc
    · rfl
    · exact absurd (fun j hj => hfirst j (by omega)) hc
  | succ l hl ih =>
    rw [psum, Finset.sum_range_succ, ← psum, ih]
    simp only [stopIncr]
    split_ifs with hc
    · exact absurd (hc k hl) (not_lt.2 hk)
    · simp

/-- **Kolmogorov's maximal inequality** for orthogonal increments bounded by `K`. -/
theorem OrthIncr.kolmogorov (hX : OrthIncr X K) (hK : 0 ≤ K) (l : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    freeWalk {ω | ∃ j ≤ l, lam ≤ |psum X j ω|} ≤ ENNReal.ofReal (l * K ^ 2 / lam ^ 2) := by
  have hY := hX.stopped hK lam
  have hsub : {ω | ∃ j ≤ l, lam ≤ |psum X j ω|} ⊆
      {ω | lam ^ 2 ≤ (psum (stopIncr X lam) l ω) ^ 2} := by
    rintro ω ⟨j, hjl, hj⟩
    classical
    have hex : ∃ j, lam ≤ |psum X j ω| := ⟨j, hj⟩
    have hk : lam ≤ |psum X (Nat.find hex) ω| := Nat.find_spec hex
    have hkj : Nat.find hex ≤ j := Nat.find_min' hex hj
    have hfirst : ∀ m < Nat.find hex, |psum X m ω| < lam :=
      fun m hm => not_le.1 (Nat.find_min hex hm)
    show lam ^ 2 ≤ (psum (stopIncr X lam) l ω) ^ 2
    rw [psum_stopIncr_of_first X lam ω hk hfirst l (by omega)]
    exact (pow_le_pow_left₀ hlam.le hk 2).trans_eq (sq_abs _)
  have hint : Integrable (fun ω => (psum (stopIncr X lam) l ω) ^ 2) freeWalk :=
    DependsBelow.integrable (N := l) fun ω ω' h => by
      rw [hY.dependsBelow_psum l ω ω' h]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sq_nonneg (psum (stopIncr X lam) l ω)) hint (lam ^ 2)
  have hle := hY.integral_sq_le l
  have hreal : freeWalk.real {ω | lam ^ 2 ≤ (psum (stopIncr X lam) l ω) ^ 2} ≤
      l * K ^ 2 / lam ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc freeWalk {ω | ∃ j ≤ l, lam ≤ |psum X j ω|}
      ≤ freeWalk {ω | lam ^ 2 ≤ (psum (stopIncr X lam) l ω) ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (freeWalk.real {ω | lam ^ 2 ≤ (psum (stopIncr X lam) l ω) ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-! ### The free walk on the direction bundle -/

namespace ConservativePair

variable (F : ConservativePair)

/-- The free walk on the bundle: `Z_0 = z`, `Z_{i+1} = ĥ_{ω i} Z_i`. -/
noncomputable def freeOrbit (z : Bundle) (ω : ℕ → Bool × Bool) : ℕ → Bundle
  | 0 => z
  | i + 1 => (F.letterCM (ω i)).bundleMap (freeOrbit z ω i)

/-- `S_j = Σ_{i<j} γ_{ω i}(Z_i)`, the log-stretch of the transported line (L936). -/
noncomputable def freeStretch (j : ℕ) (p : Bundle × (ℕ → Bool × Bool)) : ℝ :=
  ∑ i ∈ Finset.range j, (F.letterCM (p.2 i)).gamma (F.freeOrbit p.1 p.2 i)

/-- The conditional mean increment `b₀(z) = ¼ Σ_a γ_a(z)` (L929). -/
noncomputable def meanStretch (z : Bundle) : ℝ :=
  (1 / 4) * ∑ a : Bool × Bool, (F.letterCM a).gamma z

/-- The centred process `Y_j = S_j - Σ_{i<j} b₀(Z_i)` (L938). -/
noncomputable def freeMart (j : ℕ) (p : Bundle × (ℕ → Bool × Bool)) : ℝ :=
  F.freeStretch j p - ∑ i ∈ Finset.range j, F.meanStretch (F.freeOrbit p.1 p.2 i)

/-- The increment `Y_{i+1} - Y_i = γ_{ω i}(Z_i) - b₀(Z_i)`, for a fixed start `z`. -/
noncomputable def martIncr (z : Bundle) (i : ℕ) (ω : ℕ → Bool × Bool) : ℝ :=
  (F.letterCM (ω i)).gamma (F.freeOrbit z ω i) - F.meanStretch (F.freeOrbit z ω i)

lemma freeMart_eq_psum (z : Bundle) (ω : ℕ → Bool × Bool) (j : ℕ) :
    F.freeMart j (z, ω) = psum (F.martIncr z) j ω := by
  simp [freeMart, freeStretch, psum, martIncr, Finset.sum_sub_distrib]

lemma freeOrbit_congr (z : Bundle) {N : ℕ} {ω ω' : ℕ → Bool × Bool}
    (h : ∀ i < N, ω i = ω' i) : ∀ j ≤ N, F.freeOrbit z ω j = F.freeOrbit z ω' j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [freeOrbit]
    rw [ih (by omega), h j (by omega)]

lemma exists_gamma_bound : ∃ K, 0 ≤ K ∧ ∀ a z, |(F.letterCM a).gamma z| ≤ K := by
  have : ∀ a : Bool × Bool, ∃ K, ∀ z, |(F.letterCM a).gamma z| ≤ K := fun a => by
    obtain ⟨K, hK⟩ := (isCompact_univ (X := Bundle)).exists_bound_of_continuousOn
      (F.letterCM a).continuous_gamma.continuousOn
    exact ⟨K, fun z => by simpa using hK z (Set.mem_univ _)⟩
  choose K hK using this
  refine ⟨∑ a, |K a|, by positivity, fun a z => (hK a z).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

lemma abs_meanStretch_le {K : ℝ} (hK : ∀ a z, |(F.letterCM a).gamma z| ≤ K) (z : Bundle) :
    |F.meanStretch z| ≤ K := by
  unfold meanStretch
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc 1 / 4 * |∑ a : Bool × Bool, (F.letterCM a).gamma z|
      ≤ 1 / 4 * ∑ a : Bool × Bool, |(F.letterCM a).gamma z| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / 4 * ∑ _a : Bool × Bool, K := by gcongr with a; exact hK a z
    _ = K := by simp

/-- For a fixed start, the increments of `Y` are orthogonal to the past and bounded by `2K`. -/
lemma orthIncr_martIncr (z : Bundle) {K : ℝ} (hK : ∀ a z, |(F.letterCM a).gamma z| ≤ K) :
    OrthIncr (F.martIncr z) (2 * K) where
  dep i ω ω' h := by
    simp only [martIncr]
    rw [F.freeOrbit_congr z h i (by omega), h i (by omega)]
  bound i ω := by
    have h1 := hK (ω i) (F.freeOrbit z ω i)
    have h2 := F.abs_meanStretch_le hK (F.freeOrbit z ω i)
    unfold martIncr
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  orth i G hG := by
    have := integral_mul_centred (i := i) (V := fun ω => F.freeOrbit z ω i)
      (fun ω ω' h => F.freeOrbit_congr z h i le_rfl)
      (fun a v => (F.letterCM a).gamma v - F.meanStretch v) (fun v => ?_) hG
    · simpa [martIncr] using this
    · rw [Finset.sum_sub_distrib]
      simp [meanStretch]

lemma measurable_letter_gamma :
    Measurable (fun q : (Bool × Bool) × Bundle => (F.letterCM q.1).gamma q.2) :=
  measurable_from_prod_countable_right fun a => (F.letterCM a).continuous_gamma.measurable

lemma measurable_letter_bundleMap :
    Measurable (fun q : (Bool × Bool) × Bundle => (F.letterCM q.1).bundleMap q.2) :=
  measurable_from_prod_countable_right fun a => (F.letterCM a).continuous_bundleMap.measurable

lemma measurable_freeOrbit (i : ℕ) :
    Measurable (fun p : Bundle × (ℕ → Bool × Bool) => F.freeOrbit p.1 p.2 i) := by
  induction i with
  | zero => exact measurable_fst
  | succ i ih =>
    exact F.measurable_letter_bundleMap.comp
      (((measurable_pi_apply i).comp measurable_snd).prodMk ih)

lemma measurable_meanStretch : Measurable F.meanStretch := by
  unfold meanStretch
  exact (Finset.measurable_sum _ fun a _ => (F.letterCM a).continuous_gamma.measurable).const_mul _

lemma measurable_freeStretch (j : ℕ) : Measurable (F.freeStretch j) := by
  have hsum : F.freeStretch j = fun p => ∑ i ∈ Finset.range j,
      (fun q : (Bool × Bool) × Bundle => (F.letterCM q.1).gamma q.2)
        (p.2 i, F.freeOrbit p.1 p.2 i) := rfl
  rw [hsum]
  refine Finset.measurable_sum (f := fun i (p : Bundle × (ℕ → Bool × Bool)) =>
      (fun q : (Bool × Bool) × Bundle => (F.letterCM q.1).gamma q.2)
        (p.2 i, F.freeOrbit p.1 p.2 i)) _ fun i _ => ?_
  have hpair : Measurable (fun p : Bundle × (ℕ → Bool × Bool) =>
      (p.2 i, F.freeOrbit p.1 p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk (F.measurable_freeOrbit i)
  exact F.measurable_letter_gamma.comp hpair

lemma measurable_freeMart (j : ℕ) : Measurable (F.freeMart j) := by
  unfold freeMart
  exact (F.measurable_freeStretch j).sub (Finset.measurable_sum _ fun i _ =>
    F.measurable_meanStretch.comp (F.measurable_freeOrbit i))

/-- **`lem:rev` for the martingale part** (Kolmogorov form): for any starting law `ρ`,
`P(max_{j≤l} |Y_j| ≥ λ) ≤ C l / λ²`. -/
theorem freeMart_max_ge_le (ρ : MeasureTheory.Measure Bundle)
    [MeasureTheory.IsProbabilityMeasure ρ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, ∀ lam : ℝ, 0 < lam →
      (ρ.prod freeWalk) {p | ∃ j ≤ l, lam ≤ |F.freeMart j p|} ≤
        ENNReal.ofReal (C * l / lam ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := F.exists_gamma_bound
  refine ⟨(2 * K) ^ 2, by positivity, fun l lam hlam => ?_⟩
  have hE : MeasurableSet {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ l, lam ≤ |F.freeMart j p|} := by
    have : {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ l, lam ≤ |F.freeMart j p|} =
        ⋃ j ∈ Finset.range (l + 1), {p | lam ≤ |F.freeMart j p|} := by
      ext p; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (F.measurable_freeMart j))
  rw [Measure.prod_apply hE]
  calc ∫⁻ z, freeWalk (Prod.mk z ⁻¹' {p | ∃ j ≤ l, lam ≤ |F.freeMart j p|}) ∂ρ
      ≤ ∫⁻ _z, ENNReal.ofReal ((2 * K) ^ 2 * l / lam ^ 2) ∂ρ := by
        refine lintegral_mono fun z => ?_
        have hset : Prod.mk z ⁻¹' {p | ∃ j ≤ l, lam ≤ |F.freeMart j p|} =
            {ω | ∃ j ≤ l, lam ≤ |psum (F.martIncr z) j ω|} := by
          ext ω; simp [freeMart_eq_psum]
        rw [hset, mul_comm ((2 * K) ^ 2)]
        exact (F.orthIncr_martIncr z hK).kolmogorov (by positivity) l hlam
    _ = ENNReal.ofReal ((2 * K) ^ 2 * l / lam ^ 2) := by simp

/-! ### Reversal of the first `l` steps -/

end ConservativePair

/-- Index reversal on `[0, l)`: `i ↦ l - 1 - i`, the identity beyond. -/
def revIdx (l i : ℕ) : ℕ := if i < l then l - 1 - i else i

lemma revIdx_involutive (l : ℕ) : Function.Involutive (revIdx l) := by
  intro i; unfold revIdx; split_ifs <;> omega

/-- Label inversion on `[0, l)`. -/
def revLetter (l i : ℕ) (a : Bool × Bool) : Bool × Bool := if i < l then invLetter a else a

/-- The reversed and inverted letters: `ω̌_i = (ω_{l-1-i})⁻¹` for `i < l`. -/
def revW (l : ℕ) (ω : ℕ → Bool × Bool) : ℕ → Bool × Bool :=
  fun i => revLetter l i (ω (revIdx l i))

lemma map_invLetter : letterLaw.map invLetter = letterLaw := by
  have hinv : Function.Involutive invLetter := fun a => by simp [invLetter]
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs]
  simp only [letterLaw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Measure.count_apply (Measurable.of_discrete hs), Measure.count_apply hs,
    ← Set.image_eq_preimage_of_inverse hinv.leftInverse hinv.rightInverse,
    hinv.injective.encard_image]

lemma map_revLetter (l i : ℕ) : letterLaw.map (revLetter l i) = letterLaw := by
  by_cases h : i < l
  · have : revLetter l i = invLetter := funext fun a => by simp [revLetter, h]
    rw [this, map_invLetter]
  · have : revLetter l i = id := funext fun a => by simp [revLetter, h]
    rw [this, Measure.map_id]

lemma measurable_revW (l : ℕ) : Measurable (revW l) :=
  measurable_pi_iff.mpr fun i =>
    (Measurable.of_discrete (f := revLetter l i)).comp (measurable_pi_apply (revIdx l i))

lemma map_revW (l : ℕ) : freeWalk.map (revW l) = freeWalk := by
  let e : ℕ ≃ ℕ := Function.Involutive.toPerm _ (revIdx_involutive l)
  have h1 : freeWalk.map (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool × Bool) e) = freeWalk :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ => letterLaw) e
  have h2 : freeWalk.map (fun x i => revLetter l i (x i)) = freeWalk := by
    unfold freeWalk
    rw [Measure.infinitePi_map_pi _ (fun i => Measurable.of_discrete)]
    congr 1; funext i; exact map_revLetter l i
  have hcomp : revW l = (fun x i => revLetter l i (x i)) ∘
      MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool × Bool) e := by
    funext ω i
    simp only [Function.comp_apply, revW]
    congr 1
    have := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => Bool × Bool) ω (revIdx l i)
    have he : e (revIdx l i) = i := revIdx_involutive l i
    rw [he] at this
    exact this.symm
  have hm : Measurable (fun (x : ℕ → Bool × Bool) i => revLetter l i (x i)) :=
    measurable_pi_iff.mpr fun i =>
      (Measurable.of_discrete (f := revLetter l i)).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hm (MeasurableEquiv.measurable _), h1, h2]

namespace ConservativePair

variable (F : ConservativePair)

lemma _root_.TorusEoA.ConservativeMap.inv_gamma_bundleMap (h : ConservativeMap) (z : Bundle) :
    h.inv.gamma (h.bundleMap z) = - h.gamma z := by
  obtain ⟨q, d⟩ := z
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hd : (d : R2) ≠ 0 := Dir.ne_zero d
    have hD : fderiv ℝ h.toFun x d ≠ 0 := apply_ne_zero_of_abs_det _ (h.abs_det x) hd
    have hid : fderiv ℝ h.invFun (h.toFun x) (fderiv ℝ h.toFun x d) = d := by
      have := congrArg (fun L : R2 →L[ℝ] R2 => L d) (h.fderiv_inv_comp x)
      simpa using this
    have hW : fderiv ℝ h.invFun (h.toFun x) (fderiv ℝ h.toFun x d) ≠ 0 := by rw [hid]; exact hd
    have key := stretch_comp (fderiv ℝ h.toFun x) (fderiv ℝ h.invFun (h.toFun x)) d hd hD hW
    rw [h.fderiv_inv_comp x] at key
    have h0 : stretch (ContinuousLinearMap.id ℝ R2) d = 0 := by
      simp [stretch, div_self (euclNorm_pos hd).ne']
    change stretch (fderiv ℝ h.invFun (h.toFun x))
      (‖fderiv ℝ h.toFun x d‖⁻¹ • fderiv ℝ h.toFun x d) = - stretch (fderiv ℝ h.toFun x) d
    rw [stretch_smul _ _ (inv_ne_zero (norm_ne_zero_iff.mpr hD))]
    linarith

lemma letter_inv_cancel (a : Bool × Bool) (z : Bundle) :
    (F.letterCM (invLetter a)).bundleMap ((F.letterCM a).bundleMap z) = z := by
  obtain ⟨b, s⟩ := a
  cases s
  · exact (F.sel b).inv.inv_bundleMap_bundleMap z
  · exact (F.sel b).inv_bundleMap_bundleMap z

lemma letter_inv_gamma (a : Bool × Bool) (z : Bundle) :
    (F.letterCM (invLetter a)).gamma ((F.letterCM a).bundleMap z) = -(F.letterCM a).gamma z := by
  obtain ⟨b, s⟩ := a
  cases s
  · exact (F.sel b).inv.inv_gamma_bundleMap z
  · exact (F.sel b).inv_gamma_bundleMap z

lemma map_letterCM (ρ : Measure Bundle) (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ)
    (a : Bool × Bool) : ρ.map (F.letterCM a).bundleMap = ρ := by
  obtain ⟨b, s⟩ := a
  have hsel : ρ.map (F.sel b).bundleMap = ρ := by
    cases b
    · exact hρ.2
    · exact hρ.1
  cases s
  · exact map_inv_bundleMap_of_map _ ρ hsel
  · exact hsel

lemma map_freeOrbit (ρ : Measure Bundle) (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ)
    (ω : ℕ → Bool × Bool) (i : ℕ) : ρ.map (fun z => F.freeOrbit z ω i) = ρ := by
  induction i with
  | zero => exact Measure.map_id
  | succ i ih =>
    have : (fun z => F.freeOrbit z ω (i + 1)) =
        (F.letterCM (ω i)).bundleMap ∘ (fun z => F.freeOrbit z ω i) := rfl
    have hm : Measurable (fun z => F.freeOrbit z ω i) :=
      (F.measurable_freeOrbit i).comp (measurable_id.prodMk measurable_const)
    rw [this, ← Measure.map_map (F.letterCM (ω i)).continuous_bundleMap.measurable hm, ih,
      F.map_letterCM ρ hρ]

/-- The reversal `(z, ω) ↦ (Z_l, ω̌)`. -/
noncomputable def revMap (l : ℕ) (p : Bundle × (ℕ → Bool × Bool)) : Bundle × (ℕ → Bool × Bool) :=
  (F.freeOrbit p.1 p.2 l, revW l p.2)

/-- **The reversed process has the same law**, since `Z_l ∼ ρ` independently of the letters. -/
lemma measurePreserving_revMap (ρ : Measure Bundle) [IsProbabilityMeasure ρ]
    (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ) (l : ℕ) :
    MeasurePreserving (F.revMap l) (ρ.prod freeWalk) (ρ.prod freeWalk) := by
  have hsk : MeasurePreserving
      (fun q : (ℕ → Bool × Bool) × Bundle => (revW l q.1, F.freeOrbit q.2 q.1 l))
      (freeWalk.prod ρ) (freeWalk.prod ρ) :=
    MeasurePreserving.skew_product (f := revW l) ⟨measurable_revW l, map_revW l⟩
      (g := fun ω z => F.freeOrbit z ω l) ((F.measurable_freeOrbit l).comp measurable_swap)
      (ae_of_all _ fun ω => F.map_freeOrbit ρ hρ ω l)
  exact (Measure.measurePreserving_swap.comp hsk).comp Measure.measurePreserving_swap

lemma revW_self (n m : ℕ) (ω : ℕ → Bool × Bool) :
    revW (n + 1 + m) ω m = invLetter (ω n) := by
  have h1 : m < n + 1 + m := by omega
  simp [revW, revLetter, revIdx, h1]

lemma freeOrbit_revMap (p : Bundle × (ℕ → Bool × Bool)) (m : ℕ) : ∀ n,
    F.freeOrbit (F.revMap (n + m) p).1 (F.revMap (n + m) p).2 m = F.freeOrbit p.1 p.2 n := by
  induction m with
  | zero => intro n; rfl
  | succ m ih =>
    intro n
    rw [show n + (m + 1) = n + 1 + m by omega]
    simp only [freeOrbit]
    rw [ih (n + 1), show (F.revMap (n + 1 + m) p).2 m = invLetter (p.2 n) from revW_self n m p.2]
    exact F.letter_inv_cancel (p.2 n) _

lemma freeStretch_succ (j : ℕ) (p : Bundle × (ℕ → Bool × Bool)) :
    F.freeStretch (j + 1) p =
      F.freeStretch j p + (F.letterCM (p.2 j)).gamma (F.freeOrbit p.1 p.2 j) := by
  simp only [freeStretch, Finset.sum_range_succ]

/-- `Š_m = S_n - S_{n+m}` along the reversal at time `n + m`. -/
lemma freeStretch_revMap (p : Bundle × (ℕ → Bool × Bool)) (m : ℕ) : ∀ n,
    F.freeStretch m (F.revMap (n + m) p) = F.freeStretch n p - F.freeStretch (n + m) p := by
  induction m with
  | zero => intro n; simp [freeStretch]
  | succ m ih =>
    intro n
    rw [show n + (m + 1) = n + 1 + m by omega, freeStretch_succ, ih (n + 1),
      show (F.revMap (n + 1 + m) p).2 m = invLetter (p.2 n) from revW_self n m p.2]
    have hZ := F.freeOrbit_revMap p m (n + 1)
    rw [hZ]
    have hg := F.letter_inv_gamma (p.2 n) (F.freeOrbit p.1 p.2 n)
    change (F.letterCM (invLetter (p.2 n))).gamma (F.freeOrbit p.1 p.2 (n + 1)) = _ at hg
    rw [hg, F.freeStretch_succ n p]
    ring

/-- `Σ_{i<m} b₀(Ž_i) = B_{n+m+1} - B_{n+1}` along the reversal at time `n + m`. -/
lemma meanSum_revMap (p : Bundle × (ℕ → Bool × Bool)) (m : ℕ) : ∀ n,
    ∑ i ∈ Finset.range m, F.meanStretch (F.freeOrbit (F.revMap (n + m) p).1 (F.revMap (n + m) p).2 i)
      = ∑ i ∈ Finset.range (n + m + 1), F.meanStretch (F.freeOrbit p.1 p.2 i) -
        ∑ i ∈ Finset.range (n + 1), F.meanStretch (F.freeOrbit p.1 p.2 i) := by
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    rw [show n + (m + 1) = n + 1 + m by omega, Finset.sum_range_succ, ih (n + 1),
      F.freeOrbit_revMap p m (n + 1)]
    rw [Finset.sum_range_succ _ (n + 1)]
    ring

/-- The reversal identity `2 S_j = Y_j - Y̌_l + Y̌_{l-j} + b₀(Z_0) - b₀(Z_j)` (L940). -/
lemma two_freeStretch_eq (p : Bundle × (ℕ → Bool × Bool)) {j l : ℕ} (hj : j ≤ l) :
    2 * F.freeStretch j p = F.freeMart j p - F.freeMart l (F.revMap l p) +
      F.freeMart (l - j) (F.revMap l p) + F.meanStretch p.1 -
        F.meanStretch (F.freeOrbit p.1 p.2 j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hk : j + k - j = k := by omega
  rw [hk]
  have e1 := F.freeStretch_revMap p (j + k) 0
  have e2 := F.freeStretch_revMap p k j
  have e3 := F.meanSum_revMap p (j + k) 0
  have e4 := F.meanSum_revMap p k j
  simp only [zero_add] at e1 e3
  have e5 : ∑ i ∈ Finset.range (j + 1), F.meanStretch (F.freeOrbit p.1 p.2 i) =
      ∑ i ∈ Finset.range j, F.meanStretch (F.freeOrbit p.1 p.2 i) +
        F.meanStretch (F.freeOrbit p.1 p.2 j) := Finset.sum_range_succ _ _
  have e6 : ∑ i ∈ Finset.range 1, F.meanStretch (F.freeOrbit p.1 p.2 i) = F.meanStretch p.1 := by
    simp; rfl
  have e7 : F.freeStretch 0 p = 0 := by simp [freeStretch]
  unfold freeMart
  rw [e1, e2, e3, e4, e5, e6, e7]
  ring

lemma measurableSet_freeMart_max (l : ℕ) (lam : ℝ) :
    MeasurableSet {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ l, lam ≤ |F.freeMart j p|} := by
  have : {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ l, lam ≤ |F.freeMart j p|} =
      ⋃ j ∈ Finset.range (l + 1), {p | lam ≤ |F.freeMart j p|} := by
    ext p; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (F.measurable_freeMart j))

/-- **`lem:rev`, Kolmogorov form** (L931–942). -/
theorem freeStretch_max_ge_le (ρ : MeasureTheory.Measure Bundle)
    [MeasureTheory.IsProbabilityMeasure ρ] (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, ∀ lam : ℝ, 0 < lam →
      (ρ.prod freeWalk) {p | ∃ j ≤ l, lam ≤ |F.freeStretch j p|} ≤
        ENNReal.ofReal (C * l / lam ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := F.exists_gamma_bound
  obtain ⟨C₀, hC₀, hY⟩ := F.freeMart_max_ge_le ρ
  refine ⟨18 * C₀ + 4 * K ^ 2, by positivity, fun l lam hlam => ?_⟩
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  by_cases hbig : 2 * K ≤ lam
  · set A := {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ l, lam / 3 ≤ |F.freeMart j p|} with hA
    have hsub : {p | ∃ j ≤ l, lam ≤ |F.freeStretch j p|} ⊆ A ∪ F.revMap l ⁻¹' A := by
      rintro p ⟨j, hjl, hj⟩
      have hid := F.two_freeStretch_eq p hjl
      have hb0 := F.abs_meanStretch_le hK p.1
      have hbj := F.abs_meanStretch_le hK (F.freeOrbit p.1 p.2 j)
      by_contra hcon
      simp only [Set.mem_union, Set.mem_preimage, hA, Set.mem_ofPred_eq, not_or, not_exists,
        not_and, not_le] at hcon
      have h1 := hcon.1 j hjl
      have h2 := hcon.2 l le_rfl
      have h3 := hcon.2 (l - j) (Nat.sub_le l j)
      rw [abs_le] at hb0 hbj
      rw [abs_lt] at h1 h2 h3
      rcases le_abs'.1 hj with hj | hj
      · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hb0.1, hb0.2, hbj.1, hbj.2]
      · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hb0.1, hb0.2, hbj.1, hbj.2]
    have hAm : MeasurableSet A := F.measurableSet_freeMart_max l (lam / 3)
    have hT := F.measurePreserving_revMap ρ hρ l
    have hYA := hY l (lam / 3) (by positivity)
    calc (ρ.prod freeWalk) {p | ∃ j ≤ l, lam ≤ |F.freeStretch j p|}
        ≤ (ρ.prod freeWalk) (A ∪ F.revMap l ⁻¹' A) := measure_mono hsub
      _ ≤ (ρ.prod freeWalk) A + (ρ.prod freeWalk) (F.revMap l ⁻¹' A) := measure_union_le _ _
      _ = (ρ.prod freeWalk) A + (ρ.prod freeWalk) A := by
          rw [hT.measure_preimage hAm.nullMeasurableSet]
      _ ≤ ENNReal.ofReal (C₀ * l / (lam / 3) ^ 2) + ENNReal.ofReal (C₀ * l / (lam / 3) ^ 2) :=
          add_le_add hYA hYA
      _ = ENNReal.ofReal (2 * (C₀ * l / (lam / 3) ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
      _ ≤ ENNReal.ofReal ((18 * C₀ + 4 * K ^ 2) * l / lam ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h18 : 2 * (C₀ * l / (lam / 3) ^ 2) = 18 * C₀ * l / lam ^ 2 := by
            field_simp; ring
          rw [h18, div_le_div_iff_of_pos_right (by positivity)]
          nlinarith [mul_nonneg (sq_nonneg K) hl0]
  · replace hbig := not_le.1 hbig
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl
      have hempty : {p : Bundle × (ℕ → Bool × Bool) | ∃ j ≤ 0, lam ≤ |F.freeStretch j p|} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro j hj h
        rw [Nat.le_zero.1 hj] at h
        simp [freeStretch] at h
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · calc (ρ.prod freeWalk) {p | ∃ j ≤ l, lam ≤ |F.freeStretch j p|} ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ (by positivity)]
          have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
          have hsq : lam ^ 2 < (2 * K) ^ 2 := pow_lt_pow_left₀ hbig hlam.le two_ne_zero
          nlinarith [mul_le_mul_of_nonneg_left hl1 (sq_nonneg K), mul_nonneg hC₀ hl0]

end ConservativePair

end TorusEoA

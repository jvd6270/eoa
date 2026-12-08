import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Escape of the free random walk (assumption E5)

Torus paper L960–966, inside the proof of `prop:slow`: the reduced word of the walk with
cancellations reaches length `n` within `5n` steps with probability tending to one.

Proof. Let `X_j = -1` when the `j`-th letter cancels the head of the reduced word (or equals
the fixed letter `(true, true)` when the word is empty) and `X_j = 1` otherwise. The length
after `m` steps is at least `∑_{j<m} X_j`. Given the first `j` letters, exactly one of the four
values of the `j`-th letter gives `X_j = -1`, so `Y_j = X_j - 1/2` is orthogonal to every
function of the first `j` letters (independence of coordinates under `infinitePi`). Hence
`E[(∑_{j<m} Y_j)²] ≤ 9m/4`, and Chebyshev gives `P(∑_{j<5n} X_j < n) ≤ 5/n`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace TorusEoA

/-- The uniform law on the four signed letters `(generator, sign)`. -/
noncomputable def letterLaw : MeasureTheory.Measure (Bool × Bool) :=
  (4 : ENNReal)⁻¹ • MeasureTheory.Measure.count

instance : MeasureTheory.IsProbabilityMeasure letterLaw := by
  constructor
  simp [letterLaw, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- I.i.d. uniform signed letters. -/
noncomputable def freeWalk : MeasureTheory.Measure (ℕ → Bool × Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ => letterLaw)

/-- The inverse letter. -/
def invLetter (a : Bool × Bool) : Bool × Bool := (a.1, !a.2)

/-- Append a letter (as the new last letter applied, stored at the head) and cancel. -/
def stepReduce : List (Bool × Bool) → Bool × Bool → List (Bool × Bool)
  | [], a => [a]
  | b :: rest, a => if a = invLetter b then rest else a :: b :: rest

/-- The reduced word after `j` steps of the free walk. -/
def redWord (ω : ℕ → Bool × Bool) : ℕ → List (Bool × Bool)
  | 0 => []
  | j + 1 => stepReduce (redWord ω j) (ω j)

instance : MeasureTheory.IsProbabilityMeasure freeWalk := by
  unfold freeWalk; infer_instance

/-! ### The ±1 increments -/

/-- The letter that cancels the head of `w` (the fixed letter `(true, true)` at the root). -/
def backLetter : List (Bool × Bool) → Bool × Bool
  | [] => (true, true)
  | b :: _ => invLetter b

/-- The increment `X_j ∈ {-1, 1}`: `-1` exactly for the backtracking letter. -/
noncomputable def incr (w : List (Bool × Bool)) (a : Bool × Bool) : ℝ :=
  if a = backLetter w then -1 else 1

lemma length_stepReduce_ge (w : List (Bool × Bool)) (a : Bool × Bool) :
    (w.length : ℝ) + incr w a ≤ (stepReduce w a).length := by
  cases w with
  | nil =>
    by_cases h : a = (true, true) <;> simp [stepReduce, incr, backLetter, h]
  | cons b rest =>
    by_cases h : a = invLetter b <;> simp [stepReduce, incr, backLetter, h]

/-- The centred increment `Y_j = X_j - 1/2`. -/
noncomputable def incrC (ω : ℕ → Bool × Bool) (j : ℕ) : ℝ := incr (redWord ω j) (ω j) - 1 / 2

/-- `∑_{j<m} Y_j`. -/
noncomputable def sumC (m : ℕ) (ω : ℕ → Bool × Bool) : ℝ := ∑ j ∈ Finset.range m, incrC ω j

lemma length_redWord_ge (ω : ℕ → Bool × Bool) (m : ℕ) :
    sumC m ω + m / 2 ≤ (redWord ω m).length := by
  induction m with
  | zero => simp [sumC, redWord]
  | succ m ih =>
    have h := length_stepReduce_ge (redWord ω m) (ω m)
    rw [show redWord ω (m + 1) = stepReduce (redWord ω m) (ω m) from rfl]
    simp only [sumC, Finset.sum_range_succ, incrC] at ih ⊢
    push_cast
    linarith

lemma abs_incrC_le (ω : ℕ → Bool × Bool) (j : ℕ) : |incrC ω j| ≤ 3 / 2 := by
  simp only [incrC, incr]
  split_ifs <;> rw [abs_le] <;> constructor <;> norm_num

/-! ### Functions of the first `N` letters -/

/-- `G` depends only on the letters `ω 0, …, ω (N-1)`. -/
def DependsBelow (N : ℕ) (G : (ℕ → Bool × Bool) → ℝ) : Prop :=
  ∀ ω ω' : ℕ → Bool × Bool, (∀ i < N, ω i = ω' i) → G ω = G ω'

lemma redWord_congr {N : ℕ} {ω ω' : ℕ → Bool × Bool} (h : ∀ i < N, ω i = ω' i) :
    ∀ j ≤ N, redWord ω j = redWord ω' j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [redWord]
    rw [ih (by omega), h j (by omega)]

/-- Extend a finite history arbitrarily. -/
def extendW (N : ℕ) (h : Finset.range N → Bool × Bool) : ℕ → Bool × Bool :=
  fun i => if hi : i ∈ Finset.range N then h ⟨i, hi⟩ else (true, true)

lemma DependsBelow.eq_comp {N : ℕ} {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow N G) :
    G = (fun h => G (extendW N h)) ∘ (Finset.range N).restrict := by
  funext ω
  apply hG
  intro i hi
  have hi' : i ∈ Finset.range N := Finset.mem_range.2 hi
  simp [extendW, Finset.restrict, hi']

lemma DependsBelow.measurable {N : ℕ} {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow N G) :
    Measurable G := by
  rw [hG.eq_comp]
  exact Measurable.of_discrete.comp (Finset.measurable_restrict _)

lemma DependsBelow.integrable {N : ℕ} {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow N G) :
    Integrable G freeWalk := by
  set φ : (Finset.range N → Bool × Bool) → ℝ := fun h => G (extendW N h) with hφ
  refine Integrable.of_bound hG.measurable.aestronglyMeasurable (∑ h, ‖φ h‖)
    (ae_of_all _ fun ω => ?_)
  rw [hG.eq_comp]
  exact Finset.single_le_sum (f := fun h => ‖φ h‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

lemma dependsBelow_incrC (j : ℕ) : DependsBelow (j + 1) (fun ω => incrC ω j) := by
  intro ω ω' h
  simp only [incrC]
  rw [redWord_congr h j (by omega), h j (by omega)]

lemma dependsBelow_sumC (m : ℕ) : DependsBelow m (sumC m) := by
  intro ω ω' h
  simp only [sumC]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact dependsBelow_incrC j ω ω' fun i hi => h i (by simp at hj; omega)

/-! ### Independence of the present letter from the past -/

lemma indep_past_present (j : ℕ) :
    IndepFun (Finset.range j).restrict (fun ω : ℕ → Bool × Bool => ω j) freeWalk := by
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ => letterLaw)
    (X := fun _ (x : Bool × Bool) => x) (fun _ => measurable_id)).indepFun_finset
      (Finset.range j) {j} (by simp) (fun _ => measurable_pi_apply _)
  exact h.comp measurable_id (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)

lemma DependsBelow.indepFun {j : ℕ} {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow j G)
    (ψ : Bool × Bool → ℝ) : IndepFun G (fun ω => ψ (ω j)) freeWalk := by
  have := (indep_past_present j).comp (φ := fun h => G (extendW j h)) (ψ := ψ)
    Measurable.of_discrete Measurable.of_discrete
  convert this using 1
  · exact hG.eq_comp
  · rfl

lemma integral_letter (ψ : Bool × Bool → ℝ) (j : ℕ) :
    ∫ ω, ψ (ω j) ∂freeWalk = (1 / 4) * ∑ a, ψ a := by
  have h1 : freeWalk.map (fun ω => ω j) = letterLaw := by
    unfold freeWalk; exact Measure.infinitePi_map_eval _ j
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, h1, integral_fintype Integrable.of_finite,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [letterLaw, Measure.real]

/-- Centred increment against a fixed backtracking letter `b`. -/
noncomputable def yb (b a : Bool × Bool) : ℝ := if a = b then -3 / 2 else 1 / 2

lemma sum_yb (b : Bool × Bool) : ∑ a, yb b a = 0 := by
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [yb, Fintype.sum_prod_type] <;> norm_num

/-- **Orthogonality**: `Y_j` is orthogonal to every function of the first `j` letters. -/
lemma integral_mul_incrC (j : ℕ) {G : (ℕ → Bool × Bool) → ℝ} (hG : DependsBelow j G) :
    ∫ ω, G ω * incrC ω j ∂freeWalk = 0 := by
  have hdec : ∀ ω, G ω * incrC ω j = ∑ b : Bool × Bool,
      (G ω * (if backLetter (redWord ω j) = b then 1 else 0)) * yb b (ω j) := by
    intro ω
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [incrC, incr, yb]
    split_ifs <;> ring
  have hG' : ∀ b : Bool × Bool, DependsBelow j
      (fun ω => G ω * (if backLetter (redWord ω j) = b then 1 else 0)) := by
    intro b ω ω' h
    simp only
    rw [hG ω ω' h, redWord_congr h j le_rfl]
  simp_rw [hdec]
  rw [integral_finsetSum _ ?_]
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hind := (hG' b).indepFun (yb b)
    have := hind.integral_mul_eq_mul_integral (hG' b).measurable.aestronglyMeasurable
      ((Measurable.of_discrete (f := yb b)).comp (measurable_pi_apply j)).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, integral_letter, sum_yb]
    ring
  · intro b _
    refine DependsBelow.integrable (N := j + 1) ?_
    intro ω ω' h
    have := (hG' b) ω ω' fun i hi => h i (by omega)
    simp only at this ⊢
    rw [this, h j (by omega)]

/-! ### Second moment and Chebyshev -/

lemma integral_sumC_sq_le (m : ℕ) : ∫ ω, (sumC m ω) ^ 2 ∂freeWalk ≤ 9 / 4 * m := by
  induction m with
  | zero => simp [sumC]
  | succ m ih =>
    have hexp : ∀ ω, (sumC (m + 1) ω) ^ 2 =
        (sumC m ω) ^ 2 + 2 * (sumC m ω * incrC ω m) + (incrC ω m) ^ 2 := by
      intro ω; simp only [sumC, Finset.sum_range_succ]; ring
    simp_rw [hexp]
    have hS := dependsBelow_sumC m
    have hI := dependsBelow_incrC m
    have i1 : Integrable (fun ω => (sumC m ω) ^ 2) freeWalk :=
      DependsBelow.integrable (N := m) fun ω ω' h => by rw [hS ω ω' h]
    have i2 : Integrable (fun ω => 2 * (sumC m ω * incrC ω m)) freeWalk :=
      DependsBelow.integrable (N := m + 1) fun ω ω' h => by
        rw [hS ω ω' fun i hi => h i (by omega), show incrC ω m = incrC ω' m from hI ω ω' h]
    have i3 : Integrable (fun ω => (incrC ω m) ^ 2) freeWalk :=
      DependsBelow.integrable (N := m + 1) fun ω ω' h => by rw [show incrC ω m = incrC ω' m from hI ω ω' h]
    rw [integral_add (f := fun ω => sumC m ω ^ 2 + 2 * (sumC m ω * incrC ω m)) (i1.add i2) i3,
      integral_add i1 i2, integral_const_mul,
      integral_mul_incrC m hS]
    have h3 : ∫ ω, (incrC ω m) ^ 2 ∂freeWalk ≤ 9 / 4 := by
      calc ∫ ω, (incrC ω m) ^ 2 ∂freeWalk ≤ ∫ _ω, (9 / 4 : ℝ) ∂freeWalk := by
            refine integral_mono i3 (integrable_const _) fun ω => ?_
            have := abs_incrC_le ω m
            rw [abs_le] at this
            simp only
            nlinarith
        _ = 9 / 4 := by simp
    push_cast
    linarith

/-- **Escape** (L960–966): the reduced word reaches length `n` within `5n` steps with
probability tending to one. -/
theorem tendsto_freeWalk_not_escaped :
    Filter.Tendsto (fun n : ℕ => freeWalk {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n})
      Filter.atTop (nhds 0) := by
  have key : ∀ n : ℕ, 1 ≤ n →
      freeWalk {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n} ≤ ENNReal.ofReal (5 / n) := by
    intro n hn
    have hsub : {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n} ⊆
        {ω | 9 / 4 * (n : ℝ) ^ 2 ≤ (sumC (5 * n) ω) ^ 2} := by
      intro ω hω
      have h1 := hω (5 * n) le_rfl
      have h2 := length_redWord_ge ω (5 * n)
      have h3 : ((redWord ω (5 * n)).length : ℝ) < n := by exact_mod_cast h1
      simp only [Set.mem_ofPred_eq]
      push_cast at h2
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hint : Integrable (fun ω => (sumC (5 * n) ω) ^ 2) freeWalk :=
      DependsBelow.integrable (N := 5 * n) fun ω ω' h => by
        rw [dependsBelow_sumC (5 * n) ω ω' h]
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => sq_nonneg (sumC (5 * n) ω)) hint (9 / 4 * (n : ℝ) ^ 2)
    have hle := integral_sumC_sq_le (5 * n)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hreal : freeWalk.real {ω | 9 / 4 * (n : ℝ) ^ 2 ≤ (sumC (5 * n) ω) ^ 2} ≤ 5 / n := by
      rw [le_div_iff₀ hnpos]
      push_cast at hle
      nlinarith
    calc freeWalk {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n}
        ≤ freeWalk {ω | 9 / 4 * (n : ℝ) ^ 2 ≤ (sumC (5 * n) ω) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (freeWalk.real {ω | 9 / 4 * (n : ℝ) ^ 2 ≤ (sumC (5 * n) ω) ^ 2}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (5 / n) := ENNReal.ofReal_le_ofReal hreal
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (5 / (n : ℝ))) atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using key n hn

end TorusEoA

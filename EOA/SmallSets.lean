import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Selecting a perturbation and separating two words

The local geometry enters through three estimates. A frozen suffix has total
Jacobian one, independent perturbations give a moment bound for each test,
and a short interval inside a long matrix box catches little word mass.
Here we prove the measure and counting consequences of those estimates.
-/

open MeasureTheory

namespace EOA

/-- A diffeomorphism of a space of normalized volume has little room for
a large Jacobian. The change of variables formula supplies `hmass`. -/
theorem largeJacobian_bound {X : Type*} [MeasurableSpace X]
    {V : Measure X} [IsFiniteMeasure V] {j : X → ℝ}
    (h0 : 0 ≤ᵐ[V] j) (hmass : ∫ x, j x ∂V = 1) {t : ℝ} (ht : 0 < t) :
    V {x | t ≤ j x} ≤ ENNReal.ofReal (1 / t) := by
  have hj : Integrable j V := integrable_of_integral_eq_one hmass
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg h0 hj t).trans_eq hmass

/-- `z i θ` counts the simultaneous successes of `K` words at isolated inputs.
Only these contributions are summed. The exceptional probability `err` is
uniform in the parameter, so its coefficient stays one, even for many tests. -/
theorem smallSet_selection {Θ ι : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] (tests : Finset ι)
    (p z : ι → Θ → ℝ) {err b : ℝ} {K : ℕ}
    (hpass : ∀ i ∈ tests, ∀ θ, p i θ ^ K ≤ err + z i θ)
    (h0 : ∀ i ∈ tests, ∀ θ, 0 ≤ z i θ)
    (hint : ∀ i ∈ tests, Integrable (z i) μ)
    (hmean : ∀ i ∈ tests, (∫ θ, z i θ ∂μ) ≤ b ^ K) :
    ∃ θ, ∀ i ∈ tests, p i θ ^ K ≤ err + tests.card * b ^ K := by
  obtain ⟨θ, hθ⟩ := exists_le_integral (integrable_finsetSum tests hint)
  have htotal : (∫ x, ∑ i ∈ tests, z i x ∂μ) ≤ tests.card * b ^ K := by
    rw [integral_finsetSum tests hint]
    calc
      _ ≤ ∑ _i ∈ tests, b ^ K := Finset.sum_le_sum hmean
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨θ, fun i hi => (hpass i hi θ).trans (add_le_add_right ?_ _)⟩
  exact (Finset.single_le_sum (f := fun j => z j θ) (fun j hj => h0 j hj θ) hi).trans
    (hθ.trans htotal)

/-- The logarithmic contributions of position and transverse coordinates
are collected in `u`. They cancel exactly between the long box count and
the probability per shortened box. -/
theorem shortBox_budget {T u : ℝ} (hT : 20 ≤ T) :
    Real.exp (T / 1000 + u + T / 8) * Real.exp (T / 50 - u - T / 5) < 1 / 2 := by
  rw [← Real.exp_add, ← neg_neg (T / 1000 + u + T / 8 + (T / 50 - u - T / 5)),
    Real.exp_neg, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)

/-- Each regular word belongs to its assigned long box. If the words in a
box lie in an axial interval of length `width`, the short-box test bounds
their total weight by `cap`. One box must contain a separated pair. -/
theorem separated_words {W B : Type*} [DecidableEq B]
    (words : Finset W) (boxes : Finset B) (box : W → B) (axis weight : W → ℝ)
    {width cap : ℝ} (hbox : ∀ w ∈ words, box w ∈ boxes)
    (hcap : 0 ≤ cap) (hcount : boxes.card * cap < ∑ w ∈ words, weight w)
    (hshort : ∀ b ∈ boxes, ∀ a : ℝ,
      (∀ w ∈ words, box w = b → axis w ∈ Set.Icc a (a + width)) →
      (∑ w ∈ words with box w = b, weight w) ≤ cap) :
    ∃ x ∈ words, ∃ y ∈ words, box x = box y ∧ width ≤ axis x - axis y := by
  rw [← nsmul_eq_mul] at hcount
  obtain ⟨b, hb, hmass⟩ :=
    Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hbox hcount
  have hne : (words.filter fun w => box w = b).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    exact hmass.not_ge hcap
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ axis hne
  obtain ⟨hyw, hyb⟩ := Finset.mem_filter.mp hy
  by_contra h
  apply hmass.not_ge
  apply hshort b hb (axis y)
  intro x hx hxb
  refine ⟨hmin x (Finset.mem_filter.mpr ⟨hx, hxb⟩), ?_⟩
  have hlt : axis x - axis y < width :=
    lt_of_not_ge fun hsep => h ⟨x, hx, y, hyw, hxb.trans hyb.symm, hsep⟩
  linarith

end EOA

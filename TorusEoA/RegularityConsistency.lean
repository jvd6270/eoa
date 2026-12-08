import TorusEoA.Regularity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Consistency of the `C^r` statement with the `C²` statement

Checks written by the independent reviewer of round 15 and kept as part of the library:

* `((⊤ : ℕ∞) : WithTop ℕ∞)` is `∞` (smooth), not `ω` (analytic), and `2 ≤ n` ranges over
  `{2, 3, …, ∞}`;
* `CkClose 2 δ f g ↔ C2Close δ f g` (`ckClose_two_iff`);
* `TargetStatementIn 2 ↔ TargetStatement` (`targetStatementIn_two_iff`): the class-`C²` instance of
  the general statement is exactly the earlier target statement (`Main.lean`).
-/

open scoped ContDiff

namespace TorusEoA


-- 1. The coercion of ⊤ : ℕ∞ is `∞` (smooth), not `ω` (analytic).
example : ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ := rfl
example : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ ω := WithTop.coe_ne_top
example (f : ℝ → ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ↔ ∀ m : ℕ, ContDiff ℝ m f :=
  contDiff_infty
example : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
  Real.smoothTransition.contDiff


-- 2 ≤ n in ℕ∞ ranges over {2,3,...} ∪ {⊤}
example (n : ℕ∞) : 2 ≤ n ↔ n = ⊤ ∨ ∃ m : ℕ, 2 ≤ m ∧ n = m := by
  constructor
  · intro h
    induction n using ENat.recTopCoe with
    | top => exact Or.inl rfl
    | coe m => exact Or.inr ⟨m, by exact_mod_cast h, rfl⟩
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact le_top
    · exact_mod_cast hm

-- 7. Every conservative map is of class 2.
lemma isOfClass_two (h : ConservativeMap) : h.IsOfClass 2 :=
  ⟨h.contDiff_toFun, h.contDiff_invFun⟩

-- norm of second iterated derivative difference equals the fderiv-fderiv one
lemma norm_iter2_sub (f g : R2 → R2) (x : R2) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ := by
  set B := fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x
  set T := iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x
  have hT : ∀ m : Fin 2 → R2, T m = B (m 0) (m 1) := by
    intro m
    simp [T, B, iteratedFDeriv_two_apply]
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun m => ?_
    rw [hT, Fin.prod_univ_two, ← mul_assoc]
    exact B.le_opNorm₂ _ _
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w => ?_
    have := T.le_opNorm ![v, w]
    rw [hT] at this
    simpa [Fin.prod_univ_two, mul_assoc] using this

lemma norm_iter1_sub (f g : R2 → R2) (x : R2) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ =
      ‖fderiv ℝ f x - fderiv ℝ g x‖ := by
  set B := fderiv ℝ f x - fderiv ℝ g x
  set T := iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x
  have hT : ∀ m : Fin 1 → R2, T m = B (m 0) := by
    intro m
    simp [T, B]
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun m => ?_
    rw [hT, Fin.prod_univ_one]
    exact B.le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have := T.le_opNorm ![v]
    rw [hT] at this
    simpa using this

lemma ckClose_two_iff (δ : ℝ) (f g : ConservativeMap) : CkClose 2 δ f g ↔ C2Close δ f g := by
  constructor
  · intro h
    refine ⟨fun x => ⟨(h x).1, ?_⟩, fun x => ?_⟩
    · have := (h x).2 1 le_rfl (by norm_num)
      rwa [norm_iter1_sub] at this
    · have := (h x).2 2 (by norm_num) le_rfl
      rwa [norm_iter2_sub] at this
  · rintro ⟨h1, h2⟩ x
    refine ⟨(h1 x).1, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · rw [norm_iter1_sub]; exact (h1 x).2
    · rw [norm_iter2_sub]; exact h2 x

lemma CkClose.mono_two_aux {k K : ℕ} (hkK : k ≤ K) {δ : ℝ} {f g : ConservativeMap}
    (h : CkClose K δ f g) : CkClose k δ f g := fun x =>
  ⟨(h x).1, fun j hj1 hjk => (h x).2 j hj1 (hjk.trans hkK)⟩

/-- 7. The class-`C²` instance of the general statement is exactly the earlier statement. -/
theorem targetStatementIn_two_iff : TargetStatementIn 2 ↔ TargetStatement := by
  constructor
  · rintro ⟨hO, hD⟩
    refine ⟨fun F hF => ?_, fun F ε hε => ?_⟩
    · obtain ⟨δ, hδ, h⟩ := hO F ⟨isOfClass_two _, isOfClass_two _⟩ hF
      exact ⟨δ, hδ, fun G h1 h2 => h G ⟨isOfClass_two _, isOfClass_two _⟩ h1 h2⟩
    · obtain ⟨G, -, h1, h2, hG⟩ := hD F ⟨isOfClass_two _, isOfClass_two _⟩ 2 le_rfl ε hε
      exact ⟨G, (ckClose_two_iff _ _ _).1 h1, (ckClose_two_iff _ _ _).1 h2, hG⟩
  · rintro ⟨hO, hD⟩
    refine ⟨fun F _ hF => ?_, fun F _ k hk ε hε => ?_⟩
    · obtain ⟨δ, hδ, h⟩ := hO F hF
      exact ⟨δ, hδ, fun G _ h1 h2 => h G h1 h2⟩
    · obtain ⟨G, h1, h2, hG⟩ := hD F ε hε
      have hk2 : k ≤ 2 := by exact_mod_cast hk
      exact ⟨G, ⟨isOfClass_two _, isOfClass_two _⟩,
        ((ckClose_two_iff _ _ _).2 h1).mono_two_aux hk2, ((ckClose_two_iff _ _ _).2 h2).mono_two_aux hk2, hG⟩

end TorusEoA

import TorusEoA.Bundle
import TorusEoA.Regularity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coexpansion for conservative pairs on the flat two-torus

We use DeWitt's `TorusEoA` lifts, Euclidean length and order of composition.
In the standard orthonormal coordinates a covector is a column. It travels
from `x` to `W x` by the inverse transpose of the derivative of the forward
word `W`. The quarter turn identifies this action with the tangent action up
to a signed Jacobian factor. Both orientation signs are allowed.
-/

open TorusEoA

namespace EOA.Torus

noncomputable section

/-- The unit covector normal to a unit vector, in oriented flat coordinates. -/
def turn (v : R2) : R2 := ![-v 1, v 0]

theorem norm_turn (v : R2) : euclNorm (turn v) = euclNorm v := by
  simp [turn, euclNorm, add_comm]

theorem turn_surjective : Function.Surjective turn := by
  intro q
  refine ⟨![q 1, -q 0], ?_⟩
  funext i
  fin_cases i <;> simp [turn]

/-- The signed identity `A⁻ᵀ J = (det A)⁻¹ J A` in dimension two. -/
theorem inverseTranspose_turn (A : Matrix (Fin 2) (Fin 2) ℝ) (v : R2) :
    (A⁻¹).transpose.mulVec (turn v) = A.det⁻¹ • turn (A.mulVec v) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.transpose_smul, Matrix.smul_mulVec]
  congr 1
  funext i
  fin_cases i <;> simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The cotangent action of an invertible derivative, computed in coordinates. -/
def coAction (D : R2 →L[ℝ] R2) (q : R2) : R2 :=
  ((LinearMap.toMatrix' D.toLinearMap)⁻¹).transpose.mulVec q

/-- This length formula retains the Jacobian, so it also applies off the
area-preserving locus. -/
theorem norm_coAction_turn (D : R2 →L[ℝ] R2) (v : R2) :
    euclNorm (coAction D (turn v)) = |D.det|⁻¹ * euclNorm (D v) := by
  simp only [coAction, inverseTranspose_turn, euclNorm_smul, norm_turn, abs_inv,
    LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_coe]

/-! ## The Jacobian correction in arbitrary surface frames

At each source point choose one orthonormal frame for all words. Target
frames may be chosen separately for every word. Neither a continuous frame
nor a global orientation is needed. `D x w` is the word derivative in these
frames. The identities are linear in the weights and therefore apply in
particular to any law on a finite set of words.
-/

theorem log_coAction_turn (D : R2 →L[ℝ] R2) (hD : D.det ≠ 0)
    {v : R2} (hv : euclNorm v = 1) :
    Real.log (euclNorm (coAction D (turn v))) =
      Real.log (euclNorm (D v)) - Real.log |D.det| := by
  have hu : IsUnit D.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD)
  have hDv : D v ≠ 0 := by
    intro h
    have hv0 : v = 0 := ((Module.End.isUnit_iff _).mp hu).injective (by simpa using h)
    simp [hv0, euclNorm] at hv
  rw [norm_coAction_turn, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hD))
    (euclNorm_pos hDv).ne', Real.log_inv, sub_eq_add_neg, add_comm]

theorem weighted_surface_growth {Ω : Type*} [Fintype Ω] (D : Ω → R2 →L[ℝ] R2)
    (p : Ω → ℝ) (hD : ∀ w, (D w).det ≠ 0) {v : R2} (hv : euclNorm v = 1) :
    ∑ w, p w * Real.log (euclNorm (coAction (D w) (turn v))) =
      (∑ w, p w * Real.log (euclNorm (D w v))) - ∑ w, p w * Real.log |(D w).det| := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [log_coAction_turn (D w) (hD w) hv, mul_sub]

/-- The same uniform lower bound works for cotangent growth and for tangent
growth minus the mean log absolute Jacobian. -/
theorem weighted_surface_criterion {X Ω : Type*} [Fintype Ω]
    (D : X → Ω → R2 →L[ℝ] R2) (p : Ω → ℝ) (hD : ∀ x w, (D x w).det ≠ 0) (β : ℝ) :
    (∀ x q, euclNorm q = 1 → β ≤ ∑ w, p w * Real.log (euclNorm (coAction (D x w) q))) ↔
    (∀ x v, euclNorm v = 1 → β + (∑ w, p w * Real.log |(D x w).det|) ≤
      ∑ w, p w * Real.log (euclNorm (D x w v))) := by
  constructor
  · intro h x v hv
    have hq := h x (turn v) ((norm_turn v).trans hv)
    rwa [weighted_surface_growth (D x) p (hD x) hv, le_sub_iff_add_le] at hq
  · intro h x q hq
    obtain ⟨v, rfl⟩ := turn_surjective q
    have hv := (norm_turn v).symm.trans hq
    rw [weighted_surface_growth (D x) p (hD x) hv, le_sub_iff_add_le]
    exact h x v hv

/-- For area-preserving surface derivatives no correction remains. -/
theorem weighted_area_iff {X Ω : Type*} [Fintype Ω]
    (D : X → Ω → R2 →L[ℝ] R2) (p : Ω → ℝ) (hD : ∀ x w, |(D x w).det| = 1) (β : ℝ) :
    (∀ x q, euclNorm q = 1 → β ≤ ∑ w, p w * Real.log (euclNorm (coAction (D x w) q))) ↔
    (∀ x v, euclNorm v = 1 → β ≤ ∑ w, p w * Real.log (euclNorm (D x w v))) := by
  have hn : ∀ x w, (D x w).det ≠ 0 :=
    fun x w => abs_ne_zero.mp (by rw [hD x w]; exact one_ne_zero)
  simpa [hD] using weighted_surface_criterion D p hn β

/-! ## DeWitt's conservative pairs -/

/-- For a conservative word the log-norm summands agree, word by word. -/
theorem word_norm (F : ConservativePair) (w : List Bool) (x v : R2) :
    euclNorm (coAction (fderiv ℝ (wordMap F w) x) (turn v)) =
      euclNorm (fderiv ℝ (wordMap F w) x v) := by
  rw [norm_coAction_turn, abs_det_fderiv_wordMap, inv_one, one_mul]

/-- A single positive lower bound on the expected log growth per step,
uniform over the base point and unit covector, for two equally likely maps. -/
def CoExpandingOnAverage (F : ConservativePair) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ χ : ℝ, 0 < χ ∧ ∀ x q : R2, euclNorm q = 1 →
    χ ≤ (1 / (N : ℝ)) * ((1 / (2 : ℝ) ^ N) *
      ∑ w : Fin N → Bool,
        Real.log (euclNorm (coAction (fderiv ℝ (wordMap F (List.ofFn w)) x) q)))

/-- Expansion and coexpansion have the same witnesses `N` and `χ`. -/
theorem coexpansion_iff (F : ConservativePair) :
    CoExpandingOnAverage F ↔ TorusEoA.ExpandingOnAverage F := by
  constructor
  · rintro ⟨N, hN, χ, hχ, h⟩
    refine ⟨N, hN, χ, hχ, fun x v hv => ?_⟩
    simpa only [word_norm] using h x (turn v) ((norm_turn v).trans hv)
  · rintro ⟨N, hN, χ, hχ, h⟩
    refine ⟨N, hN, χ, hχ, fun x q hq => ?_⟩
    obtain ⟨v, rfl⟩ := turn_surjective q
    simpa only [word_norm] using h x v ((norm_turn v).symm.trans hq)

/-- Relative C¹ openness for all of DeWitt's conservative pairs. -/
theorem coexpansion_open (F : ConservativePair) (h : CoExpandingOnAverage F) :
    ∃ δ > 0, ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      CoExpandingOnAverage G := by
  simpa only [coexpansion_iff] using openness F ((coexpansion_iff F).mp h)

end

end EOA.Torus

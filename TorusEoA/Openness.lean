import TorusEoA.LiftMap
import TorusEoA.Planar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Expansion on average is `C¹`-open

The openness half of the main theorem. This is the last sentence of the proof of `lem:exp`
in the torus paper (L413–425): for fixed `N`, the left side of `(eq:av)` is `C¹`-continuous in
the pair, uniformly in the point and the unit vector. No external theorem is used.

The quantitative input is the lower bound `‖D_x W v‖ ≥ 1/K` for unit `v`, which follows from
`|det D_x W| = 1` (area preservation) and a uniform bound on `‖D W‖`. It keeps the logarithms
uniformly continuous.
-/

namespace TorusEoA

/-- A uniform positive radius for finitely many conditions, each stable under shrinking. -/
lemma exists_pos_forall_of_fintype {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (mono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ')
    (h : ∀ i, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i, P i δ := by
  choose d hd hP using h
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  | inr hι =>
    obtain ⟨i₀, -, hmin⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
    exact ⟨d i₀, hd i₀, fun i => mono i (d i) (d i₀) (hd i₀) (hmin i (Finset.mem_univ _)) (hP i)⟩

/-- For a fixed word, `C¹`-small changes of the pair decrease `log ‖D_x W v‖` by at most `χ/2`,
uniformly in `x` and unit `v`. -/
lemma word_log_stable (F : ConservativePair) (w : List Bool) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ > 0, ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ∀ x v : R2, euclNorm v = 1 →
        Real.log (euclNorm (fderiv ℝ (wordMap F w) x v)) - χ / 2 ≤
          Real.log (euclNorm (fderiv ℝ (wordMap G w) x v)) := by
  obtain ⟨C, hC0, hC⟩ := (wordLift F w).exists_bound
  rw [wordLift_toFun] at hC
  set K := Real.sqrt 2 * C + 1 with hKdef
  have hK : 0 < K := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  set η := min (1 / (4 * K)) (χ / (8 * K)) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / (4 * K) := min_le_left _ _
  have hη2 : η ≤ χ / (8 * K) := min_le_right _ _
  obtain ⟨δ, hδ, hnear⟩ := near_word F w η hη0
  refine ⟨δ, hδ, fun G h₁ h₂ x v hv => ?_⟩
  set M := fderiv ℝ (wordMap F w) x with hMdef
  set M' := fderiv ℝ (wordMap G w) x with hM'def
  have hdet : |M.det| = 1 := abs_det_fderiv_wordMap F w x
  have hMC : ‖M‖ ≤ C := hC x
  have he : 0 ≤ euclNorm (M v) := euclNorm_nonneg _
  -- lower bound from area preservation
  have hlow : 1 / K ≤ euclNorm (M v) := by
    have h := abs_det_le_euclNorm_apply_mul M v hv
    rw [hdet] at h
    rw [div_le_iff₀ hK]
    have : euclNorm (M v) * (Real.sqrt 2 * ‖M‖) ≤ euclNorm (M v) * K := by
      apply mul_le_mul_of_nonneg_left _ he
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hMM' : ‖M - M'‖ < η := (hnear G h₁ h₂ x).2
  have hdiff : |euclNorm (M v) - euclNorm (M' v)| ≤ 2 * η := by
    have h := abs_euclNorm_apply_sub_le M M' v hv
    have : Real.sqrt 2 * ‖M - M'‖ ≤ 2 * η := by
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (M - M')]
    linarith
  have hhalf : 1 / (2 * K) = 1 / K - 2 * (1 / (4 * K)) := by field_simp; ring
  have hlow' : 1 / (2 * K) ≤ euclNorm (M' v) := by
    have := (abs_sub_le_iff.mp hdiff).1
    linarith
  have hpos : 0 < 1 / (2 * K) := by positivity
  have hlowF : 1 / (2 * K) ≤ euclNorm (M v) := by linarith
  have hmin : 1 / (2 * K) ≤ min (euclNorm (M v)) (euclNorm (M' v)) := le_min hlowF hlow'
  have hlog := abs_log_sub_log_le (hpos.trans_le hlowF) (hpos.trans_le hlow')
  have hratio : |euclNorm (M v) - euclNorm (M' v)| / min (euclNorm (M v)) (euclNorm (M' v))
      ≤ χ / 2 := by
    rw [div_le_iff₀ (hpos.trans_le hmin)]
    calc |euclNorm (M v) - euclNorm (M' v)| ≤ 2 * η := hdiff
      _ ≤ 2 * (χ / (8 * K)) := by linarith
      _ = χ / 2 * (1 / (2 * K)) := by field_simp; ring
      _ ≤ χ / 2 * min (euclNorm (M v)) (euclNorm (M' v)) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
  have := (abs_sub_le_iff.mp (hlog.trans hratio)).1
  linarith

/-- **Openness.** Expansion on average is a `C¹`-open condition on conservative pairs. -/
theorem expandingOnAverage_C1_open (F : ConservativePair) (hF : ExpandingOnAverage F) :
    ∃ δ > 0, ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ExpandingOnAverage G := by
  obtain ⟨N, hN, χ, hχ, hbound⟩ := hF
  obtain ⟨δ, hδ, hall⟩ := exists_pos_forall_of_fintype
    (fun (w : Fin N → Bool) δ => ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ∀ x v : R2, euclNorm v = 1 →
        Real.log (euclNorm (fderiv ℝ (wordMap F (List.ofFn w)) x v)) - χ / 2 ≤
          Real.log (euclNorm (fderiv ℝ (wordMap G (List.ofFn w)) x v)))
    (fun _ δ δ' _ hle hP G h₁ h₂ => hP G (h₁.mono hle) (h₂.mono hle))
    (fun w => word_log_stable F (List.ofFn w) hχ)
  refine ⟨δ, hδ, fun G h₁ h₂ => ⟨N, hN, χ / 2, by positivity, fun x v hv => ?_⟩⟩
  have hF' := hbound x v hv
  set SF := ∑ w : Fin N → Bool, Real.log (euclNorm (fderiv ℝ (wordMap F (List.ofFn w)) x v))
  set SG := ∑ w : Fin N → Bool, Real.log (euclNorm (fderiv ℝ (wordMap G (List.ofFn w)) x v))
  have hsum : SF - (2 : ℝ) ^ N * (χ / 2) ≤ SG := by
    have h := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hall w G h₁ h₂ x v hv)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hexp : 1 / (N : ℝ) * (1 / (2 : ℝ) ^ N * (SF - (2 : ℝ) ^ N * (χ / 2)))
      = 1 / (N : ℝ) * (1 / (2 : ℝ) ^ N * SF) - 1 / (N : ℝ) * (χ / 2) := by
    field_simp
  have hmono : 1 / (N : ℝ) * (1 / (2 : ℝ) ^ N * (SF - (2 : ℝ) ^ N * (χ / 2)))
      ≤ 1 / (N : ℝ) * (1 / (2 : ℝ) ^ N * SG) := by
    gcongr
  have hNinv : 1 / (N : ℝ) * (χ / 2) ≤ χ / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]
    nlinarith
  linarith

end TorusEoA

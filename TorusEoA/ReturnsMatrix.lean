import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic matrix estimates for `prop:returns`

Torus paper L1096–1175. All norms on `Matrix (Fin 2) (Fin 2) ℝ` are Frobenius norms
(`open scoped Matrix.Norms.Frobenius`).
* `trace_decomp_of_det_one`, `scalar_eq_sqrt_of_det_one`, `sqrt_one_sub_det_lipschitz`:
  (eq:trace), L1113–1121.
* `pivot_box_diam`: pivot boxes have small diameter, L1100–1107 (all four pivots).
* `step_matrix_bound`, `step_matrix_decomp`: the step matrix, L1155–1160.
-/

open scoped Matrix.Norms.Frobenius

namespace TorusEoA

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

lemma frobenius_sq_fin_two (P : M₂) :
    ‖P‖ ^ 2 = P 0 0 ^ 2 + P 0 1 ^ 2 + P 1 0 ^ 2 + P 1 1 ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]
  ring

lemma abs_apply_le_frobenius (P : M₂) (i j : Fin 2) : |P i j| ≤ ‖P‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm P i j

lemma abs_det_le_half_frobenius_sq (P : M₂) : |P.det| ≤ ‖P‖ ^ 2 / 2 := by
  rw [frobenius_sq_fin_two, Matrix.det_fin_two]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (P 0 0 + P 1 1), sq_nonneg (P 0 1 - P 1 0)]
  · nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1 + P 1 0)]

lemma abs_det_sub_le_frobenius {P P' : M₂} {ρ : ℝ} (hP : ‖P‖ ≤ ρ) (hP' : ‖P'‖ ≤ ρ) :
    |P'.det - P.det| ≤ 4 * ρ * ‖P' - P‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hP
  set N := ‖P' - P‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hd : ∀ i j, |P' i j - P i j| ≤ N := fun i j => by
    simpa using abs_apply_le_frobenius (P' - P) i j
  have he : ∀ i j, |P i j| ≤ ρ := fun i j => (abs_apply_le_frobenius P i j).trans hP
  have he' : ∀ i j, |P' i j| ≤ ρ := fun i j => (abs_apply_le_frobenius P' i j).trans hP'
  have key : P'.det - P.det =
      ((P' 0 0 - P 0 0) * P' 1 1 + P 0 0 * (P' 1 1 - P 1 1))
        - ((P' 0 1 - P 0 1) * P' 1 0 + P 0 1 * (P' 1 0 - P 1 0)) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; ring
  rw [key]
  calc _ ≤ |P' 0 0 - P 0 0| * |P' 1 1| + |P 0 0| * |P' 1 1 - P 1 1|
          + (|P' 0 1 - P 0 1| * |P' 1 0| + |P 0 1| * |P' 1 0 - P 1 0|) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ N * ρ + ρ * N + (N * ρ + ρ * N) := by
        gcongr <;> first | exact hd _ _ | exact he _ _ | exact he' _ _
    _ = 4 * ρ * N := by ring

lemma det_smul_one_add_of_trace_zero (a : ℝ) {Q : M₂} (hQ : Q.trace = 0) :
    (a • (1 : M₂) + Q).det = a ^ 2 + Q.det := by
  rw [Matrix.trace_fin_two] at hQ
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  linear_combination a * hQ

/-- **(eq:trace), decomposition.** A determinant-one matrix is `a I + Q` with `a = tr H / 2`,
`Q` trace-zero, and `1 = a² + det Q`. -/
theorem trace_decomp_of_det_one {H : M₂} (hH : H.det = 1) :
    (H - (H.trace / 2) • (1 : M₂)).trace = 0 ∧
      H = (H.trace / 2) • (1 : M₂) + (H - (H.trace / 2) • (1 : M₂)) ∧
      1 = (H.trace / 2) ^ 2 + (H - (H.trace / 2) • (1 : M₂)).det := by
  have htr : (H - (H.trace / 2) • (1 : M₂)).trace = 0 := by
    simp [Matrix.trace_sub, Matrix.trace_smul]
  refine ⟨htr, by abel, ?_⟩
  rw [← det_smul_one_add_of_trace_zero _ htr, add_sub_cancel, hH]

/-- On the branch near `1` (positive scalar part), `a = √(1 - det Q)`. -/
theorem scalar_eq_sqrt_of_det_one {a : ℝ} {Q : M₂} (hQ : Q.trace = 0)
    (hdet : (a • (1 : M₂) + Q).det = 1) (ha : 0 < a) : a = √(1 - Q.det) := by
  rw [det_smul_one_add_of_trace_zero a hQ] at hdet
  rw [show 1 - Q.det = a ^ 2 by linarith, Real.sqrt_sq ha.le]

/-- **(eq:trace).** The map `Q ↦ √(1 - det Q)` is `4ρ`-Lipschitz (Frobenius norm) on the ball of
radius `ρ ≤ 1`. (Trace-zero is not needed.) -/
theorem sqrt_one_sub_det_lipschitz {Q Q' : M₂} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hQ : ‖Q‖ ≤ ρ) (hQ' : ‖Q'‖ ≤ ρ) :
    |√(1 - Q'.det) - √(1 - Q.det)| ≤ 4 * ρ * ‖Q' - Q‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hQ
  have hsq : ‖Q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Q]
  have hsq' : ‖Q'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Q']
  have hdQ := abs_det_le_half_frobenius_sq Q
  have hdQ' := abs_det_le_half_frobenius_sq Q'
  have hx : 1 / 2 ≤ 1 - Q.det := by
    have := (abs_le.mp hdQ).2; linarith
  have hx' : 1 / 2 ≤ 1 - Q'.det := by
    have := (abs_le.mp hdQ').2; linarith
  set s := √(1 - Q.det) with hs
  set s' := √(1 - Q'.det) with hs'
  have hs2 : s ^ 2 = 1 - Q.det := Real.sq_sqrt (by linarith)
  have hs2' : s' ^ 2 = 1 - Q'.det := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs0' : 0 ≤ s' := Real.sqrt_nonneg _
  have hshalf : 1 / 2 ≤ s := by nlinarith
  have hshalf' : 1 / 2 ≤ s' := by nlinarith
  have hprod : |s' - s| * (s' + s) = |Q'.det - Q.det| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ s' + s), ← abs_mul]
    rw [show (s' - s) * (s' + s) = s' ^ 2 - s ^ 2 by ring, hs2, hs2', abs_sub_comm]
    congr 1; ring
  have hdet := abs_det_sub_le_frobenius hQ hQ'
  nlinarith [abs_nonneg (s' - s)]

/-- Scalar core of the pivot elimination: if `p s = δ + q r` and `p' s' = δ + q' r'`, the pivot
products satisfy `|p| |p'| ≥ 1/2`, and the retained entries differ by at most `w`, then the
eliminated entries differ by at most `2 (1 + 3M²) w`. -/
lemma pivot_core_bound {p q r s p' q' r' s' δ M w : ℝ}
    (h : p * s = δ + q * r) (h' : p' * s' = δ + q' * r') (hδ : |δ| ≤ 1)
    (hpp : 1 / 2 ≤ |p| * |p'|) (hpM : |p| ≤ M) (hqM : |q| ≤ M) (hrM : |r| ≤ M)
    (hq'M : |q'| ≤ M) (hp : |p - p'| ≤ w) (hq : |q - q'| ≤ w) (hr : |r - r'| ≤ w) :
    |s - s'| ≤ 2 * (1 + 3 * M ^ 2) * w := by
  have hw0 : 0 ≤ w := (abs_nonneg _).trans hp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hpM
  have key : p * p' * (s - s') =
      δ * (p' - p) + (p' - p) * q * r + p * ((q - q') * r + q' * (r - r')) := by
    linear_combination p' * h - p * h'
  have hp' : |p' - p| ≤ w := by rwa [abs_sub_comm]
  have hbound : |p| * |p'| * |s - s'| ≤ w * (1 + 3 * M ^ 2) := by
    rw [← abs_mul, ← abs_mul, key]
    calc _ ≤ |δ| * |p' - p| + |p' - p| * |q| * |r| + |p| * (|q - q'| * |r| + |q'| * |r - r'|) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul, abs_mul, abs_mul]
          · rw [abs_mul]
            gcongr
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * w + w * M * M + M * (w * M + M * w) := by gcongr
      _ = w * (1 + 3 * M ^ 2) := by ring
  have hss := abs_nonneg (s - s')
  nlinarith

/-- **Pivot boxes have small diameter (L1100–1107).** Let `D, D'` have equal determinant of
modulus at most `1`, entries bounded by `M`, and a common pivot position `(i, j)` where both
entries have modulus at least `1/√2`. If the three retained entries (row `i` or column `j`)
differ by at most `w`, then all four entries differ by at most `2 (1 + 3M²) w`.
(The same-sign condition of the paper is not needed for this estimate.) -/
theorem pivot_box_diam {D D' : M₂} {M w : ℝ} (i j : Fin 2)
    (hdet : D.det = D'.det) (hdet1 : |D.det| ≤ 1)
    (hpiv : 1 / √2 ≤ |D i j|) (hpiv' : 1 / √2 ≤ |D' i j|)
    (hM : ∀ k l, |D k l| ≤ M) (hM' : ∀ k l, |D' k l| ≤ M)
    (hret : ∀ k l, (k = i ∨ l = j) → |D k l - D' k l| ≤ w) :
    ∀ k l, |D k l - D' k l| ≤ 2 * (1 + 3 * M ^ 2) * w := by
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hret i j (Or.inl rfl))
  have hwle : w ≤ 2 * (1 + 3 * M ^ 2) * w := by nlinarith [sq_nonneg M]
  have hpp : 1 / 2 ≤ |D i j| * |D' i j| := by
    have h2 : (1 / √2) * (1 / √2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [← h2]
    exact mul_le_mul hpiv hpiv' (by positivity) (abs_nonneg _)
  have hd := Matrix.det_fin_two D
  have hd' := Matrix.det_fin_two D'
  have hdn : |-D.det| ≤ 1 := by rwa [abs_neg]
  intro k l
  by_cases hkl : k = i ∨ l = j
  · exact (hret k l hkl).trans hwle
  push Not at hkl
  obtain ⟨hk, hl⟩ := hkl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp at hk hl ⊢
  · exact pivot_core_bound (p := D 0 0) (q := D 0 1) (r := D 1 0) (p' := D' 0 0) (q' := D' 0 1)
      (r' := D' 1 0) (δ := D.det) (by rw [hd]; ring) (by rw [hdet, hd']; ring) hdet1
      (by simpa using hpp) (hM 0 0) (hM 0 1) (hM 1 0) (hM' 0 1) (by simpa using hret 0 0)
      (by simpa using hret 0 1) (by simpa using hret 1 0)
  · exact pivot_core_bound (p := D 0 1) (q := D 0 0) (r := D 1 1) (p' := D' 0 1) (q' := D' 0 0)
      (r' := D' 1 1) (δ := -D.det) (by rw [hd]; ring) (by rw [hdet, hd']; ring) hdn
      (by simpa using hpp) (hM 0 1) (hM 0 0) (hM 1 1) (hM' 0 0) (by simpa using hret 0 1)
      (by simpa using hret 0 0) (by simpa using hret 1 1)
  · exact pivot_core_bound (p := D 1 0) (q := D 0 0) (r := D 1 1) (p' := D' 1 0) (q' := D' 0 0)
      (r' := D' 1 1) (δ := -D.det) (by rw [hd]; ring) (by rw [hdet, hd']; ring) hdn
      (by simpa using hpp) (hM 1 0) (hM 0 0) (hM 1 1) (hM' 0 0) (by simpa using hret 1 0)
      (by simpa using hret 0 0) (by simpa using hret 1 1)
  · exact pivot_core_bound (p := D 1 1) (q := D 0 1) (r := D 1 0) (p' := D' 1 1) (q' := D' 0 1)
      (r' := D' 1 0) (δ := D.det) (by rw [hd]; ring) (by rw [hdet, hd']; ring) hdet1
      (by simpa using hpp) (hM 1 1) (hM 0 1) (hM 1 0) (hM' 0 1) (by simpa using hret 1 1)
      (by simpa using hret 0 1) (by simpa using hret 1 0)

/-- `(a I + Q)(a I - Q)`-type identity: for trace-zero `Q` and `det (a I + Q) = 1`,
`(a I - Q)(a I + Q) = I`. -/
lemma smul_one_sub_mul_smul_one_add {a : ℝ} {Q : M₂} (hQ : Q.trace = 0)
    (hdet : (a • (1 : M₂) + Q).det = 1) : (a • (1 : M₂) - Q) * (a • (1 : M₂) + Q) = 1 := by
  rw [det_smul_one_add_of_trace_zero a hQ, Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at hQ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdet - Q 0 0 * hQ
  · linear_combination -Q 0 1 * hQ
  · linear_combination -Q 1 0 * hQ
  · linear_combination hdet - Q 1 1 * hQ

/-- For trace-zero `Q` and `det (a I + Q) = 1`, `(a I + Q)⁻¹ = a I - Q`. -/
theorem inv_smul_one_add_of_trace_zero {a : ℝ} {Q : M₂} (hQ : Q.trace = 0)
    (hdet : (a • (1 : M₂) + Q).det = 1) : (a • (1 : M₂) + Q)⁻¹ = a • (1 : M₂) - Q :=
  Matrix.inv_eq_left_inv (smul_one_sub_mul_smul_one_add hQ hdet)

lemma frobenius_one_fin_two : ‖(1 : M₂)‖ ≤ 3 / 2 := by
  have h := frobenius_sq_fin_two (1 : M₂)
  simp at h
  nlinarith [norm_nonneg (1 : M₂)]

/-- **The step matrix (L1155–1160).** Let `H_α = a_α I + Q_α`, `H_β = a_β I + Q_β` have
determinant one, with `Q_α, Q_β` trace-zero of Frobenius norm at most `ρ ≤ 1`, positive scalar
parts (the branch near the identity), and `Q_β - Q_α = t A` with `t ≥ 0`, `‖A‖ = 1`. Then
`H_α⁻¹ H_β - I = t A + E` with `‖E‖ ≤ 14 ρ t`. -/
theorem step_matrix_bound {aα aβ t ρ : ℝ} {Qα Qβ A : M₂}
    (hQα : Qα.trace = 0) (hQβ : Qβ.trace = 0)
    (hdetα : (aα • (1 : M₂) + Qα).det = 1) (hdetβ : (aβ • (1 : M₂) + Qβ).det = 1)
    (haα : 0 < aα) (haβ : 0 < aβ) (hρ : ρ ≤ 1) (hQαρ : ‖Qα‖ ≤ ρ) (hQβρ : ‖Qβ‖ ≤ ρ)
    (hstep : Qβ - Qα = t • A) (ht : 0 ≤ t) (hA : ‖A‖ = 1) :
    ‖(aα • (1 : M₂) + Qα)⁻¹ * (aβ • (1 : M₂) + Qβ) - 1 - t • A‖ ≤ 14 * ρ * t := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hQαρ
  -- scalar parts
  have hsα := scalar_eq_sqrt_of_det_one hQα hdetα haα
  have hsβ := scalar_eq_sqrt_of_det_one hQβ hdetβ haβ
  have htA : ‖t • A‖ = t := by rw [norm_smul, hA, Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
  have hab : |aβ - aα| ≤ 4 * ρ * t := by
    have := sqrt_one_sub_det_lipschitz hρ hQαρ hQβρ
    rwa [← hsα, ← hsβ, hstep, htA] at this
  have hsqα : aα ^ 2 = 1 - Qα.det := by
    rw [det_smul_one_add_of_trace_zero aα hQα] at hdetα; linarith
  have hdQ := abs_det_le_half_frobenius_sq Qα
  have hρsq : ‖Qα‖ ^ 2 ≤ ρ := by nlinarith [norm_nonneg Qα]
  have hdQρ : |Qα.det| ≤ ρ / 2 := hdQ.trans (by linarith)
  have ha1 : |aα - 1| ≤ ρ / 2 := by
    have h1 : |aα - 1| * (aα + 1) = |Qα.det| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ aα + 1), ← abs_mul,
        show (aα - 1) * (aα + 1) = aα ^ 2 - 1 by ring, hsqα]
      rw [show 1 - Qα.det - 1 = -Qα.det by ring, abs_neg]
    nlinarith [abs_nonneg (aα - 1)]
  have haα_le : aα ≤ 5 / 4 := by
    have := (abs_le.mp hdQρ).1
    nlinarith
  have hinvnorm : ‖aα • (1 : M₂) - Qα‖ ≤ 3 := by
    calc _ ≤ ‖aα • (1 : M₂)‖ + ‖Qα‖ := norm_sub_le _ _
      _ = aα * ‖(1 : M₂)‖ + ‖Qα‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos haα]
      _ ≤ 5 / 4 * (3 / 2) + 1 := by
          gcongr
          · exact frobenius_one_fin_two
          · linarith
      _ ≤ 3 := by norm_num
  -- the algebraic identity
  have hQβ' : Qβ = Qα + t • A := by rw [← hstep]; abel
  have hP := smul_one_sub_mul_smul_one_add hQα hdetα
  have hid : (aα • (1 : M₂) + Qα)⁻¹ * (aβ • (1 : M₂) + Qβ) - 1 - t • A =
      ((aα - 1) * t) • A - t • (Qα * A) + (aβ - aα) • (aα • (1 : M₂) - Qα) := by
    rw [inv_smul_one_add_of_trace_zero hQα hdetα, hQβ']
    ext i j
    have hij := congrFun (congrFun hP i) j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢ <;> linear_combination hij
  rw [hid]
  calc _ ≤ ‖((aα - 1) * t) • A - t • (Qα * A)‖ + ‖(aβ - aα) • (aα • (1 : M₂) - Qα)‖ :=
        norm_add_le _ _
    _ ≤ ‖((aα - 1) * t) • A‖ + ‖t • (Qα * A)‖ + ‖(aβ - aα) • (aα • (1 : M₂) - Qα)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (ρ / 2 * t) * 1 + t * (ρ * 1) + (4 * ρ * t) * 3 := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, hA]
        gcongr
        exact (Matrix.frobenius_norm_mul Qα A).trans (by rw [hA]; gcongr)
    _ = 13.5 * ρ * t := by ring
    _ ≤ 14 * ρ * t := by gcongr; norm_num

/-- Existential form of `step_matrix_bound`: `H_α⁻¹ H_β - I = t A + E` with `‖E‖ ≤ 14 ρ t`. -/
theorem step_matrix_decomp {aα aβ t ρ : ℝ} {Qα Qβ A : M₂}
    (hQα : Qα.trace = 0) (hQβ : Qβ.trace = 0)
    (hdetα : (aα • (1 : M₂) + Qα).det = 1) (hdetβ : (aβ • (1 : M₂) + Qβ).det = 1)
    (haα : 0 < aα) (haβ : 0 < aβ) (hρ : ρ ≤ 1) (hQαρ : ‖Qα‖ ≤ ρ) (hQβρ : ‖Qβ‖ ≤ ρ)
    (hstep : Qβ - Qα = t • A) (ht : 0 ≤ t) (hA : ‖A‖ = 1) :
    ∃ E : M₂, (aα • (1 : M₂) + Qα)⁻¹ * (aβ • (1 : M₂) + Qβ) - 1 = t • A + E ∧
      ‖E‖ ≤ 14 * ρ * t :=
  ⟨_, by abel, step_matrix_bound hQα hQβ hdetα hdetβ haα haβ hρ hQαρ hQβρ hstep ht hA⟩

end TorusEoA

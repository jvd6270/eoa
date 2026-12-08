import TorusEoA.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Elementary plane lemmas

Comparison of the Euclidean length `euclNorm` with Mathlib's sup norm on `R2`,
a determinant bound for `2 × 2` linear maps, and an elementary logarithm estimate.
-/

namespace TorusEoA

lemma euclNorm_nonneg (v : R2) : 0 ≤ euclNorm v := Real.sqrt_nonneg _

lemma euclNorm_sq (v : R2) : euclNorm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Cauchy–Schwarz for the Euclidean inner product on the plane. -/
lemma inner_le_euclNorm_mul (u v : R2) : u 0 * v 0 + u 1 * v 1 ≤ euclNorm u * euclNorm v := by
  have h : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
    rw [mul_pow, euclNorm_sq, euclNorm_sq]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  exact (abs_le_of_sq_le_sq' h (mul_nonneg (euclNorm_nonneg u) (euclNorm_nonneg v))).2

/-- The Lagrange identity bound `|a₀b₁ − a₁b₀| ≤ |a| |b|`. -/
lemma abs_cross_le_euclNorm_mul (a b : R2) :
    |a 0 * b 1 - a 1 * b 0| ≤ euclNorm a * euclNorm b := by
  have h : (a 0 * b 1 - a 1 * b 0) ^ 2 ≤ (euclNorm a * euclNorm b) ^ 2 := by
    rw [mul_pow, euclNorm_sq, euclNorm_sq]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1)]
  exact abs_le_of_sq_le_sq h (mul_nonneg (euclNorm_nonneg a) (euclNorm_nonneg b))

lemma euclNorm_add_le (u v : R2) : euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [euclNorm, Real.sqrt_le_left (add_nonneg (euclNorm_nonneg u) (euclNorm_nonneg v))]
  have h := inner_le_euclNorm_mul u v
  have hu := euclNorm_sq u
  have hv := euclNorm_sq v
  simp only [Pi.add_apply]
  nlinarith

lemma euclNorm_neg (v : R2) : euclNorm (-v) = euclNorm v := by
  simp [euclNorm]

lemma norm_le_euclNorm (v : R2) : ‖v‖ ≤ euclNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs, euclNorm]
  apply Real.abs_le_sqrt
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    nlinarith [sq_nonneg (v 1)]
  · simp only [Fin.mk_one, Fin.isValue]
    nlinarith [sq_nonneg (v 0)]

lemma sq_apply_le_sq_norm (v : R2) (i : Fin 2) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
  have h : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v i
  exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

lemma euclNorm_le_sqrt_two_mul_norm (v : R2) : euclNorm v ≤ Real.sqrt 2 * ‖v‖ := by
  rw [euclNorm, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v)), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_apply_le_sq_norm v 0, sq_apply_le_sq_norm v 1]

/-- For unit `v`, `|det M| ≤ |Mv| · √2 ‖M‖`. Proof idea: put `u = ![-v 1, v 0]`, a unit
vector; the 2×2 identity `(Mv)₀(Mu)₁ − (Mv)₁(Mu)₀ = det M · (v₀u₁ − v₁u₀) = det M`
(via `LinearMap.toMatrix'`, `LinearMap.toMatrix'_mulVec`, `LinearMap.det_toMatrix'`,
`Matrix.det_fin_two`), then `|a₀b₁ − a₁b₀| ≤ euclNorm a · euclNorm b` (Lagrange identity),
and `euclNorm (M u) ≤ √2 ‖M u‖ ≤ √2 ‖M‖ ‖u‖ ≤ √2 ‖M‖`. -/
lemma abs_det_le_euclNorm_apply_mul (M : R2 →L[ℝ] R2) (v : R2) (hv : euclNorm v = 1) :
    |M.det| ≤ euclNorm (M v) * (Real.sqrt 2 * ‖M‖) := by
  set A := LinearMap.toMatrix' (M : R2 →ₗ[ℝ] R2) with hA
  have hM : ∀ (w : R2) (i : Fin 2), M w i = A i 0 * w 0 + A i 1 * w 1 := by
    intro w i
    change (M : R2 →ₗ[ℝ] R2) w i = _
    rw [← LinearMap.toMatrix'_mulVec]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA]
  have hdet : M.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    change LinearMap.det (M : R2 →ₗ[ℝ] R2) = _
    rw [← LinearMap.det_toMatrix', ← hA, Matrix.det_fin_two]
  set u : R2 := ![-v 1, v 0] with hu
  have hu0 : u 0 = -v 1 := by simp [hu]
  have hu1 : u 1 = v 0 := by simp [hu]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← euclNorm_sq, hv]; norm_num
  have hcross : M v 0 * M u 1 - M v 1 * M u 0 = M.det := by
    rw [hM v 0, hM v 1, hM u 0, hM u 1, hu0, hu1, hdet]
    linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hv2
  have heu : euclNorm u = 1 := by
    rw [← hv, euclNorm, euclNorm, hu0, hu1]
    ring_nf
  have hnu : ‖u‖ ≤ 1 := heu ▸ norm_le_euclNorm u
  have hMu : euclNorm (M u) ≤ Real.sqrt 2 * ‖M‖ := by
    calc euclNorm (M u) ≤ Real.sqrt 2 * ‖M u‖ := euclNorm_le_sqrt_two_mul_norm _
      _ ≤ Real.sqrt 2 * (‖M‖ * ‖u‖) := by
          gcongr
          exact M.le_opNorm u
      _ ≤ Real.sqrt 2 * (‖M‖ * 1) := by gcongr
      _ = Real.sqrt 2 * ‖M‖ := by rw [mul_one]
  rw [← hcross]
  calc |M v 0 * M u 1 - M v 1 * M u 0| ≤ euclNorm (M v) * euclNorm (M u) :=
        abs_cross_le_euclNorm_mul _ _
    _ ≤ euclNorm (M v) * (Real.sqrt 2 * ‖M‖) := by
        gcongr
        exact euclNorm_nonneg _

lemma abs_euclNorm_sub_le (a b : R2) : |euclNorm a - euclNorm b| ≤ euclNorm (a - b) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := euclNorm_add_le (a - b) b
    rw [sub_add_cancel] at h
    linarith
  · have h := euclNorm_add_le (b - a) a
    rw [sub_add_cancel, ← neg_sub, euclNorm_neg] at h
    linarith

lemma abs_euclNorm_apply_sub_le (M M' : R2 →L[ℝ] R2) (v : R2) (hv : euclNorm v = 1) :
    |euclNorm (M v) - euclNorm (M' v)| ≤ Real.sqrt 2 * ‖M - M'‖ := by
  have hnv : ‖v‖ ≤ 1 := hv ▸ norm_le_euclNorm v
  calc |euclNorm (M v) - euclNorm (M' v)| ≤ euclNorm (M v - M' v) := abs_euclNorm_sub_le _ _
    _ ≤ Real.sqrt 2 * ‖M v - M' v‖ := euclNorm_le_sqrt_two_mul_norm _
    _ = Real.sqrt 2 * ‖(M - M') v‖ := rfl
    _ ≤ Real.sqrt 2 * (‖M - M'‖ * ‖v‖) := by
        gcongr
        exact (M - M').le_opNorm v
    _ ≤ Real.sqrt 2 * (‖M - M'‖ * 1) := by gcongr
    _ = Real.sqrt 2 * ‖M - M'‖ := by rw [mul_one]

/-- One half of `abs_log_sub_log_le`: `log a − log b ≤ (a − b)/b`, then enlarge. -/
lemma log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ |a - b| / min a b := by
  have h1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha.ne' hb.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rwa [div_sub_one hb.ne'] at h
  have hmin : 0 < min a b := lt_min ha hb
  calc Real.log a - Real.log b ≤ (a - b) / b := h1
    _ ≤ |a - b| / b := by gcongr; exact le_abs_self _
    _ ≤ |a - b| / min a b := by
        gcongr
        exact min_le_right a b

lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rw [abs_sub_le_iff]
  refine ⟨log_sub_log_le ha hb, ?_⟩
  have h := log_sub_log_le hb ha
  rwa [abs_sub_comm, min_comm] at h

end TorusEoA

/-!
## Proved lemmas (no `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`)

Requested statements:
* `TorusEoA.euclNorm_nonneg`
* `TorusEoA.euclNorm_add_le`
* `TorusEoA.norm_le_euclNorm`
* `TorusEoA.euclNorm_le_sqrt_two_mul_norm`
* `TorusEoA.abs_det_le_euclNorm_apply_mul`
* `TorusEoA.abs_euclNorm_apply_sub_le`
* `TorusEoA.abs_log_sub_log_le`

Helpers:
* `TorusEoA.euclNorm_sq`, `TorusEoA.inner_le_euclNorm_mul`,
  `TorusEoA.abs_cross_le_euclNorm_mul`, `TorusEoA.euclNorm_neg`,
  `TorusEoA.sq_apply_le_sq_norm`, `TorusEoA.abs_euclNorm_sub_le`,
  `TorusEoA.log_sub_log_le`
-/

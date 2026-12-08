import TorusEoA.Bundle

/-!
# The deterministic vector dichotomy in dimension two

Torus paper L300–309. For a sequence of plane maps `A n` with `|det A n| = 1` and `‖A n‖ ≤ L`,
whose products `M l = A (l-1) ∘ ⋯ ∘ A 0` have norm growth rate `λ`, every nonzero vector grows
at rate `λ`, or at rate at most `-λ`.

The proof avoids singular value decompositions. For each `l` we pick a Euclidean unit vector
`w l` with `|M l (w l)| · ‖M l‖ ≤ 4` (a normalised column of the adjugate). The determinant
identity `cross (M u) (M w) = det M · cross u w` gives `|M l u| ≥ ‖M l‖ |cross u (w l)| / 4`,
and consecutive vectors satisfy `|cross (w l) (w (l+1))| ≲ 1/(‖M l‖ ‖M (l+1)‖)`. Hence
`b l = |cross v (w l)|` converges geometrically fast (when `λ > 0`). A positive limit gives
rate `λ`; a zero limit gives rate `-λ`.
-/

open Filter Topology

namespace TorusEoA

/-- Products `M l = A (l-1) ∘ ⋯ ∘ A 0`. -/
noncomputable def prodMap (A : ℕ → (R2 →L[ℝ] R2)) : ℕ → (R2 →L[ℝ] R2)
  | 0 => ContinuousLinearMap.id ℝ R2
  | l + 1 => (A l).comp (prodMap A l)

/-- The `2 × 2` determinant of two plane vectors. -/
def cross (u w : R2) : ℝ := u 0 * w 1 - u 1 * w 0

/-- Matrix form of a linear map of the plane. -/
lemma exists_matrix (M : R2 →L[ℝ] R2) : ∃ p q r s : ℝ,
    (∀ w : R2, M w 0 = p * w 0 + q * w 1 ∧ M w 1 = r * w 0 + s * w 1) ∧
      M.det = p * s - q * r := by
  set A := LinearMap.toMatrix' (M : R2 →ₗ[ℝ] R2) with hA
  have hM : ∀ (w : R2) (i : Fin 2), M w i = A i 0 * w 0 + A i 1 * w 1 := by
    intro w i
    change (M : R2 →ₗ[ℝ] R2) w i = _
    rw [← LinearMap.toMatrix'_mulVec]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA]
  have hdet : M.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    change LinearMap.det (M : R2 →ₗ[ℝ] R2) = _
    rw [← LinearMap.det_toMatrix', ← hA, Matrix.det_fin_two]
  exact ⟨A 0 0, A 0 1, A 1 0, A 1 1, fun w => ⟨hM w 0, hM w 1⟩, hdet⟩

/-- `cross (M u) (M w) = det M · cross u w`. -/
lemma cross_map (M : R2 →L[ℝ] R2) (u w : R2) : cross (M u) (M w) = M.det * cross u w := by
  obtain ⟨p, q, r, s, hM, hdet⟩ := exists_matrix M
  rw [cross, cross, (hM u).1, (hM u).2, (hM w).1, (hM w).2, hdet]
  ring

lemma abs_det_mul_abs_cross_le (M : R2 →L[ℝ] R2) (u w : R2) :
    |M.det| * |cross u w| ≤ euclNorm (M u) * euclNorm (M w) := by
  rw [← abs_mul, ← cross_map]
  exact abs_cross_le_euclNorm_mul _ _

lemma abs_apply_le_euclNorm (v : R2) (i : Fin 2) : |v i| ≤ euclNorm v := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v i).trans (norm_le_euclNorm v)

lemma euclNorm_apply_le (M : R2 →L[ℝ] R2) (x : R2) :
    euclNorm (M x) ≤ Real.sqrt 2 * ‖M‖ * euclNorm x := by
  calc euclNorm (M x) ≤ Real.sqrt 2 * ‖M x‖ := euclNorm_le_sqrt_two_mul_norm _
    _ ≤ Real.sqrt 2 * (‖M‖ * ‖x‖) := by gcongr; exact M.le_opNorm x
    _ ≤ Real.sqrt 2 * (‖M‖ * euclNorm x) := by gcongr; exact norm_le_euclNorm x
    _ = Real.sqrt 2 * ‖M‖ * euclNorm x := by ring

lemma euclNorm_le_apply (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) (x : R2) :
    euclNorm x ≤ euclNorm (M x) * (Real.sqrt 2 * ‖M‖) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [euclNorm]
  have hx' := euclNorm_pos hx
  have hu : euclNorm ((euclNorm x)⁻¹ • x) = 1 := by
    rw [euclNorm_smul, abs_of_pos (inv_pos.2 hx'), inv_mul_cancel₀ hx'.ne']
  have h := abs_det_le_euclNorm_apply_mul M _ hu
  rw [hM, map_smul, euclNorm_smul, abs_of_pos (inv_pos.2 hx')] at h
  have h2 : euclNorm x * 1 ≤ euclNorm x * ((euclNorm x)⁻¹ * euclNorm (M x) *
      (Real.sqrt 2 * ‖M‖)) := by gcongr
  rw [mul_one] at h2
  calc euclNorm x ≤ _ := h2
    _ = euclNorm (M x) * (Real.sqrt 2 * ‖M‖) := by field_simp

private lemma unit_of_col (M : R2 →L[ℝ] R2) (c : R2) (hc : 0 < euclNorm c)
    (hMc : euclNorm (M c) = 1) (hnorm : ‖M‖ ≤ 4 * euclNorm c) :
    ∃ w : R2, euclNorm w = 1 ∧ euclNorm (M w) * ‖M‖ ≤ 4 := by
  refine ⟨(euclNorm c)⁻¹ • c, ?_, ?_⟩
  · rw [euclNorm_smul, abs_of_pos (inv_pos.2 hc), inv_mul_cancel₀ hc.ne']
  · rw [map_smul, euclNorm_smul, abs_of_pos (inv_pos.2 hc), hMc, mul_one]
    calc (euclNorm c)⁻¹ * ‖M‖ ≤ (euclNorm c)⁻¹ * (4 * euclNorm c) := by gcongr
      _ = 4 := by field_simp

/-- A Euclidean unit vector that is contracted at the reciprocal of the norm. -/
lemma exists_unit_small (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) :
    ∃ w : R2, euclNorm w = 1 ∧ euclNorm (M w) * ‖M‖ ≤ 4 := by
  obtain ⟨p, q, r, s, hMw, hdet⟩ := exists_matrix M
  have hc₀ : euclNorm (M ![s, -r]) = 1 := by
    rw [euclNorm, (hMw _).1, (hMw _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (p * s + q * -r) ^ 2 + (r * s + s * -r) ^ 2 = M.det ^ 2 by rw [hdet]; ring,
      Real.sqrt_sq_eq_abs, hM]
  have hc₁ : euclNorm (M ![-q, p]) = 1 := by
    rw [euclNorm, (hMw _).1, (hMw _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (p * -q + q * p) ^ 2 + (r * -q + s * p) ^ 2 = M.det ^ 2 by rw [hdet]; ring,
      Real.sqrt_sq_eq_abs, hM]
  have hs := abs_apply_le_euclNorm ![s, -r] 0
  have hr := abs_apply_le_euclNorm ![s, -r] 1
  have hq := abs_apply_le_euclNorm ![-q, p] 0
  have hp := abs_apply_le_euclNorm ![-q, p] 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg] at hs hr hq hp
  have hnorm : ‖M‖ ≤ |p| + |q| + |r| + |s| := by
    refine M.opNorm_le_bound (by positivity) fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 1
    rw [Real.norm_eq_abs]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [(hMw x).1]
      calc |p * x 0 + q * x 1| ≤ |p| * |x 0| + |q| * |x 1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |p| * ‖x‖ + |q| * ‖x‖ := by gcongr
        _ ≤ (|p| + |q| + |r| + |s|) * ‖x‖ := by
            nlinarith [abs_nonneg r, abs_nonneg s, norm_nonneg x]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [(hMw x).2]
      calc |r * x 0 + s * x 1| ≤ |r| * |x 0| + |s| * |x 1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |r| * ‖x‖ + |s| * ‖x‖ := by gcongr
        _ ≤ (|p| + |q| + |r| + |s|) * ‖x‖ := by
            nlinarith [abs_nonneg p, abs_nonneg q, norm_nonneg x]
  rcases le_total (euclNorm ![s, -r]) (euclNorm ![-q, p]) with h | h
  · refine unit_of_col M _ ?_ hc₁ (by linarith)
    by_contra hneg
    have h0 : euclNorm ![-q, p] = 0 := le_antisymm (not_lt.1 hneg) (euclNorm_nonneg _)
    have : |M.det| = 0 := by
      rw [hdet]
      have : p = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      have : q = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      simp [*]
    rw [hM] at this; exact one_ne_zero this
  · refine unit_of_col M _ ?_ hc₀ (by linarith)
    by_contra hneg
    have h0 : euclNorm ![s, -r] = 0 := le_antisymm (not_lt.1 hneg) (euclNorm_nonneg _)
    have : |M.det| = 0 := by
      rw [hdet]
      have : r = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      have : s = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      simp [*]
    rw [hM] at this; exact one_ne_zero this

/-- Upper bound through a unit vector `w` and its rotation. -/
lemma euclNorm_apply_le_decomp (M : R2 →L[ℝ] R2) (v w : R2) (hw : euclNorm w = 1) :
    euclNorm (M v) ≤ euclNorm v * euclNorm (M w) + |cross w v| * (Real.sqrt 2 * ‖M‖) := by
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← euclNorm_sq, hw]; norm_num
  have hdec : v = (v 0 * w 0 + v 1 * w 1) • w + cross w v • (![-w 1, w 0] : R2) := by
    funext i
    fin_cases i
    · simp [cross]; linear_combination (-v 0) * hw2
    · simp [cross]; linear_combination (-v 1) * hw2
  have hJ : euclNorm (![-w 1, w 0] : R2) = 1 := by
    rw [← hw, euclNorm, euclNorm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  have hd : |v 0 * w 0 + v 1 * w 1| ≤ euclNorm v := by
    have h1 := inner_le_euclNorm_mul v w
    have h2 := inner_le_euclNorm_mul (-v) w
    rw [euclNorm_neg, hw] at h2
    rw [hw] at h1
    simp only [Pi.neg_apply] at h2
    rw [abs_le]; constructor <;> linarith
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul]
  refine (euclNorm_add_le _ _).trans ?_
  rw [euclNorm_smul, euclNorm_smul]
  have h3 := euclNorm_apply_le M (![-w 1, w 0] : R2)
  rw [hJ, mul_one] at h3
  gcongr
  exact euclNorm_nonneg _

/-- Comparing `|cross v w|` and `|cross v w'|` for unit `w, w'`. -/
lemma abs_abs_cross_sub_le (v w w' : R2) (hw : euclNorm w = 1) (hw' : euclNorm w' = 1) :
    |(|cross v w'| - |cross v w|)| ≤ 2 * euclNorm v * |cross w w'| := by
  have h1 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← euclNorm_sq, hw]; norm_num
  have h2 : w' 0 ^ 2 + w' 1 ^ 2 = 1 := by rw [← euclNorm_sq, hw']; norm_num
  set d := w 0 * w' 0 + w 1 * w' 1 with hd
  set c := cross w w' with hc
  have hlag : d ^ 2 + c ^ 2 = 1 := by
    simp only [hd, hc, cross]
    linear_combination (w' 0 ^ 2 + w' 1 ^ 2) * h1 + h2
  have hd1 : d ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (d - 1)]
  have hd1' : -1 ≤ d := by nlinarith [sq_nonneg c, sq_nonneg (d + 1)]
  rcases le_total 0 d with hd0 | hd0
  · have he : euclNorm (w' - w) ≤ 2 * |c| := by
      rw [euclNorm, Real.sqrt_le_left (by positivity)]
      simp only [Pi.sub_apply]
      nlinarith [sq_abs c]
    calc |(|cross v w'| - |cross v w|)| ≤ |cross v w' - cross v w| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |cross v (w' - w)| := by simp only [cross, Pi.sub_apply]; ring_nf
      _ ≤ euclNorm v * euclNorm (w' - w) := abs_cross_le_euclNorm_mul _ _
      _ ≤ euclNorm v * (2 * |c|) := by gcongr; exact euclNorm_nonneg v
      _ = 2 * euclNorm v * |c| := by ring
  · have he : euclNorm (w' + w) ≤ 2 * |c| := by
      rw [euclNorm, Real.sqrt_le_left (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_abs c]
    calc |(|cross v w'| - |cross v w|)| = |(|cross v w'| - |-cross v w|)| := by
          rw [abs_neg]
      _ ≤ |cross v w' - -cross v w| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |cross v (w' + w)| := by simp only [cross, Pi.add_apply]; ring_nf
      _ ≤ euclNorm v * euclNorm (w' + w) := abs_cross_le_euclNorm_mul _ _
      _ ≤ euclNorm v * (2 * |c|) := by gcongr; exact euclNorm_nonneg v
      _ = 2 * euclNorm v * |c| := by ring

lemma abs_det_prodMap (A : ℕ → (R2 →L[ℝ] R2)) (hdet : ∀ n, |(A n).det| = 1) (l : ℕ) :
    |(prodMap A l).det| = 1 := by
  induction l with
  | zero =>
    change |LinearMap.det (LinearMap.id : R2 →ₗ[ℝ] R2)| = 1
    simp
  | succ l ih =>
    change |LinearMap.det ((A l : R2 →ₗ[ℝ] R2).comp (prodMap A l : R2 →ₗ[ℝ] R2))| = 1
    rw [LinearMap.det_comp, abs_mul]
    change |(A l).det| * |(prodMap A l).det| = 1
    rw [hdet, ih, one_mul]

/-- Exponential bounds from a logarithmic growth rate. -/
lemma exp_bounds_of_rate (a : ℕ → ℝ) (ha : ∀ l, 0 < a l) {lam : ℝ}
    (h : Tendsto (fun l : ℕ => Real.log (a l) / l) atTop (𝓝 lam)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ l ≥ K, Real.exp ((lam - ε) * l) ≤ a l ∧ a l ≤ Real.exp ((lam + ε) * l) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (h.eventually (Ioo_mem_nhds (by linarith : lam - ε < lam) (by linarith : lam < lam + ε)))
  refine ⟨max K 1, fun l hl => ?_⟩
  have hl1 : (0 : ℝ) < l := by
    have : 1 ≤ l := le_of_max_le_right hl
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := hK l (le_of_max_le_left hl)
  rw [lt_div_iff₀ hl1] at h1
  rw [div_lt_iff₀ hl1] at h2
  constructor
  · calc Real.exp ((lam - ε) * l) ≤ Real.exp (Real.log (a l)) := Real.exp_le_exp.2 h1.le
      _ = a l := Real.exp_log (ha l)
  · calc a l = Real.exp (Real.log (a l)) := (Real.exp_log (ha l)).symm
      _ ≤ Real.exp ((lam + ε) * l) := Real.exp_le_exp.2 h2.le

/-- `(c + x l)/l → λ` when `x l / l → λ`. -/
lemma tendsto_const_add_div {x : ℕ → ℝ} {lam : ℝ}
    (h : Tendsto (fun l : ℕ => x l / l) atTop (𝓝 lam)) (c : ℝ) :
    Tendsto (fun l : ℕ => (c + x l) / l) atTop (𝓝 lam) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat c).add h
  rw [zero_add] at this
  refine this.congr fun l => ?_
  rw [add_div]

/-- Geometric decay of the increments of `b` once `a l ≥ exp ((λ - ε) l)` for `l ≥ K`. -/
lemma geom_step {a b : ℕ → ℝ} (ha : ∀ l, 0 < a l) {lam D ε : ℝ}
    (hbdiff : ∀ l, |b (l + 1) - b l| * (a l * a (l + 1)) ≤ D)
    {K : ℕ} (hK : ∀ l ≥ K, Real.exp ((lam - ε) * l) ≤ a l) (hε : ε < lam) (n : ℕ) :
    dist (b (n + K)) (b (n + 1 + K)) ≤ D * Real.exp (-(2 * (lam - ε))) ^ n := by
  set E := Real.exp ((lam - ε) * n) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : E ≤ a (n + K) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (hK (n + K) (by omega))
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h2 : E ≤ a (n + K + 1) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (hK (n + K + 1) (by omega))
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hr : Real.exp (-(2 * (lam - ε))) ^ n = (E * E)⁻¹ := by
    rw [← Real.exp_nat_mul, hE, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hidx : n + 1 + K = n + K + 1 := by omega
  rw [Real.dist_eq, abs_sub_comm, hidx, hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |b (n + K + 1) - b (n + K)| * (E * E)
      ≤ |b (n + K + 1) - b (n + K)| * (a (n + K) * a (n + K + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hE0.le (ha _).le) (abs_nonneg _)
    _ ≤ D := hbdiff (n + K)

/-- A sequence with geometrically decaying increments (after a shift) converges. -/
lemma exists_lim_of_geom {b : ℕ → ℝ} {D r : ℝ} (hr : r < 1) {K : ℕ}
    (h : ∀ n, dist (b (n + K)) (b (n + 1 + K)) ≤ D * r ^ n) :
    ∃ β, Tendsto b atTop (𝓝 β) := by
  have hc : CauchySeq fun n => b (n + K) := cauchySeq_of_le_geometric r D hr h
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨β, (tendsto_add_atTop_iff_nat K).1 hβ⟩

/-- **Vector dichotomy in dimension two** (torus paper L300–309). If the products of
area-preserving plane maps with bounded norms grow at rate `λ`, then every nonzero vector grows
at rate `λ`, or eventually at rate at most `-λ + ε` for every `ε > 0`. -/
theorem vector_dichotomy (A : ℕ → (R2 →L[ℝ] R2)) (L : ℝ) (hA : ∀ n, ‖A n‖ ≤ L)
    (hdet : ∀ n, |(A n).det| = 1) (lam : ℝ)
    (hlam : Filter.Tendsto (fun l : ℕ => Real.log ‖prodMap A l‖ / l) Filter.atTop (nhds lam))
    (v : R2) (hv : v ≠ 0) :
    Filter.Tendsto (fun l : ℕ => Real.log (euclNorm (prodMap A l v)) / l) Filter.atTop (nhds lam) ∨
    ∀ ε > 0, ∀ᶠ l : ℕ in Filter.atTop, Real.log (euclNorm (prodMap A l v)) / l ≤ -lam + ε := by
  have hdM := abs_det_prodMap A hdet
  have hvE : 0 < euclNorm v := euclNorm_pos hv
  have hMv : ∀ l, 0 < euclNorm (prodMap A l v) := fun l =>
    euclNorm_pos (apply_ne_zero_of_abs_det _ (hdM l) hv)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hlow : ∀ l, euclNorm v ≤ euclNorm (prodMap A l v) * (Real.sqrt 2 * ‖prodMap A l‖) :=
    fun l => euclNorm_le_apply _ (hdM l) v
  have hapos : ∀ l, 0 < ‖prodMap A l‖ := by
    intro l
    by_contra h
    have h0 : ‖prodMap A l‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    have := hlow l
    rw [h0, mul_zero, mul_zero] at this
    linarith
  have hup : ∀ l, euclNorm (prodMap A l v) ≤ (Real.sqrt 2 * euclNorm v) * ‖prodMap A l‖ := by
    intro l
    have := euclNorm_apply_le (prodMap A l) v
    linarith [mul_comm (Real.sqrt 2 * euclNorm v) ‖prodMap A l‖,
      mul_assoc (Real.sqrt 2) ‖prodMap A l‖ (euclNorm v),
      mul_assoc (Real.sqrt 2) (euclNorm v) ‖prodMap A l‖, mul_comm ‖prodMap A l‖ (euclNorm v)]
  have hlogup : ∀ l : ℕ, Real.log (euclNorm (prodMap A l v)) / l ≤
      (Real.log (Real.sqrt 2 * euclNorm v) + Real.log ‖prodMap A l‖) / l := by
    intro l
    gcongr
    rw [← Real.log_mul (by positivity) (hapos l).ne']
    exact Real.log_le_log (hMv l) (hup l)
  have hloglow : ∀ l : ℕ, (Real.log (euclNorm v / Real.sqrt 2) + -Real.log ‖prodMap A l‖) / l ≤
      Real.log (euclNorm (prodMap A l v)) / l := by
    intro l
    gcongr
    have hal := hapos l
    rw [← Real.log_inv, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    exact hlow l
  have hTup := tendsto_const_add_div hlam (Real.log (Real.sqrt 2 * euclNorm v))
  have hTlow := tendsto_const_add_div (x := fun l => -Real.log ‖prodMap A l‖) (lam := -lam)
    (hlam.neg.congr fun l => (neg_div _ _).symm) (Real.log (euclNorm v / Real.sqrt 2))
  have hlam0 : 0 ≤ lam := by
    have := le_of_tendsto_of_tendsto' hTlow hTup fun l => (hloglow l).trans (hlogup l)
    linarith
  rcases hlam0.eq_or_lt with h0 | hpos
  · left
    have : -lam = lam := by rw [← h0]; simp
    rw [this] at hTlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTlow hTup hloglow hlogup
  -- The case `λ > 0`.
  choose w hw1 hw2 using fun l => exists_unit_small (prodMap A l) (hdM l)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hA 0)
  have hstep : ∀ l x, euclNorm (prodMap A l x) ≤
      Real.sqrt 2 * L * euclNorm (prodMap A (l + 1) x) := by
    intro l x
    have h := euclNorm_le_apply (A l) (hdet l) (prodMap A l x)
    have hx : prodMap A (l + 1) x = A l (prodMap A l x) := rfl
    rw [hx]
    calc euclNorm (prodMap A l x) ≤ _ := h
      _ ≤ euclNorm (A l (prodMap A l x)) * (Real.sqrt 2 * L) := by
          gcongr
          · exact euclNorm_nonneg _
          · exact hA l
      _ = _ := by ring
  set D := 2 * euclNorm v * (4 * (Real.sqrt 2 * L * 4)) with hD
  have hD0 : 0 ≤ D := by positivity
  set b : ℕ → ℝ := fun l => |cross v (w l)| with hbdef
  have hbdiff : ∀ l, |b (l + 1) - b l| * (‖prodMap A l‖ * ‖prodMap A (l + 1)‖) ≤ D := by
    intro l
    have ha := hapos l
    have ha' := hapos (l + 1)
    have hc := abs_det_mul_abs_cross_le (prodMap A l) (w l) (w (l + 1))
    rw [hdM l, one_mul] at hc
    have h1 := hstep l (w (l + 1))
    have h2 := hw2 l
    have h3 := hw2 (l + 1)
    have hb := abs_abs_cross_sub_le v (w l) (w (l + 1)) (hw1 l) (hw1 (l + 1))
    set X := euclNorm (prodMap A l (w l))
    set Y := euclNorm (prodMap A l (w (l + 1)))
    set Z := euclNorm (prodMap A (l + 1) (w (l + 1)))
    set a := ‖prodMap A l‖
    set a' := ‖prodMap A (l + 1)‖
    have hX : 0 ≤ X := euclNorm_nonneg _
    have hY : 0 ≤ Y := euclNorm_nonneg _
    have e1 : |cross (w l) (w (l + 1))| * (a * a') ≤ (X * a) * (Y * a') := by
      calc |cross (w l) (w (l + 1))| * (a * a') ≤ (X * Y) * (a * a') :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (X * a) * (Y * a') := by ring
    have e2 : Y * a' ≤ Real.sqrt 2 * L * 4 := by
      calc Y * a' ≤ (Real.sqrt 2 * L * Z) * a' := mul_le_mul_of_nonneg_right h1 ha'.le
        _ = Real.sqrt 2 * L * (Z * a') := by ring
        _ ≤ Real.sqrt 2 * L * 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
    have e3 : (X * a) * (Y * a') ≤ 4 * (Real.sqrt 2 * L * 4) :=
      mul_le_mul h2 e2 (by positivity) (by norm_num)
    calc |b (l + 1) - b l| * (a * a') ≤ (2 * euclNorm v * |cross (w l) (w (l + 1))|) * (a * a') :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 2 * euclNorm v * (|cross (w l) (w (l + 1))| * (a * a')) := by ring
      _ ≤ 2 * euclNorm v * (4 * (Real.sqrt 2 * L * 4)) :=
          mul_le_mul_of_nonneg_left (e1.trans e3) (by positivity)
  have hgeo : ∀ ε, 0 < ε → ε < lam → ∃ K : ℕ, (∀ l ≥ K, Real.exp ((lam - ε) * l) ≤
      ‖prodMap A l‖ ∧ ‖prodMap A l‖ ≤ Real.exp ((lam + ε) * l)) ∧
      ∀ n, dist (b (n + K)) (b (n + 1 + K)) ≤ D * Real.exp (-(2 * (lam - ε))) ^ n := by
    intro ε hε hεl
    obtain ⟨K, hK⟩ := exp_bounds_of_rate (fun l => ‖prodMap A l‖) hapos hlam hε
    exact ⟨K, hK, fun n => geom_step hapos hbdiff (fun l hl => (hK l hl).1) hεl n⟩
  obtain ⟨K₀, -, hK₀⟩ := hgeo (lam / 2) (by positivity) (by linarith)
  obtain ⟨β, hβ⟩ := exists_lim_of_geom (Real.exp_lt_one_iff.2 (by linarith)) hK₀
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun l => abs_nonneg _
  have hcrossb : ∀ l, b l * ‖prodMap A l‖ ≤ euclNorm (prodMap A l v) * 4 := by
    intro l
    have hc := abs_det_mul_abs_cross_le (prodMap A l) v (w l)
    rw [hdM l, one_mul] at hc
    have hc' : b l ≤ euclNorm (prodMap A l v) * euclNorm (prodMap A l (w l)) := hc
    calc b l * ‖prodMap A l‖ ≤ (euclNorm (prodMap A l v) * euclNorm (prodMap A l (w l))) *
          ‖prodMap A l‖ := mul_le_mul_of_nonneg_right hc' (hapos l).le
      _ = euclNorm (prodMap A l v) * (euclNorm (prodMap A l (w l)) * ‖prodMap A l‖) := by ring
      _ ≤ euclNorm (prodMap A l v) * 4 := mul_le_mul_of_nonneg_left (hw2 l) (euclNorm_nonneg _)
  rcases hβ0.eq_or_lt with hβz | hβpos
  · -- `β = 0`: rate at most `-λ`.
    right
    intro ε' hε'
    set ε := min (ε' / 4) (lam / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hεl : ε < lam := (min_le_right _ _).trans_lt (by linarith)
    have hε4 : ε ≤ ε' / 4 := min_le_left _ _
    obtain ⟨K, hK, hgK⟩ := hgeo ε hε hεl
    set r := Real.exp (-(2 * (lam - ε))) with hrdef
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have htail : ∀ n, b (n + K) ≤ D * r ^ n / (1 - r) := by
      intro n
      have := dist_le_of_le_geometric_of_tendsto r D hr1 (f := fun n => b (n + K)) hgK
        ((tendsto_add_atTop_iff_nat K).2 hβ) n
      rw [← hβz, Real.dist_eq, sub_zero,
        abs_of_nonneg (show 0 ≤ b (n + K) from abs_nonneg _)] at this
      exact this
    set C₁ := D * Real.exp (2 * (lam - ε) * K) / (1 - r) with hC₁
    have hC₁0 : 0 ≤ C₁ := div_nonneg (by positivity) (by linarith)
    set C₂ := 4 * euclNorm v + Real.sqrt 2 * C₁ with hC₂
    have hC₂0 : 0 < C₂ := by positivity
    have hbound : ∀ l ≥ max K 1, euclNorm (prodMap A l v) ≤
        C₂ * Real.exp (-(lam - 3 * ε) * l) := by
      intro l hl
      have hlK : K ≤ l := le_of_max_le_left hl
      have hx : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      obtain ⟨ha1, ha2⟩ := hK l hlK
      have hal := hapos l
      -- tail bound for `b l`
      have hbl : b l ≤ C₁ * Real.exp (-(2 * (lam - ε)) * l) := by
        have h := htail (l - K)
        rw [Nat.sub_add_cancel hlK] at h
        have hrp : r ^ (l - K) = Real.exp (-(2 * (lam - ε)) * l) *
            Real.exp (2 * (lam - ε) * K) := by
          rw [hrdef, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hlK]
          congr 1
          ring
        rw [hrp] at h
        calc b l ≤ _ := h
          _ = C₁ * Real.exp (-(2 * (lam - ε)) * l) := by rw [hC₁]; ring
      -- the contracted vector
      have hMw : euclNorm (prodMap A l (w l)) ≤ 4 * Real.exp (-(lam - ε) * l) := by
        have hE := Real.exp_pos ((lam - ε) * l)
        have h4 : euclNorm (prodMap A l (w l)) * Real.exp ((lam - ε) * l) ≤ 4 :=
          (mul_le_mul_of_nonneg_left ha1 (euclNorm_nonneg _)).trans (hw2 l)
        have hneg : Real.exp (-(lam - ε) * l) = (Real.exp ((lam - ε) * l))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hE]
        exact h4
      have hcw : |cross (w l) v| = b l := by
        rw [show cross (w l) v = -cross v (w l) by unfold cross; ring, abs_neg]
      have hdec := euclNorm_apply_le_decomp (prodMap A l) v (w l) (hw1 l)
      rw [hcw] at hdec
      have hG1 : Real.exp (-(lam - ε) * l) ≤ Real.exp (-(lam - 3 * ε) * l) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hG2 : Real.exp (-(2 * (lam - ε)) * l) * Real.exp ((lam + ε) * l) =
          Real.exp (-(lam - 3 * ε) * l) := by
        rw [← Real.exp_add]; congr 1; ring
      have hbl0 : 0 ≤ b l := abs_nonneg _
      calc euclNorm (prodMap A l v)
          ≤ euclNorm v * euclNorm (prodMap A l (w l)) + b l * (Real.sqrt 2 * ‖prodMap A l‖) :=
            hdec
        _ ≤ euclNorm v * (4 * Real.exp (-(lam - ε) * l)) +
            C₁ * Real.exp (-(2 * (lam - ε)) * l) * (Real.sqrt 2 * Real.exp ((lam + ε) * l)) := by
            gcongr
        _ = 4 * euclNorm v * Real.exp (-(lam - ε) * l) + Real.sqrt 2 * C₁ *
            (Real.exp (-(2 * (lam - ε)) * l) * Real.exp ((lam + ε) * l)) := by ring
        _ ≤ 4 * euclNorm v * Real.exp (-(lam - 3 * ε) * l) + Real.sqrt 2 * C₁ *
            Real.exp (-(lam - 3 * ε) * l) := by
            rw [hG2]; gcongr
        _ = C₂ * Real.exp (-(lam - 3 * ε) * l) := by rw [hC₂]; ring
    have hsmall : ∀ᶠ l : ℕ in atTop, Real.log C₂ / l < ε :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log C₂)).eventually (gt_mem_nhds hε)
    filter_upwards [hsmall, eventually_ge_atTop (max K 1)] with l hl1 hl2
    have hlpos : (0 : ℝ) < l := by
      have : 1 ≤ l := le_of_max_le_right hl2
      exact_mod_cast this
    have hlog : Real.log (euclNorm (prodMap A l v)) ≤ Real.log C₂ + -(lam - 3 * ε) * l := by
      rw [← Real.log_exp (-(lam - 3 * ε) * l), ← Real.log_mul hC₂0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (hMv l) (hbound l hl2)
    calc Real.log (euclNorm (prodMap A l v)) / l ≤ (Real.log C₂ + -(lam - 3 * ε) * l) / l :=
          div_le_div_of_nonneg_right hlog hlpos.le
      _ = Real.log C₂ / l + -(lam - 3 * ε) := by field_simp
      _ ≤ -lam + ε' := by linarith
  · -- `β > 0`: rate `λ`.
    left
    have hev : ∀ᶠ l in atTop, β / 2 < b l := hβ.eventually (lt_mem_nhds (by linarith))
    have hlow2 : ∀ᶠ l : ℕ in atTop, (Real.log (β / 8) + Real.log ‖prodMap A l‖) / l ≤
        Real.log (euclNorm (prodMap A l v)) / l := by
      filter_upwards [hev] with l hl
      gcongr
      rw [← Real.log_mul (by positivity) (hapos l).ne']
      apply Real.log_le_log (by have := hapos l; positivity)
      have h1 := hcrossb l
      have h2 := mul_le_mul_of_nonneg_right hl.le (hapos l).le
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_add_div hlam _) hTup hlow2
      (Eventually.of_forall hlogup)

end TorusEoA

import TorusEoA.Dichotomy

/-!
# From a single line to a reduced matrix product

Torus paper L944–958 (proof of `prop:slow`). If the log-stretch `S_j = log |P_j v|` of one
Euclidean unit vector `v` stays in `[-λ, λ]` along a product `P_j = A_{j-1} ⋯ A_0` of
area-preserving plane maps with `‖A_i‖ ≤ L`, then every prefix satisfies
`‖P_j‖ ≤ 8 (1 + j L) e^{3λ}`.

Instead of orthonormal frames along the transported line we write
`P_j v^⊥ = b_j P_j v + d_j (P_j v)^⊥`. The determinant identity gives `|d_j| = e^{-2 S_j}`,
and `b_0 = 0`, `|b_{j+1} - b_j| ≤ √2 L e^{-S_j - S_{j+1}}`. (In the paper's frames, `b_j e^{S_j}`
is the upper-right entry of the product.)
-/

namespace TorusEoA

/-- Euclidean inner product on the plane. -/
def dotR (u w : R2) : ℝ := u 0 * w 0 + u 1 * w 1

/-- Rotation of a plane vector by a quarter turn. -/
def perpR (u : R2) : R2 := ![-u 1, u 0]

lemma euclNorm_perpR (u : R2) : euclNorm (perpR u) = euclNorm u := by
  simp only [euclNorm, perpR, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

lemma dotR_self (u : R2) : dotR u u = euclNorm u ^ 2 := by
  rw [euclNorm_sq, dotR]; ring

lemma dotR_add_smul (u w z : R2) (a c : ℝ) :
    dotR u (a • w + c • z) = a * dotR u w + c * dotR u z := by
  simp only [dotR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma abs_dotR_le (u w : R2) : |dotR u w| ≤ euclNorm u * euclNorm w := by
  rw [abs_le]
  constructor
  · have h := inner_le_euclNorm_mul (-u) w
    rw [euclNorm_neg] at h
    simp only [Pi.neg_apply] at h
    unfold dotR
    linarith
  · exact inner_le_euclNorm_mul u w

lemma cross_perpR (v : R2) : cross v (perpR v) = euclNorm v ^ 2 := by
  rw [euclNorm_sq]
  simp only [cross, perpR, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma dotR_perpR (v : R2) : dotR v (perpR v) = 0 := by
  simp only [dotR, perpR, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Decomposition of `w` along a nonzero `x` and its rotation. -/
lemma eq_dotR_smul_add_cross_smul (x w : R2) (hx : euclNorm x ≠ 0) :
    w = (dotR x w / euclNorm x ^ 2) • x + (cross x w / euclNorm x ^ 2) • perpR x := by
  have h2 := euclNorm_sq x
  have hx2 : euclNorm x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotR, cross,
      perpR, Matrix.cons_val_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hx2, h2]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotR, cross,
      perpR, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hx2, h2]
    ring

/-- The one-step increment of the off-diagonal coefficient. -/
lemma abs_incr_le {r r' c E K e : ℝ} (hr : 0 < r) (hr' : 0 < r') (he : r⁻¹ ≤ e)
    (he' : r'⁻¹ ≤ e) (hc : |c| = 1) (hE : |E| ≤ r' * K * r) (hK : 0 ≤ K) :
    |c / r ^ 2 * E / r' ^ 2| ≤ K * (e * e) := by
  rw [abs_div, abs_mul, abs_div, hc, abs_of_pos (pow_pos hr 2), abs_of_pos (pow_pos hr' 2)]
  have h1 : 1 / r ^ 2 * |E| / r' ^ 2 ≤ 1 / r ^ 2 * (r' * K * r) / r' ^ 2 := by gcongr
  have h2 : 1 / r ^ 2 * (r' * K * r) / r' ^ 2 = K * (r⁻¹ * r'⁻¹) := by
    field_simp
  have h3 : r⁻¹ * r'⁻¹ ≤ e * e :=
    mul_le_mul he he' (by positivity) (le_trans (by positivity) he)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ K * (e * e) := by gcongr

/-- The off-diagonal coefficient grows at most linearly. -/
lemma abs_coeff_le (A : ℕ → (R2 →L[ℝ] R2)) (L : ℝ) (hA : ∀ n, ‖A n‖ ≤ L)
    (x y : ℕ → R2) (hxs : ∀ j, x (j + 1) = A j (x j)) (hys : ∀ j, y (j + 1) = A j (y j))
    (hc : ∀ j, |cross (x j) (y j)| = 1) (hpos : ∀ j, 0 < euclNorm (x j)) (l : ℕ) (e : ℝ)
    (he : ∀ j ≤ l, (euclNorm (x j))⁻¹ ≤ e) (h0 : dotR (x 0) (y 0) = 0) :
    ∀ j ≤ l, |dotR (x j) (y j) / euclNorm (x j) ^ 2| ≤ j * (Real.sqrt 2 * L * (e * e)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hA 0)
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have hjl : j ≤ l := Nat.le_of_succ_le hj
    have ih := ih hjl
    have hx := (hpos j).ne'
    have hdec := eq_dotR_smul_add_cross_smul (x j) (y j) hx
    have hy1 : y (j + 1) = (dotR (x j) (y j) / euclNorm (x j) ^ 2) • x (j + 1) +
        (cross (x j) (y j) / euclNorm (x j) ^ 2) • A j (perpR (x j)) := by
      rw [hys, hxs]
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_smul]
    have hx1 : euclNorm (x (j + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (hpos (j + 1)).ne'
    have hrec : dotR (x (j + 1)) (y (j + 1)) / euclNorm (x (j + 1)) ^ 2 =
        dotR (x j) (y j) / euclNorm (x j) ^ 2 +
          cross (x j) (y j) / euclNorm (x j) ^ 2 * dotR (x (j + 1)) (A j (perpR (x j))) /
            euclNorm (x (j + 1)) ^ 2 := by
      rw [hy1, dotR_add_smul, dotR_self, add_div, mul_div_assoc, div_self hx1, mul_one,
        mul_div_assoc]
    have hE : |dotR (x (j + 1)) (A j (perpR (x j)))| ≤
        euclNorm (x (j + 1)) * (Real.sqrt 2 * L) * euclNorm (x j) := by
      refine (abs_dotR_le _ _).trans ?_
      have h1 := euclNorm_apply_le (A j) (perpR (x j))
      rw [euclNorm_perpR] at h1
      have h2 : Real.sqrt 2 * ‖A j‖ * euclNorm (x j) ≤ Real.sqrt 2 * L * euclNorm (x j) := by
        gcongr
        · exact euclNorm_nonneg _
        · exact hA j
      rw [mul_assoc]
      gcongr
      · exact euclNorm_nonneg _
      · exact h1.trans h2
    have hinc := abs_incr_le (hpos j) (hpos (j + 1)) (he j hjl) (he (j + 1) hj) (hc j) hE
      (by positivity)
    rw [hrec]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- An operator bound from the images of a Euclidean unit vector and its rotation. -/
lemma norm_le_of_unit_perp (P : R2 →L[ℝ] R2) (v : R2) (hv : euclNorm v = 1) (B : ℝ)
    (hB : euclNorm (P v) + euclNorm (P (perpR v)) ≤ B) : ‖P‖ ≤ 2 * B := by
  have hB0 : 0 ≤ B := le_trans (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)) hB
  refine P.opNorm_le_bound (by positivity) fun z => ?_
  have hdec := eq_dotR_smul_add_cross_smul v z (by rw [hv]; exact one_ne_zero)
  rw [hv, one_pow, div_one, div_one] at hdec
  have hPz : P z = dotR v z • P v + cross v z • P (perpR v) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul]
  have h1 : |dotR v z| ≤ euclNorm z := by
    have := abs_dotR_le v z; rwa [hv, one_mul] at this
  have h2 : |cross v z| ≤ euclNorm z := by
    have := abs_cross_le_euclNorm_mul v z; rwa [hv, one_mul] at this
  have h3 : euclNorm (P z) ≤ euclNorm z * B := by
    rw [hPz]
    refine (euclNorm_add_le _ _).trans ?_
    rw [euclNorm_smul, euclNorm_smul]
    calc |dotR v z| * euclNorm (P v) + |cross v z| * euclNorm (P (perpR v))
        ≤ euclNorm z * euclNorm (P v) + euclNorm z * euclNorm (P (perpR v)) := by
          gcongr
          · exact euclNorm_nonneg _
          · exact euclNorm_nonneg _
      _ = euclNorm z * (euclNorm (P v) + euclNorm (P (perpR v))) := by ring
      _ ≤ euclNorm z * B := by gcongr; exact euclNorm_nonneg _
  have h4 := euclNorm_le_sqrt_two_mul_norm z
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc ‖P z‖ ≤ euclNorm (P z) := norm_le_euclNorm _
    _ ≤ euclNorm z * B := h3
    _ ≤ (Real.sqrt 2 * ‖z‖) * B := by gcongr
    _ ≤ (2 * ‖z‖) * B := by gcongr
    _ = 2 * B * ‖z‖ := by ring

/-- `|w| ≤ |b| |x| + 1/|x|` when `w = b x + d x^⊥` and `|cross x w| = 1`. -/
lemma euclNorm_le_coeff (x w : R2) (hx : 0 < euclNorm x) (hc : |cross x w| = 1) :
    euclNorm w ≤ |dotR x w / euclNorm x ^ 2| * euclNorm x + (euclNorm x)⁻¹ := by
  conv_lhs => rw [eq_dotR_smul_add_cross_smul x w hx.ne']
  refine (euclNorm_add_le _ _).trans ?_
  rw [euclNorm_smul, euclNorm_smul, euclNorm_perpR, abs_div (cross x w), hc,
    abs_of_pos (pow_pos hx 2)]
  have : 1 / euclNorm x ^ 2 * euclNorm x = (euclNorm x)⁻¹ := by field_simp
  rw [this]

/-- **Frame bound** (L944–958): controlling the stretch of one transported unit vector controls
every prefix of the product. -/
theorem norm_prodMap_le_of_stretch (A : ℕ → (R2 →L[ℝ] R2)) (L : ℝ) (hL : 1 ≤ L)
    (hA : ∀ n, ‖A n‖ ≤ L) (hdet : ∀ n, |(A n).det| = 1) (v : R2) (hv : euclNorm v = 1)
    (l : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hS : ∀ j ≤ l, |Real.log (euclNorm (prodMap A j v))| ≤ lam) :
    ∀ j ≤ l, ‖prodMap A j‖ ≤ 8 * (1 + j * L) * Real.exp (3 * lam) := by
  have hpos : ∀ j, 0 < euclNorm (prodMap A j v) := by
    intro j
    have h := euclNorm_le_apply (prodMap A j) (abs_det_prodMap A hdet j) v
    rw [hv] at h
    rcases (euclNorm_nonneg (prodMap A j v)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h; linarith
  have hexp : ∀ j, Real.exp (Real.log (euclNorm (prodMap A j v))) = euclNorm (prodMap A j v) :=
    fun j => Real.exp_log (hpos j)
  have hup : ∀ j ≤ l, euclNorm (prodMap A j v) ≤ Real.exp lam := by
    intro j hj
    rw [← hexp j]
    exact Real.exp_le_exp.2 (abs_le.1 (hS j hj)).2
  have hinv : ∀ j ≤ l, (euclNorm (prodMap A j v))⁻¹ ≤ Real.exp lam := by
    intro j hj
    rw [← hexp j, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hS j hj)).1])
  have hc : ∀ j, |cross (prodMap A j v) (prodMap A j (perpR v))| = 1 := by
    intro j
    rw [cross_map, cross_perpR, hv, one_pow, mul_one, abs_det_prodMap A hdet j]
  have hcoef := abs_coeff_le A L hA (fun j => prodMap A j v) (fun j => prodMap A j (perpR v))
    (fun j => rfl) (fun j => rfl) hc hpos l (Real.exp lam) hinv
    (by simp only [prodMap]; exact dotR_perpR v)
  intro j hj
  have hb := hcoef j hj
  have hy := euclNorm_le_coeff _ _ (hpos j) (hc j)
  have hupj := hup j hj
  have hinvj := hinv j hj
  have hrpos := hpos j
  generalize hr : euclNorm (prodMap A j v) = r at hb hy hupj hinvj hrpos
  generalize dotR (prodMap A j v) (prodMap A j (perpR v)) / r ^ 2 = b at hb hy
  have hL0 : 0 ≤ L := by linarith
  have he1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
  have he3 : Real.exp (3 * lam) = Real.exp lam * Real.exp lam * Real.exp lam := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hel : Real.exp lam ≤ Real.exp (3 * lam) := by
    rw [he3]; nlinarith [Real.exp_pos lam]
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbr : |b| * r ≤ j * (2 * L) * Real.exp (3 * lam) := by
    rw [he3]
    have h1 : |b| * r ≤ j * (Real.sqrt 2 * L * (Real.exp lam * Real.exp lam)) * Real.exp lam :=
      mul_le_mul hb hupj hrpos.le (by positivity)
    have h2 : (j : ℝ) * (Real.sqrt 2 * L * (Real.exp lam * Real.exp lam)) * Real.exp lam ≤
        j * (2 * L * (Real.exp lam * Real.exp lam)) * Real.exp lam := by gcongr
    linarith
  have hB : euclNorm (prodMap A j v) + euclNorm (prodMap A j (perpR v)) ≤
      (2 + 2 * j * L) * Real.exp (3 * lam) := by
    rw [hr]
    linarith
  refine (norm_le_of_unit_perp (prodMap A j) v hv _ hB).trans ?_
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hE0 := Real.exp_pos (3 * lam)
  nlinarith [mul_nonneg hj0 hL0]

end TorusEoA

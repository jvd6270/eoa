import TorusEoA.Dichotomy

/-!
# Two geometric estimates for the counting step of `lem:entropy`

Torus paper L364–375.

* `ncard_grid_le`: a set of sup-diameter at most `δ` meets at most `(δ/u + 2)²` grid squares of
  side `u` (the count of base squares met by a preimage cell, L367).
* `dist_toDir_apply_le`: for `|det M| = 1`, the normalized action of `M` on sup-norm directions
  is Lipschitz with constant `4 ‖M‖²` (the angular derivative bound `‖P a‖⁻² ≤ ‖P‖²`, L368).
  The key input is `norm_le_two_mul_opNorm_mul_norm_apply`: `‖x‖ ≤ 2 ‖M‖ ‖M x‖`, because the
  inverse of `M` is its adjugate up to sign.
-/

open Filter Topology

namespace TorusEoA

/-! ### Counting grid squares -/

/-- The floor indices of a set of reals of diameter at most `δ` lie in an integer interval
with at most `δ/u + 2` elements. -/
lemma floor_window (u δ : ℝ) (hu : 0 < u) (hδ : 0 ≤ δ) (T : Set ℝ) (hT : T.Nonempty)
    (hTd : ∀ a ∈ T, ∀ b ∈ T, a - b ≤ δ) :
    ∃ m n : ℤ, (∀ a ∈ T, ⌊a / u⌋ ∈ Finset.Icc m n) ∧ m ≤ n + 1 ∧
      ((n + 1 - m : ℤ) : ℝ) ≤ δ / u + 2 := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hbdd : BddBelow T := ⟨t₀ - δ, fun a ha => by have := hTd t₀ ht₀ a ha; linarith⟩
  have hlo : ∀ a ∈ T, sInf T ≤ a := fun a ha => csInf_le hbdd ha
  have hhi : ∀ a ∈ T, a ≤ sInf T + δ := fun a ha => by
    have : a - δ ≤ sInf T :=
      le_csInf ⟨t₀, ht₀⟩ fun b hb => by have := hTd a ha b hb; linarith
    linarith
  refine ⟨⌊sInf T / u⌋, ⌊(sInf T + δ) / u⌋, fun a ha => ?_, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    have h1 : sInf T / u ≤ a / u := by gcongr; exact hlo a ha
    have h2 : a / u ≤ (sInf T + δ) / u := by gcongr; exact hhi a ha
    exact ⟨Int.floor_mono h1, Int.floor_mono h2⟩
  · have h : sInf T / u ≤ (sInf T + δ) / u := by gcongr; linarith
    have := Int.floor_mono h
    omega
  · have h1 := Int.floor_le ((sInf T + δ) / u)
    have h2 := Int.lt_floor_add_one (sInf T / u)
    have h3 : (sInf T + δ) / u = sInf T / u + δ / u := add_div _ _ _
    push_cast
    linarith

/-- A set of sup-diameter at most `δ` meets at most `(δ/u + 2)²` grid squares of side `u`. -/
theorem ncard_grid_le (u δ : ℝ) (hu : 0 < u) (hδ : 0 ≤ δ) (S : Set R2)
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ) :
    (((fun x : R2 => (⌊x 0 / u⌋, ⌊x 1 / u⌋)) '' S).ncard : ℝ) ≤ (δ / u + 2) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hcoord : ∀ i : Fin 2, ∀ a ∈ (fun x : R2 => x i) '' S,
      ∀ b ∈ (fun x : R2 => x i) '' S, a - b ≤ δ := by
    rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc x i - y i ≤ |x i - y i| := le_abs_self _
      _ = dist (x i) (y i) := (Real.dist_eq _ _).symm
      _ ≤ dist x y := dist_le_pi_dist x y i
      _ ≤ δ := hS x hx y hy
  obtain ⟨m0, n0, h0, hmn0, hc0⟩ := floor_window u δ hu hδ _ (hne.image _) (hcoord 0)
  obtain ⟨m1, n1, h1, hmn1, hc1⟩ := floor_window u δ hu hδ _ (hne.image _) (hcoord 1)
  have hsub : ((fun x : R2 => (⌊x 0 / u⌋, ⌊x 1 / u⌋)) '' S) ⊆
      ((Finset.Icc m0 n0 ×ˢ Finset.Icc m1 n1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.coe_product, Set.mem_prod]
    exact ⟨Finset.mem_coe.mpr (h0 _ ⟨x, hx, rfl⟩), Finset.mem_coe.mpr (h1 _ ⟨x, hx, rfl⟩)⟩
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc] at hle
  have hle' : ((((fun x : R2 => (⌊x 0 / u⌋, ⌊x 1 / u⌋)) '' S).ncard : ℕ) : ℝ) ≤
      ((n0 + 1 - m0).toNat : ℝ) * ((n1 + 1 - m1).toNat : ℝ) := by exact_mod_cast hle
  have e0 : ((n0 + 1 - m0).toNat : ℝ) = ((n0 + 1 - m0 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have e1 : ((n1 + 1 - m1).toNat : ℝ) = ((n1 + 1 - m1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hnn1 : (0 : ℝ) ≤ ((n1 + 1 - m1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ n1 + 1 - m1)
  have hpos : (0 : ℝ) ≤ δ / u + 2 := by positivity
  calc _ ≤ _ := hle'
    _ ≤ (δ / u + 2) * (δ / u + 2) := by
      rw [e0, e1]; exact mul_le_mul hc0 hc1 hnn1 hpos
    _ = (δ / u + 2) ^ 2 := (sq _).symm

/-! ### Lipschitz bound for the projective action -/

/-- For `|det M| = 1`, `‖x‖ ≤ 2 ‖M‖ ‖M x‖` in sup norms: the inverse of `M` is its adjugate up
to sign, and each entry of `M` is bounded by `‖M‖`. -/
lemma norm_le_two_mul_opNorm_mul_norm_apply (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) (x : R2) :
    ‖x‖ ≤ 2 * ‖M‖ * ‖M x‖ := by
  obtain ⟨p, q, r, s, hMw, hdet⟩ := exists_matrix M
  have entry : ∀ j i : Fin 2, |M (Pi.single j 1) i| ≤ ‖M‖ := fun j i => by
    calc |M (Pi.single j 1) i| = ‖M (Pi.single j 1) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖M (Pi.single j 1)‖ := norm_le_pi_norm _ i
      _ ≤ ‖M‖ * ‖(Pi.single j 1 : R2)‖ := M.le_opNorm _
      _ = ‖M‖ := by rw [Pi.norm_single, norm_one, mul_one]
  have hp : |p| ≤ ‖M‖ := by simpa [(hMw _).1] using entry 0 0
  have hq : |q| ≤ ‖M‖ := by simpa [(hMw _).1] using entry 1 0
  have hr : |r| ≤ ‖M‖ := by simpa [(hMw _).2] using entry 0 1
  have hs : |s| ≤ ‖M‖ := by simpa [(hMw _).2] using entry 1 1
  have hv0 : |M x 0| ≤ ‖M x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 0
  have hv1 : |M x 1| ≤ ‖M x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 1
  have bound : ∀ a b c e : ℝ, |a| ≤ ‖M‖ → |b| ≤ ‖M‖ → |c| ≤ ‖M x‖ → |e| ≤ ‖M x‖ →
      |a * c - b * e| ≤ 2 * ‖M‖ * ‖M x‖ := fun a b c e ha hb hc he => by
    calc |a * c - b * e| ≤ |a * c| + |b * e| := abs_sub _ _
      _ = |a| * |c| + |b| * |e| := by rw [abs_mul, abs_mul]
      _ ≤ ‖M‖ * ‖M x‖ + ‖M‖ * ‖M x‖ := by gcongr
      _ = 2 * ‖M‖ * ‖M x‖ := by ring
  have k0 : |x 0| ≤ 2 * ‖M‖ * ‖M x‖ := by
    have e : M.det * x 0 = s * M x 0 - q * M x 1 := by
      rw [hdet, (hMw x).1, (hMw x).2]; ring
    have : |x 0| = |s * M x 0 - q * M x 1| := by rw [← e, abs_mul, hM, one_mul]
    rw [this]
    exact bound s q _ _ hs hq hv0 hv1
  have k1 : |x 1| ≤ 2 * ‖M‖ * ‖M x‖ := by
    have e : M.det * x 1 = p * M x 1 - r * M x 0 := by
      rw [hdet, (hMw x).1, (hMw x).2]; ring
    have : |x 1| = |p * M x 1 - r * M x 0| := by rw [← e, abs_mul, hM, one_mul]
    rw [this]
    exact bound p r _ _ hp hr hv1 hv0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact k0
  · exact k1

/-- `‖a/‖a‖ − b/‖b‖‖ ≤ 2 ‖a − b‖ / ‖a‖`. -/
lemma norm_inv_smul_sub_le (a b : R2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha' := norm_pos_iff.mpr ha
  have hb' := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  have e2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖a‖ - ‖b‖| / ‖a‖ := by
    rw [show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp, abs_div,
      abs_of_pos (mul_pos ha' hb'), abs_sub_comm]
    field_simp
  rw [e]
  calc _ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = ‖a - b‖ / ‖a‖ + |‖a‖ - ‖b‖| / ‖a‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ha', e2,
        inv_mul_eq_div]
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by
      gcongr
      exact abs_norm_sub_norm_le a b
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

/-- Normalizing the image of an area-preserving map is Lipschitz on directions, with constant
at most `4 ‖M‖²` (sup norms; the paper's angular derivative bound `‖P a‖⁻² ≤ ‖P‖²`, L368). -/
theorem dist_toDir_apply_le (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) (d d' : Dir) :
    dist (toDir (M d) (apply_ne_zero_of_abs_det M hM (Dir.ne_zero d)))
         (toDir (M d') (apply_ne_zero_of_abs_det M hM (Dir.ne_zero d'))) ≤
      4 * ‖M‖ ^ 2 * dist d d' := by
  have ha := apply_ne_zero_of_abs_det M hM (Dir.ne_zero d)
  have hb := apply_ne_zero_of_abs_det M hM (Dir.ne_zero d')
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_toDir, coe_toDir, dist_eq_norm, dist_eq_norm]
  have hd : ‖(d : R2)‖ = 1 := by simp
  have hlow : 1 ≤ 2 * ‖M‖ * ‖M d‖ := hd ▸ norm_le_two_mul_opNorm_mul_norm_apply M hM d
  have hapos := norm_pos_iff.mpr ha
  calc _ ≤ 2 * ‖M d - M d'‖ / ‖M d‖ := norm_inv_smul_sub_le _ _ ha hb
    _ ≤ 2 * (‖M‖ * ‖(d : R2) - d'‖) / ‖M d‖ := by
      gcongr
      rw [← map_sub]
      exact M.le_opNorm _
    _ ≤ 4 * ‖M‖ ^ 2 * ‖(d : R2) - d'‖ := by
      rw [div_le_iff₀ hapos]
      have h0 : 0 ≤ ‖M‖ * ‖(d : R2) - d'‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlow h0]

end TorusEoA

import TorusEoA.GridCount
import TorusEoA.BundlePartition

/-!
# The direction count in the counting step of `lem:entropy`

Torus paper L368–375. For a Lipschitz field `M` of area-preserving maps (later
`y ↦ D_y W⁻¹`), the normalized images of the points of a cell of `P_j` (base side
`u = 1/(j+1)²`, direction side `v = 1/(j+1)`) form a set of diameter at most
`8 Λ² v + 8 Λ κ u` (`dist_toDir_field_le`). Since `u / v = 1/(j+1)`, this set meets at most
`(8 Λ² + 8 Λ κ/(j+1) + 2)²` direction cells (`ncard_dirIdx_image_le`).
-/

namespace TorusEoA

/-- The normalized action of a Lipschitz field of area-preserving maps moves by at most
`4 Λ² dist(e₁, e₂) + 4 Λ κ dist(y₁, y₂)`, where `‖M y₁‖ ≤ Λ`. -/
lemma dist_toDir_field_le (M : Torus → (R2 →L[ℝ] R2)) (hdet : ∀ y, |(M y).det| = 1)
    (κ Λ : ℝ) (hκ0 : 0 ≤ κ) (hκ : ∀ y y', ‖M y - M y'‖ ≤ κ * dist y y')
    (y₁ y₂ : Torus) (e₁ e₂ : Dir) (h₁ : ‖M y₁‖ ≤ Λ) :
    dist (toDir (M y₁ e₁) (apply_ne_zero_of_abs_det _ (hdet y₁) (Dir.ne_zero e₁)))
      (toDir (M y₂ e₂) (apply_ne_zero_of_abs_det _ (hdet y₂) (Dir.ne_zero e₂))) ≤
      4 * Λ ^ 2 * dist e₁ e₂ + 4 * Λ * κ * dist y₁ y₂ := by
  have hmid := apply_ne_zero_of_abs_det _ (hdet y₁) (Dir.ne_zero e₂)
  refine (dist_triangle _ (toDir (M y₁ e₂) hmid) _).trans (add_le_add ?_ ?_)
  · calc _ ≤ 4 * ‖M y₁‖ ^ 2 * dist e₁ e₂ := dist_toDir_apply_le (M y₁) (hdet y₁) e₁ e₂
      _ ≤ 4 * Λ ^ 2 * dist e₁ e₂ := by gcongr
  · have hb := apply_ne_zero_of_abs_det _ (hdet y₂) (Dir.ne_zero e₂)
    rw [Subtype.dist_eq, coe_toDir, coe_toDir, dist_eq_norm]
    have he : ‖(e₂ : R2)‖ = 1 := by simp
    have hlow : 1 ≤ 2 * Λ * ‖M y₁ e₂‖ := by
      have := norm_le_two_mul_opNorm_mul_norm_apply (M y₁) (hdet y₁) e₂
      rw [he] at this
      have h0 : 0 ≤ ‖M y₁ e₂‖ := norm_nonneg _
      nlinarith
    have hdiff : ‖M y₁ e₂ - M y₂ e₂‖ ≤ κ * dist y₁ y₂ := by
      show ‖(M y₁ - M y₂) e₂‖ ≤ _
      calc _ ≤ ‖M y₁ - M y₂‖ * ‖(e₂ : R2)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖M y₁ - M y₂‖ := by rw [he, mul_one]
        _ ≤ _ := hκ y₁ y₂
    have hapos := norm_pos_iff.mpr hmid
    calc _ ≤ 2 * ‖M y₁ e₂ - M y₂ e₂‖ / ‖M y₁ e₂‖ := norm_inv_smul_sub_le _ _ hmid hb
      _ ≤ 4 * Λ * κ * dist y₁ y₂ := by
        rw [div_le_iff₀ hapos]
        have h0 : 0 ≤ κ * dist y₁ y₂ := mul_nonneg hκ0 dist_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hlow h0]

/-- The natural floor of `c t` is the integer floor of `t / (1/c)` for `t ≥ 0`. -/
lemma natFloor_mul_eq_floor_div (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    ((⌊c * t⌋₊ : ℕ) : ℤ) = ⌊t / (1 / c)⌋ := by
  have h : t / (1 / c) = c * t := by field_simp
  rw [h, Int.natCast_floor_eq_floor (mul_nonneg hc.le ht)]

/-- Direction cells met by the normalized images of a cell, for a Lipschitz field of
area-preserving maps `M` (later `y ↦ D_y W⁻¹`). -/
theorem ncard_dirIdx_image_le (j : ℕ) (M : Torus → (R2 →L[ℝ] R2))
    (hdet : ∀ y, |(M y).det| = 1) (κ Λ : ℝ) (hκ0 : 0 ≤ κ) (hΛ0 : 0 ≤ Λ)
    (hκ : ∀ y y', ‖M y - M y'‖ ≤ κ * dist y y') (y : Torus) (e : Dir)
    (hΛ : ∀ y', dist y' y ≤ 1 / ((j:ℝ)+1)^2 → ‖M y'‖ ≤ Λ)
    (S : Set Bundle)
    (hS : ∀ z ∈ S, dist z.1 y ≤ 1 / ((j:ℝ)+1)^2 ∧ dist z.2 e ≤ 1 / ((j:ℝ)+1)) :
    (((fun z : Bundle => dirIdx j (toDir (M z.1 z.2)
        (apply_ne_zero_of_abs_det _ (hdet z.1) (Dir.ne_zero z.2)))) '' S).ncard : ℝ) ≤
      (16 * Λ ^ 2 + 8 * Λ * κ / ((j:ℝ)+1) + 2) ^ 2 := by
  have hcpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hvpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  let D : Bundle → Dir := fun z =>
    toDir (M z.1 z.2) (apply_ne_zero_of_abs_det _ (hdet z.1) (Dir.ne_zero z.2))
  let shift : Dir → R2 := fun d => fun i => (d : R2) i + 1
  let g : R2 → ℤ × ℤ := fun x =>
    (⌊x 0 / (1 / ((j : ℝ) + 1))⌋, ⌊x 1 / (1 / ((j : ℝ) + 1))⌋)
  let φ : Fin (2 * j + 3) × Fin (2 * j + 3) → ℤ × ℤ :=
    fun p => (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [φ, Prod.mk.injEq, Nat.cast_inj, Fin.val_inj] at h
    rw [h.1, h.2]
  have hcomp : ∀ z, φ (dirIdx j (D z)) = g (shift (D z)) := by
    intro z
    show (((⌊((j : ℝ) + 1) * ((D z : R2) 0 + 1)⌋₊ : ℕ) : ℤ),
        ((⌊((j : ℝ) + 1) * ((D z : R2) 1 + 1)⌋₊ : ℕ) : ℤ)) =
      (⌊((D z : R2) 0 + 1) / (1 / ((j : ℝ) + 1))⌋, ⌊((D z : R2) 1 + 1) / (1 / ((j : ℝ) + 1))⌋)
    rw [natFloor_mul_eq_floor_div _ _ hcpos (dir_add_one_nonneg _ _),
      natFloor_mul_eq_floor_div _ _ hcpos (dir_add_one_nonneg _ _)]
  have himg : φ '' ((fun z => dirIdx j (D z)) '' S) = g '' (shift '' (D '' S)) := by
    rw [Set.image_image, Set.image_image, Set.image_image]
    exact Set.image_congr fun z _ => hcomp z
  have key : ((fun z => dirIdx j (D z)) '' S).ncard = (g '' (shift '' (D '' S))).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ hφ]
  -- the diameter of the shifted normalized images
  set δ : ℝ := 4 * Λ ^ 2 * (2 * (1 / ((j : ℝ) + 1))) +
    4 * Λ * κ * (2 * (1 / ((j : ℝ) + 1) ^ 2)) with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hsh : ∀ a b : Dir, dist (shift a) (shift b) = dist a b := fun a b => by
    rw [Subtype.dist_eq]
    exact dist_add_right (a : R2) b (fun _ => 1)
  have hdiam : ∀ x ∈ shift '' (D '' S), ∀ x' ∈ shift '' (D '' S), dist x x' ≤ δ := by
    rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ _ ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩
    rw [hsh]
    obtain ⟨hy₁, he₁⟩ := hS z₁ hz₁
    obtain ⟨hy₂, he₂⟩ := hS z₂ hz₂
    have hdy : dist z₁.1 z₂.1 ≤ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
      have := dist_triangle z₁.1 y z₂.1
      rw [dist_comm y z₂.1] at this
      linarith
    have hde : dist z₁.2 z₂.2 ≤ 2 * (1 / ((j : ℝ) + 1)) := by
      have := dist_triangle z₁.2 e z₂.2
      rw [dist_comm e z₂.2] at this
      linarith
    calc dist (D z₁) (D z₂) ≤ 4 * Λ ^ 2 * dist z₁.2 z₂.2 + 4 * Λ * κ * dist z₁.1 z₂.1 :=
          dist_toDir_field_le M hdet κ Λ hκ0 hκ z₁.1 z₂.1 z₁.2 z₂.2 (hΛ z₁.1 hy₁)
      _ ≤ δ := by rw [hδdef]; gcongr
  have hgrid := ncard_grid_le (1 / ((j : ℝ) + 1)) δ hvpos hδ (shift '' (D '' S)) hdiam
  have hval : δ / (1 / ((j : ℝ) + 1)) + 2 = 8 * Λ ^ 2 + 8 * Λ * κ / ((j : ℝ) + 1) + 2 := by
    rw [hδdef]
    field_simp
    ring
  have hfin : (δ / (1 / ((j : ℝ) + 1)) + 2) ^ 2 ≤ (16 * Λ ^ 2 + 8 * Λ * κ / ((j:ℝ)+1) + 2) ^ 2 := by
    rw [hval]
    have h1 : 0 ≤ 8 * Λ * κ / ((j : ℝ) + 1) := by positivity
    have h2 : 0 ≤ Λ ^ 2 := sq_nonneg _
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc _ = ((g '' (shift '' (D '' S))).ncard : ℝ) := by exact_mod_cast key
    _ ≤ _ := hgrid
    _ ≤ _ := hfin

end TorusEoA

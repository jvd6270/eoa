import TorusEoA.BaseCount
import TorusEoA.DirCount
import TorusEoA.DerivLipschitz
import TorusEoA.WordCM
import TorusEoA.ShannonCount

/-!
# The per-cell count in the counting step of `lem:entropy`

Torus paper, L364–378. For a word `w`, write `Ŵ` for the lifted word map on the direction
bundle and `G = (F.wordCM w).inv`, so that `Ŵ⁻¹ = Ĝ`. For a target cell `Q' ∋ z'` of `P_j`,
the cells of `P_j` meeting `Ŵ⁻¹ Q' = Ĝ Q'` are counted by a base factor
(`ncard_baseIdx_image_le`) times a direction factor (`ncard_dirIdx_image_le`). Once the
partition is fine enough, the product is at most `4096 (1 + ‖D_{z'} W⁻¹‖ + ε)⁶`.
-/

open Filter Topology

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The torus map of the lift of a conservative map is its torus map. -/
lemma cellCount_toLift_torusMap (h : ConservativeMap) : h.toLift.torusMap = h.torusMap := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

/-- Derivatives of conservative maps on the torus have `|det| = 1`. -/
lemma cellCount_abs_det_derT (h : ConservativeMap) (q : Torus) : |(h.derT q).det| = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact h.abs_det x

/-- The arithmetic of the final bound. -/
lemma cellCount_arith (Λ a : ℝ) (hΛ : 0 ≤ Λ) (ha0 : 0 ≤ a) (ha : a ≤ 8 * Λ) :
    (4 * Λ + 2) ^ 2 * (16 * Λ ^ 2 + a + 2) ^ 2 ≤ 4096 * (1 + Λ) ^ 6 := by
  have hX : (4 * Λ + 2) ^ 2 ≤ (4 * (1 + Λ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hY : (16 * Λ ^ 2 + a + 2) ^ 2 ≤ (16 * (1 + Λ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  calc (4 * Λ + 2) ^ 2 * (16 * Λ ^ 2 + a + 2) ^ 2
      ≤ (4 * (1 + Λ)) ^ 2 * (16 * (1 + Λ) ^ 2) ^ 2 :=
        mul_le_mul hX hY (by positivity) (by positivity)
    _ = 4096 * (1 + Λ) ^ 6 := by ring

open Classical in
/-- The cells counted by `preimageCount` lie in a product of a base image and a direction
image. -/
lemma cellCount_subset (w : List Bool) (j : ℕ) (z' : Bundle) :
    {i | ∃ x, cellIdx j x = i ∧
        cellIdx j (wordComp F.1.bundleMap F.2.bundleMap w x) = cellIdx j z'} ⊆
      (baseIdx j '' ((F.wordCM w).inv.torusMap '' (Prod.fst '' (cellIdx j ⁻¹' {cellIdx j z'}))))
        ×ˢ ((fun z : Bundle => dirIdx j (toDir ((F.wordCM w).inv.derT z.1 z.2)
          (apply_ne_zero_of_abs_det _ (cellCount_abs_det_derT _ z.1) (Dir.ne_zero z.2)))) ''
          (cellIdx j ⁻¹' {cellIdx j z'})) := by
  rintro i ⟨x, rfl, hx⟩
  set z := wordComp F.1.bundleMap F.2.bundleMap w x with hz
  have hxz : x = (F.wordCM w).inv.bundleMap z := (F.inv_wordComp w x).symm
  have hzQ : z ∈ cellIdx j ⁻¹' {cellIdx j z'} := hx
  rw [hxz]
  exact ⟨⟨_, ⟨z.1, ⟨z, hzQ, rfl⟩, rfl⟩, rfl⟩, ⟨z, hzQ, rfl⟩⟩

open Classical in
/-- Per-cell count: for each word, once the partition is fine enough, every target cell `Q' ∋ z'`
meets the preimages of at most `4096 (1 + ‖D_{z'} W⁻¹‖ + ε)⁶` cells. -/
theorem eventually_log_preimageCount_le (w : List Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, ∀ z' : Bundle,
      Real.log (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w) (cellIdx j z'))
        ≤ Real.log 4096 + 6 * Real.log (1 + ‖(F.wordCM w).inv.derT z'.1‖ + ε) := by
  set G := (F.wordCM w).inv with hG
  obtain ⟨δ, hδ, hδc⟩ := G.toLift.uniform_fderiv ε hε
  obtain ⟨κ, hκ0, hκ⟩ := G.exists_lipschitz_derT
  have ht : 0 < min (δ / 2) (min (ε / (κ + 1)) (1 / (κ + 1))) := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (Iio_mem_nhds ht)] with j hj z'
  -- the scales
  set v : ℝ := 1 / ((j : ℝ) + 1) with hv
  set u : ℝ := 1 / ((j : ℝ) + 1) ^ 2 with hu
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hvlt : v < min (δ / 2) (min (ε / (κ + 1)) (1 / (κ + 1))) := hj
  have hvδ : v < δ / 2 := lt_of_lt_of_le hvlt (min_le_left _ _)
  have hvε : v < ε / (κ + 1) :=
    lt_of_lt_of_le hvlt ((min_le_right _ _).trans (min_le_left _ _))
  have hv1 : v < 1 / (κ + 1) :=
    lt_of_lt_of_le hvlt ((min_le_right _ _).trans (min_le_right _ _))
  have hv0 : 0 ≤ v := by positivity
  have huv : u ≤ v := by
    rw [hu, hv]
    exact one_div_le_one_div_of_le hjpos (by nlinarith)
  have hκ1 : 0 < κ + 1 := by linarith
  have hκu : κ * u ≤ ε := by
    have h1 : (κ + 1) * v < ε := by rwa [lt_div_iff₀ hκ1, mul_comm] at hvε
    nlinarith
  have hκv : κ / ((j : ℝ) + 1) ≤ 1 := by
    have h1 : (κ + 1) * v < 1 := by rwa [lt_div_iff₀ hκ1, mul_comm] at hv1
    have h2 : κ / ((j : ℝ) + 1) = κ * v := by rw [hv]; ring
    rw [h2]
    nlinarith
  -- the constant `Λ`
  set Λ : ℝ := ‖G.derT z'.1‖ + ε with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the cell `Q'`
  set Q' := cellIdx j ⁻¹' {cellIdx j z'} with hQ'
  have hdet : ∀ y, |(G.derT y).det| = 1 := cellCount_abs_det_derT G
  -- base factor
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z'.1
  have hbase : ((baseIdx j '' (G.torusMap '' (Prod.fst '' Q'))).ncard : ℝ) ≤
      (4 * Λ + 2) ^ 2 := by
    rw [← cellCount_toLift_torusMap]
    refine ncard_baseIdx_image_le G.toLift j y Λ hΛ0 (fun x hx => ?_) _ ?_
    · have hl0 : lat 0 = 0 := by funext i; simp [lat]
      have hclose : TorusClose δ x y := ⟨0, by
        rw [hl0, sub_zero, ← dist_eq_norm]
        have : 2 / ((j : ℝ) + 1) ^ 2 = 2 * u := by rw [hu]; ring
        linarith⟩
      have h1 := hδc x y hclose
      have h2 : ‖fderiv ℝ G.toLift.toFun y‖ = ‖G.derT z'.1‖ := by rw [← hy]; rfl
      calc ‖fderiv ℝ G.toLift.toFun x‖
          = ‖fderiv ℝ G.toLift.toFun y + (fderiv ℝ G.toLift.toFun x -
              fderiv ℝ G.toLift.toFun y)‖ := by rw [add_sub_cancel]
        _ ≤ ‖fderiv ℝ G.toLift.toFun y‖ + ‖fderiv ℝ G.toLift.toFun x -
              fderiv ℝ G.toLift.toFun y‖ := norm_add_le _ _
        _ ≤ Λ := by rw [h2, hΛ]; linarith
    · rintro s ⟨z, hz, rfl⟩
      have := dist_fst_le_of_cellIdx_eq j (z := z) (z' := z') hz
      have hy' : (tproj y : Torus) = z'.1 := hy
      rw [hy']
      exact this
  -- direction factor
  have hdir := ncard_dirIdx_image_le j G.derT hdet κ Λ hκ0 hΛ0 hκ z'.1 z'.2
    (fun y' hy' => by
      calc ‖G.derT y'‖ = ‖G.derT z'.1 + (G.derT y' - G.derT z'.1)‖ := by rw [add_sub_cancel]
        _ ≤ ‖G.derT z'.1‖ + ‖G.derT y' - G.derT z'.1‖ := norm_add_le _ _
        _ ≤ ‖G.derT z'.1‖ + κ * dist y' z'.1 := by gcongr; exact hκ _ _
        _ ≤ ‖G.derT z'.1‖ + κ * u := by gcongr
        _ ≤ Λ := by rw [hΛ]; linarith)
    Q' (fun z hz => ⟨dist_fst_le_of_cellIdx_eq j hz, dist_snd_le_of_cellIdx_eq j hz⟩)
  -- the count
  have hcount : (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w)
      (cellIdx j z') : ℝ) ≤ 4096 * (1 + Λ) ^ 6 := by
    have hsub := F.cellCount_subset w j z'
    have hcard : preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w)
        (cellIdx j z') ≤ ((baseIdx j '' (G.torusMap '' (Prod.fst '' Q'))) ×ˢ
          ((fun z : Bundle => dirIdx j (toDir (G.derT z.1 z.2)
            (apply_ne_zero_of_abs_det _ (cellCount_abs_det_derT _ z.1) (Dir.ne_zero z.2)))) ''
            Q')).ncard := by
      unfold preimageCount
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro i hi
      exact hsub (by simpa using hi)
    rw [Set.ncard_prod] at hcard
    have hcard' := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at hcard'
    refine hcard'.trans ?_
    refine (mul_le_mul hbase hdir (by positivity) (by positivity)).trans ?_
    refine cellCount_arith Λ _ hΛ0 (by positivity) ?_
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) hκv
  -- logarithms
  have hlogR : Real.log (4096 * (1 + Λ) ^ 6) = Real.log 4096 + 6 * Real.log (1 + Λ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hΛ' : 1 + ‖(F.wordCM w).inv.derT z'.1‖ + ε = 1 + Λ := by rw [hΛ, hG]; ring
  rw [hΛ', ← hlogR]
  rcases (Nat.cast_nonneg (α := ℝ)
    (preimageCount (cellIdx j) (wordComp F.1.bundleMap F.2.bundleMap w) (cellIdx j z'))).eq_or_lt
    with h0 | hpos
  · rw [← h0, Real.log_zero]
    have h1 : (1 : ℝ) ≤ (1 + Λ) ^ 6 := one_le_pow₀ (by linarith)
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log hpos hcount

end ConservativePair

end TorusEoA

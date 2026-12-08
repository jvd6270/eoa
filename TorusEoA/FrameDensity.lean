import TorusEoA.AffineDensity

/-!
# Haar measure on frames and `lem:affine` (3)

A frame `D` with `|det D| = 1` is stored by its two rows, `RowFrame = R2 × R2`
(`D.1` = first row, `D.2` = second row); `frameOf X` gives the rows of the matrix of a plane
operator `X`.

## The Haar measure `frameHaar`

Row chart: for `r ∈ R2` and `s ∈ ℝ`, and a determinant sign `σ = ±1`,
`frameChart σ (r, s)` has rows `r` and `σ r^⊥ / |r|² + s r`, so its determinant is `σ`.
We set `frameHaar := Σ_{σ = ±1} (d²r ds).map (frameChart σ)`.
In the pivot coordinates `(D₁₁, D₁₂, D₂₁)` (if `D₁₁ ≠ 0`) one has `dD₂₁ = |D₁₁| ds`, so
`frameHaar` has density `1/|D₁₁|` there on each determinant level: it is the measure `H` of
the paper (L533–535).

## Main results

* `frameHaar_eq_pivot`: `frameHaar = Σ_σ (density 1/|D₁₁| on (D₁₁, D₁₂, D₂₁)).map (pivotFrame σ)`,
  i.e. the normalization of L533–535.
* `frameHaar_rmul`, `frameHaar_lmul` (and `measurePreserving_frameRmul`,
  `measurePreserving_frameLmul`): right and left multiplication by any `M` with `|det M| = 1`
  preserve `frameHaar` exactly. `frameOf_comp`, `frameOf_comp_left` express composition of
  plane operators through `frameRmul`, `frameLmul`.
* `measurePreserving_point_frame`: a conservative map acting on (point, frame) by left
  multiplication preserves `m ⊗ H` (L541–543).
* `frameHaar_box_le`: a box `[c₁, c₁ + δ] × [c₂, c₂ + δ]` (rows) whose second row is bounded by
  `R` has `frameHaar`-mass `≤ 4 R δ³`.
* `exp_frame_law`, `exp_frame_law_input`: the law of `exp(d E(e))` (resp. `exp(d E(e)) ∘ D_in`)
  is `≤ C |d|⁻³ • frameHaar` for `0 < |d| ≤ d₀`.
* `frame_density_forward`, `frame_density_inverse`: item (3) of `lem:affine`.
-/

noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology NNReal ENNReal Matrix

namespace TorusEoA

/-- A frame (`2 × 2` matrix) stored by its rows. -/
abbrev RowFrame := R2 × R2

/-- The rows of the matrix of a plane operator. -/
def frameOf (X : PlaneOp) : RowFrame :=
  (LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) 0, LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) 1)

/-- The determinant of the matrix with rows `u`, `w`. -/
def rowCross (u w : R2) : ℝ := u 0 * w 1 - u 1 * w 0

/-- The rotation `u ↦ u^⊥` with `rowCross u u^⊥ = |u|²`. -/
def rowPerp (u : R2) : R2 := ![-u 1, u 0]

/-- The squared Euclidean length. -/
def rowSq (u : R2) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The row chart of determinant level `σ`: rows `r` and `σ r^⊥/|r|² + s r`. -/
def frameChart (σ : ℝ) (p : R2 × ℝ) : RowFrame :=
  (p.1, (σ / rowSq p.1) • rowPerp p.1 + p.2 • p.1)

/-- **Haar measure on `𝓜₁ = {|det D| = 1}`**, in rows. -/
def frameHaar : Measure RowFrame :=
  (volume : Measure (R2 × ℝ)).map (frameChart 1) + (volume : Measure (R2 × ℝ)).map (frameChart (-1))

/-- Right multiplication of a frame (given by rows) by a matrix `M`. -/
def frameRmul (M : Matrix (Fin 2) (Fin 2) ℝ) (D : RowFrame) : RowFrame := (D.1 ᵥ* M, D.2 ᵥ* M)

theorem measurable_rowPerp : Measurable rowPerp := by
  apply Measurable.of_eval
  intro i; fin_cases i
  · exact (measurable_pi_apply 1).neg
  · exact measurable_pi_apply 0

theorem measurable_rowSq : Measurable rowSq := by
  unfold rowSq; fun_prop

theorem measurable_frameChart (σ : ℝ) : Measurable (frameChart σ) := by
  unfold frameChart
  refine measurable_fst.prodMk ?_
  exact ((measurable_const.div (measurable_rowSq.comp measurable_fst)).smul
    (measurable_rowPerp.comp measurable_fst)).add (measurable_snd.smul measurable_fst)

theorem vecMul_eq_toLin' (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun r : R2 => r ᵥ* M) = Matrix.toLin' Mᵀ := by
  funext r; rw [Matrix.toLin'_apply, Matrix.mulVec_transpose]

theorem continuous_vecMul (M : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (fun r : R2 => r ᵥ* M) := by
  rw [vecMul_eq_toLin']; exact (Matrix.toLin' Mᵀ).continuous_of_finiteDimensional

theorem measurable_frameRmul (M : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (frameRmul M) := by
  have h := continuous_vecMul M
  exact (h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd)

instance : SFinite frameHaar := by unfold frameHaar; infer_instance

/-! ### Right invariance -/

theorem measurePreserving_vecMul (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : |M.det| = 1) :
    MeasurePreserving (fun r : R2 => r ᵥ* M) volume volume := by
  let L : R2 →ₗ[ℝ] R2 := Matrix.toLin' Mᵀ
  have hL : (fun r : R2 => r ᵥ* M) = L := vecMul_eq_toLin' M
  have hd : LinearMap.det L = M.det := by simp [L, LinearMap.det_toLin', Matrix.det_transpose]
  have hd0 : LinearMap.det L ≠ 0 := by rw [hd]; intro h; rw [h] at hM; simp at hM
  rw [hL]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd0, hd, abs_inv, hM]
  simp

/-- The fibre shift of the row chart under right multiplication. -/
def rowShift (M : Matrix (Fin 2) (Fin 2) ℝ) (r : R2) : ℝ :=
  ((rowPerp r ᵥ* M) 0 * (r ᵥ* M) 0 + (rowPerp r ᵥ* M) 1 * (r ᵥ* M) 1) /
    (rowSq r * rowSq (r ᵥ* M))

theorem measurable_rowShift (M : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (rowShift M) := by
  have h : Measurable (fun r : R2 => r ᵥ* M) := (continuous_vecMul M).measurable
  have h2 := h.comp measurable_rowPerp
  unfold rowShift
  refine Measurable.div ?_ (measurable_rowSq.mul (measurable_rowSq.comp h))
  exact (((measurable_pi_apply 0).comp h2).mul ((measurable_pi_apply 0).comp h)).add
    (((measurable_pi_apply 1).comp h2).mul ((measurable_pi_apply 1).comp h))

theorem frameRmul_frameChart (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (σ : ℝ)
    (p : R2 × ℝ) :
    frameRmul M (frameChart σ p) =
      frameChart (σ * M.det) (p.1 ᵥ* M, p.2 + σ * rowShift M p.1) := by
  obtain ⟨r, s⟩ := p
  simp only [frameRmul, frameChart, Prod.mk.injEq, true_and]
  rw [Matrix.det_fin_two] at hM ⊢
  by_cases hr : r = 0
  · subst hr
    ext j; fin_cases j <;> simp [rowShift, rowPerp, rowSq, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
  have hN : rowSq r ≠ 0 := by
    intro h; apply hr; unfold rowSq at h
    have h0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    have h1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  have hN' : rowSq (r ᵥ* M) ≠ 0 := by
    intro h; apply hN; unfold rowSq at h ⊢
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
    obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    replace h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    replace h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have e0 : r 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by linear_combination M 1 1 * h0 - M 1 0 * h1
    have e1 : r 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by linear_combination M 0 0 * h1 - M 0 1 * h0
    have := (mul_eq_zero.mp e0).resolve_right hM
    have := (mul_eq_zero.mp e1).resolve_right hM
    simp [*]
  unfold rowSq at hN hN'
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hN'
  ext j; fin_cases j <;>
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, rowPerp, rowShift, rowSq]
    field_simp
    ring


theorem measurePreserving_frameShift (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : |M.det| = 1) (σ : ℝ) :
    MeasurePreserving (fun p : R2 × ℝ => (p.1 ᵥ* M, p.2 + σ * rowShift M p.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_vecMul M hM).skew_product (g := fun r s => s + σ * rowShift M r)
    (measurable_snd.add (measurable_const.mul ((measurable_rowShift M).comp measurable_fst)))
    (Filter.Eventually.of_forall fun r => (measurePreserving_add_right volume _).map_eq)

/-- **Right invariance of `frameHaar`**: `D ↦ D M` preserves it whenever `|det M| = 1`. -/
theorem frameHaar_rmul (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : |M.det| = 1) :
    frameHaar.map (frameRmul M) = frameHaar := by
  have hM0 : M.det ≠ 0 := by intro h; rw [h] at hM; simp at hM
  have key : ∀ σ : ℝ, ((volume : Measure (R2 × ℝ)).map (frameChart σ)).map (frameRmul M) =
      (volume : Measure (R2 × ℝ)).map (frameChart (σ * M.det)) := by
    intro σ
    have hT := measurePreserving_frameShift M hM σ
    rw [Measure.map_map (measurable_frameRmul M) (measurable_frameChart σ)]
    have : frameRmul M ∘ frameChart σ =
        frameChart (σ * M.det) ∘ (fun p : R2 × ℝ => (p.1 ᵥ* M, p.2 + σ * rowShift M p.1)) :=
      funext (frameRmul_frameChart M hM0 σ)
    rw [this, ← Measure.map_map (measurable_frameChart _) hT.measurable, hT.map_eq]
  rw [frameHaar, Measure.map_add _ _ (measurable_frameRmul M), key, key]
  rcases (abs_eq (zero_le_one' ℝ)).mp hM with h | h <;> rw [h]
  · simp
  · rw [add_comm]; norm_num

/-! ### Frames of plane operators -/

theorem frameOf_apply (X : PlaneOp) :
    frameOf X = (fun j => X (Pi.single j 1) 0, fun j => X (Pi.single j 1) 1) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [frameOf, LinearMap.toMatrix'_apply]

theorem op_apply_eq (X : PlaneOp) (v : R2) :
    X v = v 0 • X (Pi.single 0 1) + v 1 • X (Pi.single 1 1) := by
  conv_lhs => rw [show v = v 0 • (Pi.single 0 1 : R2) + v 1 • (Pi.single 1 1 : R2) by
    ext i; fin_cases i <;> simp]
  rw [map_add, map_smul, map_smul]

theorem continuous_frameOf : Continuous frameOf := by
  rw [show frameOf = fun X : PlaneOp => ((fun j => X (Pi.single j 1) 0 : R2),
    (fun j => X (Pi.single j 1) 1 : R2)) from funext frameOf_apply]
  exact (continuous_pi fun j => (continuous_apply 0).comp
      (ContinuousLinearMap.apply ℝ R2 (Pi.single j 1 : R2)).continuous).prodMk
    (continuous_pi fun j => (continuous_apply 1).comp
      (ContinuousLinearMap.apply ℝ R2 (Pi.single j 1 : R2)).continuous)

/-- The frame of a composition: `frameOf (X ∘ Y)` is `frameOf X` multiplied on the right by the
matrix of `Y`. -/
theorem frameOf_comp (X Y : PlaneOp) :
    frameOf (X.comp Y) = frameRmul (LinearMap.toMatrix' (Y : R2 →ₗ[ℝ] R2)) (frameOf X) := by
  rw [frameOf_apply, frameOf_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [frameRmul, Matrix.vecMul, dotProduct, LinearMap.toMatrix'_apply,
      op_apply_eq X (Y (Pi.single j 1))] <;> ring

theorem rowCross_frameOf (X : PlaneOp) :
    rowCross (frameOf X).1 (frameOf X).2 = LinearMap.det (X : R2 →ₗ[ℝ] R2) := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]; rfl

/-! ### The pivot chart -/

/-- The pivot chart with pivot `D₁₁`: entries `(D₁₁, D₁₂) = p.1`, `D₂₁ = p.2`, and `D₂₂` fixed
by `det D = σ`. -/
def pivotFrame (σ : ℝ) (p : R2 × ℝ) : RowFrame := (p.1, ![p.2, (σ + p.1 1 * p.2) / p.1 0])

theorem measurable_pivotFrame (σ : ℝ) : Measurable (pivotFrame σ) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact measurable_snd
  · exact (measurable_const.add (((measurable_pi_apply 1).comp measurable_fst).mul
      measurable_snd)).div ((measurable_pi_apply 0).comp measurable_fst)

theorem frameChart_eq_pivotFrame (σ : ℝ) (r : R2) (s : ℝ) (hr : r 0 ≠ 0) :
    frameChart σ (r, s) = pivotFrame σ (r, -(σ / rowSq r) * r 1 + s * r 0) := by
  have hN : r 0 ^ 2 + r 1 ^ 2 ≠ 0 := by positivity
  simp only [frameChart, pivotFrame, Prod.mk.injEq, true_and]
  ext j; fin_cases j
  · simp [rowPerp, rowSq]
  · simp [rowPerp, rowSq]
    field_simp
    ring

theorem pivotFrame_pivot (D : RowFrame) (h0 : D.1 0 ≠ 0) :
    pivotFrame (rowCross D.1 D.2) (D.1, D.2 0) = D := by
  obtain ⟨r, w⟩ := D
  simp only [pivotFrame, Prod.mk.injEq, true_and]
  ext j; fin_cases j
  · simp
  · simp [rowCross]
    field_simp

/-- The part of the pivot chart where the pivot lies in `(1/2, 2)` and the frame lies in `S`. -/
def pivotBand (σ : ℝ) (S : Set RowFrame) : Set (R2 × ℝ) :=
  {p | p.1 0 ∈ Ioo (1 / 2 : ℝ) 2 ∧ pivotFrame σ p ∈ S}

/-- The Haar density `1/|D₁₁|` is at least `1/2` on the pivot band. -/
theorem pivotBand_le (σ : ℝ) {S : Set RowFrame} (hS : MeasurableSet S) :
    volume (pivotBand σ S) ≤ 2 * volume (frameChart σ ⁻¹' S) := by
  have hB : MeasurableSet (pivotBand σ S) :=
    (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_fst)).inter
      (hS.preimage (measurable_pivotFrame σ))
  have hC : MeasurableSet (frameChart σ ⁻¹' S) := hS.preimage (measurable_frameChart σ)
  rw [Measure.volume_eq_prod, Measure.prod_apply hB, Measure.prod_apply hC,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hC)]
  apply lintegral_mono
  intro r
  dsimp only
  by_cases hr : r 0 ∈ Ioo (1 / 2 : ℝ) 2
  · have hpos : 0 < r 0 := by linarith [hr.1]
    have hr0 : r 0 ≠ 0 := hpos.ne'
    let c := -(σ / rowSq r) * r 1
    let Z := {z : ℝ | pivotFrame σ (r, z) ∈ S}
    have h1 : Prod.mk r ⁻¹' pivotBand σ S = Z := by
      ext z; simp only [mem_preimage, pivotBand, Z, mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
    have h2 : Prod.mk r ⁻¹' (frameChart σ ⁻¹' S) = (r 0 * ·) ⁻¹' ((c + ·) ⁻¹' Z) := by
      ext s
      simp only [mem_preimage, Z, mem_ofPred_eq, frameChart_eq_pivotFrame σ r s hr0,
        mul_comm s (r 0), c]
    rw [h1, h2, Real.volume_preimage_mul_left hr0, measure_preimage_add]
    have hinv : (1 / 2 : ℝ) ≤ (r 0)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hr.2.le
    have hge : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal |(r 0)⁻¹| := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_pos (inv_pos.mpr hpos)]
      linarith
    calc volume Z = 1 * volume Z := (one_mul _).symm
      _ ≤ (2 * ENNReal.ofReal |(r 0)⁻¹|) * volume Z := by gcongr
      _ = _ := mul_assoc _ _ _
  · have : Prod.mk r ⁻¹' pivotBand σ S = ∅ := by
      ext z; simp only [mem_preimage, pivotBand, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hr h.1
    rw [this, measure_empty]; exact zero_le

/-! ### The exponential is a local chart at the identity -/

/-- The pivot coordinates `((D₁₁, D₁₂), D₂₁)` of a plane operator, as a continuous linear map. -/
def pivotOp : PlaneOp →L[ℝ] Params :=
  (ContinuousLinearMap.pi fun j : Fin 2 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.apply ℝ R2 (Pi.single j 1 : R2))).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (ContinuousLinearMap.apply ℝ R2 (Pi.single 0 1 : R2)))

theorem pivotOp_apply (X : PlaneOp) : pivotOp X = ((frameOf X).1, (frameOf X).2 0) := by
  rw [frameOf_apply]; rfl

theorem pivotOp_traceless (e : Params) : pivotOp (traceless e) = e := by
  rw [pivotOp_apply, frameOf_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [traceless_apply]
  · simp [traceless_apply]

private theorem continuous_exp_plane : Continuous (NormedSpace.exp : PlaneOp → PlaneOp) :=
  continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

theorem exp_pivot_local : ∃ V ∈ 𝓝 (0 : Params), ∀ B : Set Params,
    volume (V ∩ (fun e => pivotOp (NormedSpace.exp (traceless e))) ⁻¹' B) ≤ 2 * volume B := by
  have : (volume : Measure Params).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  let F := fun e => pivotOp (NormedSpace.exp (traceless e))
  let A : Params →L[ℝ] Params := ContinuousLinearMap.id ℝ Params
  have hstrict : HasStrictFDerivAt F A 0 := by
    have h₀ : HasStrictFDerivAt (NormedSpace.exp : PlaneOp → PlaneOp)
        (1 : PlaneOp →L[ℝ] PlaneOp) (traceless 0) := by
      simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := PlaneOp))
    have h := pivotOp.hasStrictFDerivAt.comp (0 : Params) (h₀.comp 0 traceless.hasStrictFDerivAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    simp [A, pivotOp_traceless]
  have hA : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    have : A.det = 1 := by simp [A, ContinuousLinearMap.det]
    rw [this]; norm_num
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det (volume : Measure Params) A hA).and
    self_mem_nhdsWithin).exists
  obtain ⟨V, hV, happrox⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hδpos)
  refine ⟨V, hV, fun B => ?_⟩
  have h := hδ (V ∩ F ⁻¹' B) F (happrox.mono_set inter_subset_left)
  have him : F '' (V ∩ F ⁻¹' B) ⊆ B := by rintro _ ⟨e, he, rfl⟩; exact he.2
  calc volume (V ∩ F ⁻¹' B) = 2 * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * volume (V ∩ F ⁻¹' B)) := by
        rw [← mul_assoc]; norm_num [ENNReal.mul_inv_cancel]
    _ ≤ 2 * volume B := by gcongr; exact h.trans (measure_mono him)


theorem frameHaar_apply {S : Set RowFrame} (hS : MeasurableSet S) :
    frameHaar S = volume (frameChart 1 ⁻¹' S) + volume (frameChart (-1) ⁻¹' S) := by
  rw [frameHaar, add_apply, Measure.map_apply (measurable_frameChart 1) hS,
    Measure.map_apply (measurable_frameChart (-1)) hS]

/-- Near the identity, `e ↦ exp(E(e))` has density at most `4` against `frameHaar`. -/
theorem exp_frame_local : ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : Set RowFrame, MeasurableSet S →
    volume (Metric.ball (0 : Params) ρ ∩
      (fun e => frameOf (NormedSpace.exp (traceless e))) ⁻¹' S) ≤ 4 * frameHaar S := by
  obtain ⟨V, hV, hVB⟩ := exp_pivot_local
  have hcont : Continuous (fun e : Params => (pivotOp (NormedSpace.exp (traceless e))).1 0) :=
    (continuous_apply 0).comp (continuous_fst.comp
      (pivotOp.continuous.comp (continuous_exp_plane.comp traceless.continuous)))
  have hU : (fun e : Params => (pivotOp (NormedSpace.exp (traceless e))).1 0) ⁻¹'
      Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (0 : Params) := by
    apply hcont.continuousAt.preimage_mem_nhds
    apply Ioo_mem_nhds <;> norm_num [pivotOp_apply, frameOf_apply, NormedSpace.exp_zero]
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hU)
  refine ⟨ρ, hρ, fun S hS => ?_⟩
  let F := fun e : Params => pivotOp (NormedSpace.exp (traceless e))
  have hsub : Metric.ball (0 : Params) ρ ∩
      (fun e => frameOf (NormedSpace.exp (traceless e))) ⁻¹' S ⊆
      V ∩ F ⁻¹' (pivotBand 1 S ∪ pivotBand (-1) S) := by
    intro e ⟨he, hS'⟩
    have hVU := hball he
    refine ⟨hVU.1, ?_⟩
    set D := frameOf (NormedSpace.exp (traceless e)) with hD
    have hF : F e = (D.1, D.2 0) := pivotOp_apply _
    have hpiv : D.1 0 ∈ Ioo (1 / 2 : ℝ) 2 := by
      have := hVU.2; simp only [mem_preimage] at this; rwa [pivotOp_apply] at this
    have hdet : |rowCross D.1 D.2| = 1 := by
      rw [hD, rowCross_frameOf]; exact abs_det_exp_traceless e
    have hD' : pivotFrame (rowCross D.1 D.2) (D.1, D.2 0) ∈ S := by
      rw [pivotFrame_pivot D (by linarith [hpiv.1] : D.1 0 ≠ 0).symm.symm]; exact hS'
    simp only [mem_preimage, hF]
    rcases (abs_eq (zero_le_one' ℝ)).mp hdet with h | h
    · left; exact ⟨hpiv, by rw [← h]; exact hD'⟩
    · right; exact ⟨hpiv, by rw [← h]; exact hD'⟩
  calc _ ≤ volume (V ∩ F ⁻¹' (pivotBand 1 S ∪ pivotBand (-1) S)) := measure_mono hsub
    _ ≤ 2 * volume (pivotBand 1 S ∪ pivotBand (-1) S) := hVB _
    _ ≤ 2 * (volume (pivotBand 1 S) + volume (pivotBand (-1) S)) := by
        gcongr; exact measure_union_le _ _
    _ ≤ 2 * (2 * volume (frameChart 1 ⁻¹' S) + 2 * volume (frameChart (-1) ⁻¹' S)) := by
        gcongr
        · exact pivotBand_le 1 hS
        · exact pivotBand_le (-1) hS
    _ = 4 * frameHaar S := by rw [frameHaar_apply hS]; ring

private theorem matrixBox_norm_le {e : Params} (he : e ∈ matrixBox) : ‖e‖ ≤ 1 := by
  change e.1 ∈ coefSquare ∧ e.2 ∈ Icc (-1 : ℝ) 1 at he
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun i => abs_le.mpr ⟨he.1.1 i, he.1.2 i⟩, abs_le.mpr he.2⟩

/-- **The random matrix `exp(d E)` has density `≤ C |d|⁻³` against Haar measure.** -/
theorem exp_frame_law : ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, d ≠ 0 → |d| ≤ d₀ →
    matrixLaw.map (fun e => frameOf (NormedSpace.exp (d • traceless e))) ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹) • frameHaar := by
  have : (volume : Measure Params).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  obtain ⟨ρ, hρ, hloc⟩ := exp_frame_local
  refine ⟨4, ρ / 2, by positivity, fun d hd hsmall => ?_⟩
  let G := fun e : Params => frameOf (NormedSpace.exp (traceless e))
  have hG : Continuous G := continuous_frameOf.comp (continuous_exp_plane.comp traceless.continuous)
  have hfun : (fun e => frameOf (NormedSpace.exp (d • traceless e))) = fun e => G (d • e) := by
    funext e; simp only [G, traceless.map_smul]
  rw [hfun]
  have hm : Measurable (fun e : Params => G (d • e)) :=
    hG.measurable.comp (measurable_const_smul d)
  apply Measure.le_iff.mpr
  intro S hS
  have hsub : (fun e : Params => G (d • e)) ⁻¹' S ∩ matrixBox ⊆
      (d • ·) ⁻¹' (Metric.ball (0 : Params) ρ ∩ G ⁻¹' S) := by
    intro e he
    have hbn := matrixBox_norm_le he.2
    have hnorm : ‖d • e‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |d| * ‖e‖ ≤ |d| * 1 := by gcongr
        _ < ρ := by linarith
    exact ⟨by simpa [Metric.mem_ball] using hnorm, he.1⟩
  have hl : matrixLaw ≤ volume.restrict matrixBox := by
    intro D
    apply mul_le_of_le_one_left' (a := (volume.restrict matrixBox) D)
    norm_num [ENNReal.inv_le_one]
  apply (Measure.map_mono hl hm S).trans
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
  apply (measure_mono hsub).trans
  rw [Measure.addHaar_preimage_smul (volume : Measure Params) hd]
  refine (mul_le_mul_right (hloc S hS) _).trans_eq ?_
  simp only [Params, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, abs_inv, abs_pow, smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The endpoint may depend on the matrix; a conditional bound in the translation variable and a
marginal bound for the matrix give the joint bound (as in `AffineDensity.joint_domination`). -/
private theorem joint_domination_frame {T U X Y : Type*} [MeasurableSpace T] [MeasurableSpace U]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure T) (ν : Measure U) [SFinite ν]
    (mx : Measure X) (my : Measure Y) [SFinite mx] [SFinite my]
    (f : T → U → X) (v : T → Y) (hf : Measurable (fun p : T × U => f p.1 p.2))
    (hv : Measurable v)
    {c C : ℝ≥0∞} (hcond : ∀ t, ν.map (f t) ≤ c • mx) (hmarg : μ.map v ≤ C • my) :
    (μ.prod ν).map (fun p => (f p.1 p.2, v p.1)) ≤ (c * C) • mx.prod my := by
  apply Measure.le_iff.mpr
  intro B hB
  let sectionMass := fun y : Y => mx ((fun x => (x, y)) ⁻¹' B)
  have hsec : Measurable sectionMass := measurable_measure_prodMk_right hB
  have hprod : Measurable (fun p : T × U => (f p.1 p.2, v p.1)) :=
    hf.prodMk (hv.comp measurable_fst)
  rw [Measure.map_apply hprod hB, Measure.prod_apply (hprod hB)]
  calc
    _ ≤ ∫⁻ t, c * sectionMass (v t) ∂μ := by
      apply lintegral_mono
      intro t
      let A := (fun x => (x, v t)) ⁻¹' B
      have hA : MeasurableSet A := (measurable_id.prodMk measurable_const) hB
      have hft : Measurable (f t) := hf.comp (measurable_const.prodMk measurable_id)
      change ν (f t ⁻¹' A) ≤ c * mx A
      rw [← Measure.map_apply hft hA]
      exact hcond t A
    _ = c * ∫⁻ y, sectionMass y ∂μ.map v := by
      rw [lintegral_const_mul c (show Measurable (fun t => sectionMass (v t)) from hsec.comp hv),
        lintegral_map hsec hv]
    _ ≤ c * ∫⁻ y, sectionMass y ∂C • my := by
      gcongr
    _ = _ := by
      rw [lintegral_smul_measure, smul_apply, Measure.prod_apply_symm hB]
      exact (mul_assoc ..).symm

/-- The frame marginal with an input frame `D_in`: by right invariance the bound of
`exp_frame_law` persists. -/
theorem exp_frame_law_input : ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, d ≠ 0 → |d| ≤ d₀ →
    ∀ Din : PlaneOp, |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
    matrixLaw.map (fun e => frameOf ((NormedSpace.exp (d • traceless e)).comp Din)) ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹) • frameHaar := by
  obtain ⟨C, d₀, hd₀, hC⟩ := exp_frame_law
  refine ⟨C, d₀, hd₀, fun d hd hdd Din hDin => ?_⟩
  let Mi := LinearMap.toMatrix' (Din : R2 →ₗ[ℝ] R2)
  have hMi : |Mi.det| = 1 := by simp only [Mi, LinearMap.det_toMatrix']; exact hDin
  have hm : Measurable (fun e : Params => frameOf (NormedSpace.exp (d • traceless e))) :=
    (continuous_frameOf.comp (continuous_exp_plane.comp
      (traceless.continuous.const_smul d))).measurable
  have hfun : (fun e => frameOf ((NormedSpace.exp (d • traceless e)).comp Din)) =
      frameRmul Mi ∘ (fun e => frameOf (NormedSpace.exp (d • traceless e))) := by
    funext e; exact frameOf_comp _ _
  rw [hfun, ← Measure.map_map (measurable_frameRmul Mi) hm]
  calc _ ≤ (((C : ℝ≥0∞) * ENNReal.ofReal (|d| ^ 3)⁻¹) • frameHaar).map (frameRmul Mi) :=
        Measure.map_mono (hC d hd hdd) (measurable_frameRmul Mi)
    _ = _ := by
        rw [Measure.map_smul _ (measurable_frameRmul Mi).aemeasurable, frameHaar_rmul Mi hMi]

private theorem frame_const_le (K : ℝ≥0) (A D : ℝ≥0∞) :
    ((4 : ℝ≥0∞)⁻¹ * A) * ((K : ℝ≥0∞) * D) ≤ ((K + 1 : ℝ≥0) : ℝ≥0∞) * A * D := by
  calc ((4 : ℝ≥0∞)⁻¹ * A) * ((K : ℝ≥0∞) * D)
        = (4 : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * A * D) := by ring
    _ ≤ 1 * (((K + 1 : ℝ≥0) : ℝ≥0∞) * A * D) := by
        gcongr
        · exact ENNReal.inv_le_one.mpr (by norm_num)
        · exact_mod_cast le_self_add
    _ = _ := one_mul _

private theorem frame_smul_mono {α : Type*} [MeasurableSpace α] {c c' : ℝ≥0∞} (h : c ≤ c')
    (μ : Measure α) : c • μ ≤ c' • μ := by
  intro B
  simp only [smul_apply, smul_eq_mul]
  gcongr

/-- **`lem:affine` (3), forward factor.** There are `C > 0` and `d₀ > 0` such that for
`0 < |d| ≤ d₀`, `a > 0`, any `u` and any input frame `D_in` with `|det D_in| = 1`, the joint law
of the endpoint `exp(d E(e)) u + a b` and the transported frame `exp(d E(e)) ∘ D_in` (in rows),
with `(e, b)` uniform on `[-1,1]³ × [-1,1]²`, is at most `C a⁻² |d|⁻³` times `m ⊗ H`. -/
theorem frame_density_forward :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ (u : R2) (Din : PlaneOp), |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp (d • traceless z.1) u + a • z.2,
            frameOf ((NormedSpace.exp (d • traceless z.1)).comp Din))) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹) •
          (volume : Measure R2).prod frameHaar := by
  obtain ⟨K, d₀, hd₀, hK⟩ := exp_frame_law_input
  refine ⟨K + 1, by positivity, d₀, hd₀, fun a d ha hd hdd u Din hDin => ?_⟩
  have hf : Measurable (fun p : Params × R2 => NormedSpace.exp (d • traceless p.1) u + a • p.2) :=
    (((continuous_exp_plane.comp ((traceless.continuous.comp continuous_fst).const_smul d)).clm_apply
      continuous_const).add (continuous_snd.const_smul a)).measurable
  have hv : Measurable (fun e : Params => frameOf ((NormedSpace.exp (d • traceless e)).comp Din)) :=
    (continuous_frameOf.comp ((continuous_exp_plane.comp
      (traceless.continuous.const_smul d)).clm_comp continuous_const)).measurable
  have h := joint_domination_frame matrixLaw translationLaw volume frameHaar
    (fun e b => NormedSpace.exp (d • traceless e) u + a • b)
    (fun e => frameOf ((NormedSpace.exp (d • traceless e)).comp Din)) hf hv
    (fun e => point_density_exp_forward d e u ha) (hK d (abs_pos.mp hd) hdd Din hDin)
  exact h.trans (frame_smul_mono (frame_const_le K _ _) _)

/-- **`lem:affine` (3), inverse factor** `u ↦ exp(-d E(e)) (u - a b)`, frame
`exp(-d E(e)) ∘ D_in`: the same bound as `frame_density_forward`. -/
theorem frame_density_inverse :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < |d| → |d| ≤ d₀ →
      ∀ (u : R2) (Din : PlaneOp), |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
      (matrixLaw.prod translationLaw).map (fun z : Params × R2 =>
          (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
            frameOf ((NormedSpace.exp ((-d) • traceless z.1)).comp Din))) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹) •
          (volume : Measure R2).prod frameHaar := by
  obtain ⟨K, d₀, hd₀, hK⟩ := exp_frame_law_input
  refine ⟨K + 1, by positivity, d₀, hd₀, fun a d ha hd hdd u Din hDin => ?_⟩
  have hf : Measurable
      (fun p : Params × R2 => NormedSpace.exp ((-d) • traceless p.1) (u - a • p.2)) :=
    ((continuous_exp_plane.comp ((traceless.continuous.comp continuous_fst).const_smul (-d))).clm_apply
      (continuous_const.sub (continuous_snd.const_smul a))).measurable
  have hv : Measurable
      (fun e : Params => frameOf ((NormedSpace.exp ((-d) • traceless e)).comp Din)) :=
    (continuous_frameOf.comp ((continuous_exp_plane.comp
      (traceless.continuous.const_smul (-d))).clm_comp continuous_const)).measurable
  have hd' : -d ≠ 0 := neg_ne_zero.mpr (abs_pos.mp hd)
  have hdd' : |-d| ≤ d₀ := by rwa [abs_neg]
  have h := joint_domination_frame matrixLaw translationLaw volume frameHaar
    (fun e b => NormedSpace.exp ((-d) • traceless e) (u - a • b))
    (fun e => frameOf ((NormedSpace.exp ((-d) • traceless e)).comp Din)) hf hv
    (fun e => point_density_exp_inverse d e u ha) (hK (-d) hd' hdd' Din hDin)
  rw [abs_neg] at h
  exact h.trans (frame_smul_mono (frame_const_le K _ _) _)


/-! ### Boxes have Haar mass `O(δ³)` -/

/-- One determinant level: a `δ`-box whose second row is bounded by `R` has chart mass
`≤ δ² · 2Rδ`. -/
theorem frameChart_box_le (σ : ℝ) (hσ : |σ| = 1) (c₁ c₂ : R2) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ w ∈ Icc c₂ (c₂ + fun _ => δ), ∀ j, |w j| ≤ R) :
    volume (frameChart σ ⁻¹' (Icc c₁ (c₁ + fun _ => δ) ×ˢ Icc c₂ (c₂ + fun _ => δ))) ≤
      ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (2 * R * δ) := by
  set B₁ : Set R2 := Icc c₁ (c₁ + fun _ => δ)
  set B₂ : Set R2 := Icc c₂ (c₂ + fun _ => δ)
  have hC : MeasurableSet (frameChart σ ⁻¹' (B₁ ×ˢ B₂)) :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage (measurable_frameChart σ)
  rw [Measure.volume_eq_prod, Measure.prod_apply hC]
  have hB₁ : volume B₁ = ENNReal.ofReal (δ ^ 2) := by
    rw [Real.volume_Icc_pi]
    simp [← ENNReal.ofReal_mul hδ, sq]
  have hne0 : ∀ᵐ r ∂(volume : Measure R2), r ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hae : ∀ᵐ r ∂(volume : Measure R2),
      volume (Prod.mk r ⁻¹' (frameChart σ ⁻¹' (B₁ ×ˢ B₂))) ≤
        B₁.indicator (fun _ => ENNReal.ofReal (2 * R * δ)) r := by
    filter_upwards [hne0] with r hr
    by_cases hr1 : r ∈ B₁
    · rw [indicator_of_mem hr1]
      let w : ℝ → R2 := fun s => (σ / rowSq r) • rowPerp r + s • r
      have hsec : Prod.mk r ⁻¹' (frameChart σ ⁻¹' (B₁ ×ˢ B₂)) = {s | w s ∈ B₂} := by
        ext s; simp only [mem_preimage, frameChart, mem_prod, mem_ofPred_eq, w]
        exact ⟨fun h => h.2, fun h => ⟨hr1, h⟩⟩
      rw [hsec]
      rcases Set.eq_empty_or_nonempty {s | w s ∈ B₂} with hemp | ⟨s₀, hs₀⟩
      · rw [hemp, measure_empty]; exact zero_le
      have hN : r 0 ^ 2 + r 1 ^ 2 ≠ 0 := by
        intro h; apply hr
        have h0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
        have h1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
        ext i; fin_cases i <;> simp [h0, h1]
      have hcross : rowCross r (w s₀) = σ := by
        simp only [rowCross, w, rowPerp, rowSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
        ring
      have hb := hbound _ hs₀
      have key : 1 ≤ |r 0| * R + |r 1| * R := by
        have h1 : |rowCross r (w s₀)| = 1 := by rw [hcross, hσ]
        unfold rowCross at h1
        calc (1 : ℝ) = |r 0 * w s₀ 1 - r 1 * w s₀ 0| := h1.symm
          _ ≤ |r 0 * w s₀ 1| + |r 1 * w s₀ 0| := abs_sub _ _
          _ = |r 0| * |w s₀ 1| + |r 1| * |w s₀ 0| := by rw [abs_mul, abs_mul]
          _ ≤ |r 0| * R + |r 1| * R := by gcongr; exacts [hb 1, hb 0]
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, 1 ≤ |r i| * (2 * R) := by
        by_cases h0 : 1 ≤ |r 0| * (2 * R)
        · exact ⟨0, h0⟩
        · exact ⟨1, by push Not at h0; nlinarith⟩
      have hri : 0 < |r i| := by
        rcases (abs_nonneg (r i)).lt_or_eq with h | h
        · exact h
        · rw [← h] at hi; norm_num at hi
      let k := (σ / rowSq r) * rowPerp r i
      have hsub : {s | w s ∈ B₂} ⊆
          (r i * ·) ⁻¹' ((k + ·) ⁻¹' Icc (c₂ i) (c₂ i + δ)) := by
        intro s hs
        have h := hs
        simp only [mem_ofPred_eq, B₂, mem_Icc] at h
        simp only [mem_preimage, mem_Icc]
        have e : k + r i * s = w s i := by
          simp only [w, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact ⟨h.1 i, by simpa using h.2 i⟩
      calc volume {s | w s ∈ B₂}
          ≤ volume ((r i * ·) ⁻¹' ((k + ·) ⁻¹' Icc (c₂ i) (c₂ i + δ))) := measure_mono hsub
        _ = ENNReal.ofReal |(r i)⁻¹| * ENNReal.ofReal δ := by
          rw [Real.volume_preimage_mul_left (abs_pos.mp hri), measure_preimage_add,
            Real.volume_Icc]
          congr 2; ring
        _ = ENNReal.ofReal (|r i|⁻¹ * δ) := by
          rw [abs_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
        _ ≤ ENNReal.ofReal (2 * R * δ) := by
          apply ENNReal.ofReal_le_ofReal
          have : |r i|⁻¹ ≤ 2 * R := by
            rw [inv_le_iff_one_le_mul₀ hri]; linarith
          nlinarith
    · rw [indicator_of_notMem hr1]
      have : Prod.mk r ⁻¹' (frameChart σ ⁻¹' (B₁ ×ˢ B₂)) = ∅ := by
        ext s
        simp only [mem_preimage, frameChart, mem_prod, mem_empty_iff_false, iff_false]
        exact fun h => hr1 h.1
      rw [this, measure_empty]
  calc ∫⁻ r, volume (Prod.mk r ⁻¹' (frameChart σ ⁻¹' (B₁ ×ˢ B₂)))
      ≤ ∫⁻ r, B₁.indicator (fun _ => ENNReal.ofReal (2 * R * δ)) r := lintegral_mono_ae hae
    _ = ENNReal.ofReal (2 * R * δ) * volume B₁ := lintegral_indicator_const measurableSet_Icc _
    _ = _ := by rw [hB₁, mul_comm]

/-- **Boxes of side `δ` have Haar mass `≤ 4 R δ³`** (`lem:tuple`): here the box is
`[c₁, c₁ + δ] × [c₂, c₂ + δ]` in the two rows, and its second row is bounded by `R`. -/
theorem frameHaar_box_le (c₁ c₂ : R2) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hbound : ∀ w ∈ Icc c₂ (c₂ + fun _ => δ), ∀ j, |w j| ≤ R) :
    frameHaar (Icc c₁ (c₁ + fun _ => δ) ×ˢ Icc c₂ (c₂ + fun _ => δ)) ≤
      ENNReal.ofReal (4 * R * δ ^ 3) := by
  rw [frameHaar_apply (measurableSet_Icc.prod measurableSet_Icc)]
  calc _ ≤ ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (2 * R * δ) +
        ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (2 * R * δ) := by
        gcongr
        · exact frameChart_box_le 1 (by norm_num) c₁ c₂ hδ hbound
        · exact frameChart_box_le (-1) (by norm_num) c₁ c₂ hδ hbound
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring


/-! ### Left invariance, via the pivot chart and transposition -/

/-- The Haar measure in the pivot chart `(D₁₁, D₁₂, D₂₁)` on determinant level `σ`: density
`1/|D₁₁|` (`H` of the paper, L535). -/
def pivotHaar (σ : ℝ) : Measure RowFrame :=
  ((volume : Measure (R2 × ℝ)).withDensity (fun p => ENNReal.ofReal |p.1 0|⁻¹)).map (pivotFrame σ)

theorem ae_first_ne_zero : ∀ᵐ r ∂(volume : Measure R2), r 0 ≠ 0 := by
  have h : (volume : Measure R2) {r | r 0 = 0} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 0
  exact measure_eq_zero_iff_ae_notMem.mp h |>.mono fun r hr => hr

private theorem measurable_pivotDensity :
    Measurable (fun p : R2 × ℝ => ENNReal.ofReal |p.1 0|⁻¹) := by
  have h0 : Measurable (fun p : R2 × ℝ => p.1 0) := (measurable_pi_apply 0).comp measurable_fst
  exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp h0).inv)

/-- On each determinant level the row chart and the pivot chart give the same measure. -/
theorem frameChart_map_eq (σ : ℝ) :
    (volume : Measure (R2 × ℝ)).map (frameChart σ) = pivotHaar σ := by
  ext S hS
  have hC : MeasurableSet (frameChart σ ⁻¹' S) := hS.preimage (measurable_frameChart σ)
  have hT : MeasurableSet (pivotFrame σ ⁻¹' S) := hS.preimage (measurable_pivotFrame σ)
  rw [Measure.map_apply (measurable_frameChart σ) hS, pivotHaar,
    Measure.map_apply (measurable_pivotFrame σ) hS, withDensity_apply _ hT,
    ← lintegral_indicator hT, Measure.volume_eq_prod, Measure.prod_apply hC,
    lintegral_prod _ ((measurable_pivotDensity.indicator hT).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_first_ne_zero] with r hr0
  have hind : (fun z : ℝ => (pivotFrame σ ⁻¹' S).indicator
      (fun p : R2 × ℝ => ENNReal.ofReal |p.1 0|⁻¹) (r, z)) =
      (Prod.mk r ⁻¹' (pivotFrame σ ⁻¹' S)).indicator (fun _ => ENNReal.ofReal |r 0|⁻¹) := by
    funext z
    by_cases hz : (r, z) ∈ pivotFrame σ ⁻¹' S
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.mk r ⁻¹' (pivotFrame σ ⁻¹' S) from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.mk r ⁻¹' (pivotFrame σ ⁻¹' S) from hz)]
  rw [hind, lintegral_indicator_const (measurable_prodMk_left hT)]
  let c := -(σ / rowSq r) * r 1
  have h2 : Prod.mk r ⁻¹' (frameChart σ ⁻¹' S) =
      (r 0 * ·) ⁻¹' ((c + ·) ⁻¹' (Prod.mk r ⁻¹' (pivotFrame σ ⁻¹' S))) := by
    ext s
    simp only [mem_preimage, frameChart_eq_pivotFrame σ r s hr0, mul_comm s (r 0), c]
  rw [h2, Real.volume_preimage_mul_left hr0, measure_preimage_add, abs_inv]

/-- `frameHaar` in pivot coordinates. -/
theorem frameHaar_eq_pivot : frameHaar = pivotHaar 1 + pivotHaar (-1) := by
  rw [frameHaar, frameChart_map_eq, frameChart_map_eq]

/-- Transposition of a frame given by rows. -/
def frameT (D : RowFrame) : RowFrame := (![D.1 0, D.2 0], ![D.1 1, D.2 1])

theorem measurable_frameT : Measurable frameT := by
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_) <;>
    fin_cases i <;> simp <;> fun_prop

/-- The swap `D₁₂ ↔ D₂₁` of pivot coordinates, as a linear map. -/
def pivotSwap : Params →ₗ[ℝ] Params where
  toFun p := (![p.1 0, p.2], p.1 1)
  map_add' p q := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> simp
  map_smul' c p := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> simp

theorem pivotSwap_involutive (p : Params) : pivotSwap (pivotSwap p) = p := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

theorem measurePreserving_pivotSwap :
    MeasurePreserving pivotSwap (volume : Measure Params) volume := by
  have : (volume : Measure Params).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have hsq : LinearMap.det pivotSwap * LinearMap.det pivotSwap = 1 := by
    rw [← LinearMap.det_comp]
    have : pivotSwap ∘ₗ pivotSwap = LinearMap.id := LinearMap.ext pivotSwap_involutive
    rw [this, LinearMap.det_id]
  have habs : |LinearMap.det pivotSwap| = 1 := by
    have h4 : |LinearMap.det pivotSwap| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h4
  have hd0 : LinearMap.det pivotSwap ≠ 0 := by intro h; rw [h] at habs; simp at habs
  refine ⟨pivotSwap.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd0, abs_inv, habs]
  simp

theorem pivotFrame_pivotSwap (σ : ℝ) (p : Params) :
    pivotFrame σ (pivotSwap p) = frameT (pivotFrame σ p) := by
  simp only [pivotFrame, frameT, pivotSwap, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [mul_comm]

theorem pivotHaar_frameT (σ : ℝ) : (pivotHaar σ).map frameT = pivotHaar σ := by
  let f := fun p : R2 × ℝ => ENNReal.ofReal |p.1 0|⁻¹
  have hP := measurePreserving_pivotSwap
  have hf : f ∘ pivotSwap = f := by funext p; rfl
  have hρ : ((volume : Measure (R2 × ℝ)).withDensity f).map pivotSwap =
      (volume : Measure (R2 × ℝ)).withDensity f := by
    ext T hT
    rw [Measure.map_apply hP.measurable hT, withDensity_apply _ (hP.measurable hT),
      withDensity_apply _ hT, ← lintegral_indicator (hP.measurable hT),
      ← lintegral_indicator hT, ← hP.lintegral_comp (measurable_pivotDensity.indicator hT)]
    apply lintegral_congr
    intro p
    by_cases hp : pivotSwap p ∈ T
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ pivotSwap ⁻¹' T from hp)]; rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ pivotSwap ⁻¹' T from hp)]
  rw [pivotHaar, Measure.map_map measurable_frameT (measurable_pivotFrame σ)]
  have hcomp : frameT ∘ pivotFrame σ = pivotFrame σ ∘ pivotSwap :=
    funext fun p => (pivotFrame_pivotSwap σ p).symm
  rw [hcomp, ← Measure.map_map (measurable_pivotFrame σ) hP.measurable, hρ]

/-- `frameHaar` is invariant under transposition. -/
theorem frameHaar_frameT : frameHaar.map frameT = frameHaar := by
  rw [frameHaar_eq_pivot, Measure.map_add _ _ measurable_frameT, pivotHaar_frameT,
    pivotHaar_frameT]

/-- Left multiplication of a frame (given by rows) by a matrix `A`. -/
def frameLmul (A : Matrix (Fin 2) (Fin 2) ℝ) (D : RowFrame) : RowFrame :=
  (A 0 0 • D.1 + A 0 1 • D.2, A 1 0 • D.1 + A 1 1 • D.2)

theorem frameLmul_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frameLmul A = frameT ∘ frameRmul Aᵀ ∘ frameT := by
  funext D
  simp only [frameLmul, frameT, frameRmul, comp_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- **Left invariance of `frameHaar`**: `D ↦ A D` preserves it whenever `|det A| = 1`. -/
theorem frameHaar_lmul (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : |A.det| = 1) :
    frameHaar.map (frameLmul A) = frameHaar := by
  have hAt : |Aᵀ.det| = 1 := by rwa [Matrix.det_transpose]
  rw [frameLmul_eq, ← Measure.map_map measurable_frameT
      ((measurable_frameRmul Aᵀ).comp measurable_frameT),
    ← Measure.map_map (measurable_frameRmul Aᵀ) measurable_frameT, frameHaar_frameT,
    frameHaar_rmul Aᵀ hAt, frameHaar_frameT]

/-- The frame of a composition, as a left multiplication. -/
theorem frameOf_comp_left (X Y : PlaneOp) :
    frameOf (X.comp Y) = frameLmul (LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2)) (frameOf Y) := by
  rw [frameOf_comp, frameOf_apply, frameOf_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [frameRmul, frameLmul, Matrix.vecMul, dotProduct, LinearMap.toMatrix'_apply]


theorem measurePreserving_frameLmul (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : |A.det| = 1) :
    MeasurePreserving (frameLmul A) frameHaar frameHaar := by
  refine ⟨?_, frameHaar_lmul A hA⟩
  rw [frameLmul_eq]
  exact measurable_frameT.comp ((measurable_frameRmul Aᵀ).comp measurable_frameT)

theorem measurePreserving_frameRmul (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : |M.det| = 1) :
    MeasurePreserving (frameRmul M) frameHaar frameHaar :=
  ⟨measurable_frameRmul M, frameHaar_rmul M hM⟩

/-- A fixed conservative suffix `V` acts on (point, frame) by `(y, D) ↦ (V y, D_y V · D)`; it
preserves `m ⊗ H` (L541–543), so it preserves the bound of `lem:affine` (3)
(use with `law_after_suffix`). -/
theorem measurePreserving_point_frame {f : R2 → R2}
    (hf : MeasurePreserving f volume volume) (A : R2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : Measurable (fun z : R2 × RowFrame => frameLmul (A z.1) z.2))
    (hdet : ∀ y, |(A y).det| = 1) :
    MeasurePreserving (fun z : R2 × RowFrame => (f z.1, frameLmul (A z.1) z.2))
      ((volume : Measure R2).prod frameHaar) ((volume : Measure R2).prod frameHaar) :=
  preserving_fiber_volume frameHaar hf (fun y D => frameLmul (A y) D) hA
    (fun y => measurePreserving_frameLmul (A y) (hdet y))

end TorusEoA

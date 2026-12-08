import TorusEoA.DeleteProb
import TorusEoA.DeleteMargin
import TorusEoA.AffineDensity

/-!
# Excluding contraction of a prescribed line by a fixed tuple (`lem:short`, partial)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:short`, L831–857. For a designated use of a size-`s` factor `K` whose input vector has
length `≥ ρ`, the probability that the terminal vector of the path has length `≤ ε₀` is at most
`C a_s⁻² d_s⁻³ ρ⁻² ε₀²` (with an absolute `C`). The fixed suffix `V` acts on (point, vector)
by `(y, u) ↦ (V y, D_y V u)` with `|det D_y V| = 1`, so each fibre of the terminal test has
volume `(2ε₀)²`.

## Main results

* `volume_fibre_test`: the Lebesgue measure of `{(y, u) : y ∈ B, ‖M_y u‖ ≤ ε₀}` is
  `vol B · (2ε₀)²` when every `M_y` has `|det M_y| = 1` (sup norm).
* `exists_exp_bound`: `‖exp(d E(e))‖ ≤ R₀` for `e ∈ [−1,1]³`, `|d| ≤ 1`.
* `affine_terminal_test_le`: **the single-factor terminal-vector test** (`lem:affine` (2)
  followed by a frozen area-preserving suffix): for the forward affine factor
  `u ↦ exp(d E(e)) u + a b` with input point `u` (`‖u‖ ≤ 1`) and input vector `w ≠ 0`, and any
  continuous field `M` of determinant-one maps (the suffix derivative), the coefficient law of
  `‖M(endpoint) (exp(d E(e)) w)‖ ≤ ε₀` is at most `C a⁻² d⁻³ ‖w‖⁻² ε₀²`.
* `delete_prob_pi_test`: `lem:delete` with a product test: if every comparison law gives its
  coordinate test mass `≤ c i`, uniformly in the frozen parameters, the probability of the event
  and the joint test is at most `∏ c i`. This is how `q` paths with distinct designated factors
  multiply (step 2 of `lem:short`).
* `factorLaw_map_toEB`: `factorLaw` in the coordinates `(e, b)` is `matrixLaw ⊗ translationLaw`;
  `exp_tracelessMat_mulVec`: the matrix exponential of `factorAffine` is the plane operator
  `exp(d E(e))` of `AffineDensity.lean`.
* `factor_terminal_test_le`: the single-factor test for the scheme's `factorAffine` under
  `factorLaw`, with an arbitrary conservative suffix `V`.
* `short_product_bound`: **steps 1–2 of `lem:short`** in comparison form: `q` designated
  factors with frozen input points, input vectors (length `≥ ρ_i`) and suffixes give
  probability `≤ ∏ C a_i⁻² d_i⁻³ ρ_i⁻² ε₀²`.

## Not yet formalized

* Instantiating the comparison hypothesis of `short_product_bound` from
  `delete_pointwise_of_far` (lift of the input of `K_i` to the core, locality of `fderiv`,
  the frozen data `frozenU`/`frozenV`), the lower bound `L^{-(t+1)}` on the input vector, and
  measurability of the event and of the terminal vector in the parameters. For `q ≥ 2` the
  frozen data of path `k` must also not depend on the other designated factors; this needs a
  multi-factor version of `delete_pointwise` (or resetting them on far paths).
* The union bound over lists (step 3) and the asymptotic estimate.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TorusEoA

/-! ### The fibre volume of the terminal test -/

/-- **The fibres of the terminal test.** If every `M y` has `|det M y| = 1`, the set of
`(y, u)` with `y ∈ B` and `‖M y u‖ ≤ ε₀` has Lebesgue measure `vol B · (2ε₀)²` (sup norm). -/
theorem volume_fibre_test (M : R2 → (R2 →L[ℝ] R2)) (hM : Continuous M)
    (hdet : ∀ y, |(M y).det| = 1) {B : Set R2} (hB : MeasurableSet B) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) :
    volume {p : R2 × R2 | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀} =
      volume B * ENNReal.ofReal ((2 * ε₀) ^ 2) := by
  have hs : MeasurableSet {p : R2 × R2 | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀} :=
    (measurable_fst hB).inter (measurableSet_le
      ((hM.comp continuous_fst).clm_apply continuous_snd).norm.measurable measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hs]
  have hfib : ∀ y, volume (Prod.mk y ⁻¹' {p : R2 × R2 | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀}) =
      B.indicator (fun _ => ENNReal.ofReal ((2 * ε₀) ^ 2)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hset : Prod.mk y ⁻¹' {p : R2 × R2 | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀} =
          ((M y : R2 →L[ℝ] R2) : R2 →ₗ[ℝ] R2) ⁻¹' closedBall 0 ε₀ := by
        ext u
        simp [hy]
      have hd : LinearMap.det ((M y : R2 →L[ℝ] R2) : R2 →ₗ[ℝ] R2) ≠ 0 := by
        intro h0
        have := hdet y
        rw [ContinuousLinearMap.det, h0, abs_zero] at this
        exact zero_ne_one this
      have hd1 : |LinearMap.det ((M y : R2 →L[ℝ] R2) : R2 →ₗ[ℝ] R2)| = 1 := hdet y
      rw [hset, Measure.addHaar_preimage_linearMap _ hd, abs_inv, hd1, inv_one,
        ENNReal.ofReal_one, one_mul, Real.volume_pi_closedBall _ hε₀]
      simp
    · rw [Set.indicator_of_notMem hy]
      have hset : Prod.mk y ⁻¹' {p : R2 × R2 | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀} = ∅ := by
        ext u
        simp [hy]
      rw [hset, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator_const hB, mul_comm]

/-! ### A uniform bound on the matrix exponential -/

theorem continuous_exp_planeOp : Continuous (NormedSpace.exp : PlaneOp → PlaneOp) :=
  continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

/-- `‖exp(d E(e))‖ ≤ R₀` for `e ∈ [−1,1]³` and `|d| ≤ 1`. -/
theorem exists_exp_bound : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ e ∈ matrixBox, ∀ d : ℝ, |d| ≤ 1 →
    ‖NormedSpace.exp (d • traceless e)‖ ≤ R₀ := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ matrixBox) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : Continuous fun p : ℝ × Params => NormedSpace.exp (p.1 • traceless p.2) :=
    continuous_exp_planeOp.comp (continuous_fst.smul (traceless.continuous.comp continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, by positivity, fun e he d hd => ?_⟩
  exact (hC (d, e) ⟨abs_le.mp hd, he⟩).trans (le_max_left _ _)

/-! ### The single-factor terminal test -/

theorem measurable_affine_pair (a d : ℝ) (u w : R2) :
    Measurable (fun z : Params × R2 =>
      (NormedSpace.exp (d • traceless z.1) u + a • z.2, NormedSpace.exp (d • traceless z.1) w)) :=
  ((((continuous_exp_planeOp.comp ((traceless.continuous.comp continuous_fst).const_smul d)).clm_apply
      continuous_const).add (continuous_snd.const_smul a)).prodMk
    ((continuous_exp_planeOp.comp ((traceless.continuous.comp continuous_fst).const_smul d)).clm_apply
      continuous_const)).measurable

/-- `matrixLaw.prod translationLaw` lives on `matrixBox ×ˢ coefSquare`. -/
theorem prod_law_compl_box_square :
    (matrixLaw.prod translationLaw) (matrixBox ×ˢ coefSquare)ᶜ = 0 := by
  have h1 : matrixLaw matrixBoxᶜ = 0 := by
    simp only [matrixLaw, smul_apply, smul_eq_mul]
    rw [show (volume.restrict matrixBox) matrixBoxᶜ = 0 from
      ae_iff.1 (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)), mul_zero]
  have h2 : translationLaw coefSquareᶜ = 0 := by
    simp only [translationLaw, smul_apply, smul_eq_mul]
    rw [show (volume.restrict coefSquare) coefSquareᶜ = 0 from
      ae_iff.1 (ae_restrict_mem measurableSet_Icc), mul_zero]
  refine le_antisymm ?_ bot_le
  rw [Set.compl_prod_eq_union]
  refine (measure_union_le _ _).trans ?_
  rw [Measure.prod_prod, Measure.prod_prod, h1, h2]
  simp

theorem norm_le_one_of_mem_coefSquare {b : R2} (hb : b ∈ coefSquare) : ‖b‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.mpr ⟨hb.1 i, hb.2 i⟩

/-- **The single-factor terminal-vector test** (`lem:affine` (2) and a frozen conservative
suffix, L851–853). For the forward affine factor `u ↦ exp(d E(e)) u + a b` with input point
`u` (`‖u‖ ≤ 1`, coordinates centred at the factor centre) and input vector `w ≠ 0`, and any
continuous field `M` of linear maps with `|det| = 1` (the derivative of the suffix at the
output point), the probability that the terminal vector `M(endpoint) (exp(d E(e)) w)` has
sup norm `≤ ε₀` is at most `C a⁻² d⁻³ ‖w‖⁻² ε₀²`, with an absolute constant `C`. -/
theorem affine_terminal_test_le :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → a ≤ 1 → 0 < d → d ≤ d₀ →
      ∀ u w : R2, ‖u‖ ≤ 1 → w ≠ 0 → ∀ M : R2 → (R2 →L[ℝ] R2), Continuous M →
      (∀ y, |(M y).det| = 1) → ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      (matrixLaw.prod translationLaw) {z | ‖M (NormedSpace.exp (d • traceless z.1) u + a • z.2)
          (NormedSpace.exp (d • traceless z.1) w)‖ ≤ ε₀} ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (d ^ 3)⁻¹ *
          ENNReal.ofReal (‖w‖ ^ 2)⁻¹ * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, -, d₀, hd₀, H⟩ := affine_vector_density_forward
  obtain ⟨R₀, hR₀, hR⟩ := exists_exp_bound
  refine ⟨C * Real.toNNReal ((2 * (R₀ + 1)) ^ 2) * 4, min d₀ 1, lt_min hd₀ one_pos,
    fun a d ha ha1 hd hdd u w hu hw M hM hdet ε₀ hε₀ => ?_⟩
  set Ψ : Params × R2 → R2 × R2 := fun z =>
    (NormedSpace.exp (d • traceless z.1) u + a • z.2, NormedSpace.exp (d • traceless z.1) w)
  have hΨ : Measurable Ψ := measurable_affine_pair a d u w
  set B : Set R2 := closedBall 0 (R₀ + 1)
  set T : Set (R2 × R2) := {p | p.1 ∈ B ∧ ‖M p.1 p.2‖ ≤ ε₀}
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_closedBall).inter (measurableSet_le
      ((hM.comp continuous_fst).clm_apply continuous_snd).norm.measurable measurable_const)
  have hsub : {z : Params × R2 | ‖M (NormedSpace.exp (d • traceless z.1) u + a • z.2)
      (NormedSpace.exp (d • traceless z.1) w)‖ ≤ ε₀} ⊆ Ψ ⁻¹' T ∪ (matrixBox ×ˢ coefSquare)ᶜ := by
    intro z hz
    by_cases hzb : z ∈ matrixBox ×ˢ coefSquare
    · left
      refine ⟨?_, hz⟩
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖NormedSpace.exp (d • traceless z.1) u‖ ≤ R₀ := by
        calc ‖NormedSpace.exp (d • traceless z.1) u‖
            ≤ ‖NormedSpace.exp (d • traceless z.1)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ R₀ * 1 := by
              gcongr
              exact hR z.1 hzb.1 d (by rw [abs_of_pos hd]; exact hdd.trans (min_le_right _ _))
          _ = R₀ := mul_one _
      have h2 : ‖a • z.2‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        calc a * ‖z.2‖ ≤ 1 * 1 := by
              gcongr
              exact norm_le_one_of_mem_coefSquare hzb.2
          _ = 1 := one_mul _
      exact (norm_add_le _ _).trans (by linarith)
    · right
      exact hzb
  have hdens := H a d ha (by rw [abs_of_pos hd]; exact hd) (by
    rw [abs_of_pos hd]; exact hdd.trans (min_le_left _ _)) u w hw
  have hvol := volume_fibre_test M hM hdet measurableSet_closedBall hε₀ (B := B)
  calc (matrixLaw.prod translationLaw) {z | ‖M (NormedSpace.exp (d • traceless z.1) u + a • z.2)
          (NormedSpace.exp (d • traceless z.1) w)‖ ≤ ε₀}
      ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' T ∪ (matrixBox ×ˢ coefSquare)ᶜ) :=
        measure_mono hsub
    _ ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' T) +
          (matrixLaw.prod translationLaw) (matrixBox ×ˢ coefSquare)ᶜ := measure_union_le _ _
    _ = ((matrixLaw.prod translationLaw).map Ψ) T := by
        rw [prod_law_compl_box_square, add_zero, Measure.map_apply hΨ hT]
    _ ≤ (((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (|d| ^ 3)⁻¹ *
          ENNReal.ofReal (‖w‖ ^ 2)⁻¹) • (volume : Measure (R2 × R2))) T := hdens T
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (d ^ 3)⁻¹ *
          ENNReal.ofReal (‖w‖ ^ 2)⁻¹ *
          (ENNReal.ofReal ((2 * (R₀ + 1)) ^ 2) * ENNReal.ofReal ((2 * ε₀) ^ 2)) := by
        rw [smul_apply, smul_eq_mul, hvol, abs_of_pos hd,
          Real.volume_pi_closedBall _ (by linarith)]
        simp
    _ = _ := by
        have h4 : ENNReal.ofReal ((2 * ε₀) ^ 2) = 4 * ENNReal.ofReal (ε₀ ^ 2) := by
          rw [mul_pow, ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [h4, ENNReal.coe_mul, ENNReal.coe_mul,
          show ((Real.toNNReal ((2 * (R₀ + 1)) ^ 2) : ℝ≥0∞)) =
            ENNReal.ofReal ((2 * (R₀ + 1)) ^ 2) from rfl]
        push_cast
        ring

/-! ### Several designated factors: product tests -/

/-- **`lem:delete` with a product test** (step 2 of `lem:short`). Under the hypotheses of
`delete_prob`, if for every chosen factor `i` and every value of the frozen parameters the
comparison `G i ω'` sends the restricted factor law into the coordinate test `T i` with mass
`≤ c i`, then the probability of `A` and the joint test `∀ i, Φ ω i ∈ T i` is at most
`∏ c i`. -/
theorem delete_prob_pi_test (S : Finset FactorIndex) {Y : S → Type*}
    [∀ i, MeasurableSpace (Y i)] {A : Set ParamSpace} (hA : MeasurableSet A)
    {Φ : ParamSpace → ∀ i : S, Y i} (hΦ : Measurable Φ) (good : S → Set FactorParam)
    (G : ∀ i : S, ParamSpace → FactorParam → Y i) (hG : ∀ i ω, Measurable (G i ω))
    (hfrozen : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → G i ω = G i ω')
    (hcomp : ∀ ω ∈ A, ∀ i : S, ω i ∈ good i ∧ Φ ω i = G i ω (ω i))
    (T : ∀ i : S, Set (Y i)) (hT : ∀ i, MeasurableSet (T i)) (c : S → ℝ≥0∞)
    (hc : ∀ i ω', factorLaw.restrict (good i) (G i ω' ⁻¹' T i) ≤ c i) :
    paramLaw (A ∩ Φ ⁻¹' Set.pi univ T) ≤ ∏ i, c i := by
  refine (delete_prob S hA hΦ good G hG hfrozen hcomp (MeasurableSet.univ_pi hT)).trans
    (iSup_le fun ω' => ?_)
  rw [Measure.pi_pi]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [Measure.map_apply (hG i ω') (hT i)]
  exact hc i ω'

/-! ### The factor law in the coordinates `(e, b)` of `AffineDensity.lean` -/

/-- The coordinates `(e, b) ∈ Params × R2` of a factor parameter, ordered as in
`AffineDensity.lean`: `e = ((e₀, e₁), e₂)` and `b`. -/
def toEB (θ : FactorParam) : Params × R2 := ((![θ.e 0, θ.e 1], θ.e 2), θ.b)

/-- The inverse of `toEB`. -/
def ofEB (z : Params × R2) : FactorParam := ![z.2 0, z.2 1, z.1.1 0, z.1.1 1, z.1.2]

theorem measurable_toEB : Measurable toEB := by
  unfold toEB FactorParam.e FactorParam.b
  refine Measurable.prodMk (Measurable.prodMk ?_ (measurable_pi_apply _)) ?_
  · exact Measurable.of_eval fun k => by fin_cases k <;> exact measurable_pi_apply _
  · exact Measurable.of_eval fun k => measurable_pi_apply _

theorem measurable_ofEB : Measurable ofEB := by
  unfold ofEB
  fun_prop

theorem toEB_ofEB (z : Params × R2) : toEB (ofEB z) = z := by
  obtain ⟨⟨x, y⟩, b⟩ := z
  simp only [toEB, ofEB, FactorParam.e]
  refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> funext k <;> fin_cases k <;> rfl

theorem ofEB_toEB (θ : FactorParam) : ofEB (toEB θ) = θ := by
  funext k
  fin_cases k <;> rfl

theorem volume_map_ofEB : (volume : Measure (Params × R2)).map ofEB = volume := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_ofEB (MeasurableSet.univ_pi hs)]
  have hpre : ofEB ⁻¹' Set.pi univ s =
      (Set.pi univ ![s 2, s 3] ×ˢ s 4) ×ˢ Set.pi univ ![s 0, s 1] := by
    ext ⟨⟨x, y⟩, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      Fin.forall_fin_succ, IsEmpty.forall_iff, ofEB]
    simp
    tauto
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, volume_pi, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_five]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem volume_map_toEB : (volume : Measure FactorParam).map toEB = volume := by
  rw [← volume_map_ofEB, Measure.map_map measurable_toEB measurable_ofEB]
  have : toEB ∘ ofEB = id := funext toEB_ofEB
  rw [this, Measure.map_id]

theorem toEB_preimage_box : toEB ⁻¹' (matrixBox ×ˢ coefSquare) =
    Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) := by
  ext θ
  have e0 : θ.e 0 = θ 2 := rfl
  have e1 : θ.e 1 = θ 3 := rfl
  have e2 : θ.e 2 = θ 4 := rfl
  have b0 : θ.b 0 = θ 0 := rfl
  have b1 : θ.b 1 = θ 1 := rfl
  simp only [Set.mem_preimage, Set.mem_prod, matrixBox, coefSquare, toEB, Set.mem_Icc,
    Pi.le_def, Fin.forall_fin_succ, IsEmpty.forall_iff, e0, e1, e2, b0]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor <;> intro h <;> simp_all

/-- **The factor law in `(e, b)` coordinates**: `factorLaw.map toEB = matrixLaw ⊗ translationLaw`. -/
theorem factorLaw_map_toEB : factorLaw.map toEB = matrixLaw.prod translationLaw := by
  have hs : MeasurableSet (matrixBox ×ˢ coefSquare) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  rw [factorLaw, Measure.map_smul, ← toEB_preimage_box,
    ← Measure.restrict_map measurable_toEB hs, volume_map_toEB, matrixLaw, translationLaw,
    Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    ← Measure.volume_eq_prod, smul_smul]
  · congr 1
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · exact measurable_toEB.aemeasurable

/-! ### The matrix exponential of `factorAffine` as a plane operator -/

/-- The matrix of a plane operator, as a ring homomorphism. -/
def planeToMat : PlaneOp →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.toMatrixAlgEquiv' : (R2 →ₗ[ℝ] R2) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).toRingEquiv.toRingHom.comp
    ContinuousLinearMap.toLinearMapRingHom

theorem planeToMat_apply (X : PlaneOp) (i j : Fin 2) : planeToMat X i j = X (Pi.single j 1) i := by
  simp [planeToMat, LinearMap.toMatrixAlgEquiv'_apply]

theorem planeToMat_mulVec (X : PlaneOp) (v : R2) : (planeToMat X).mulVec v = X v := by
  show (LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2)).mulVec v = X v
  rw [LinearMap.toMatrix'_mulVec]
  rfl

section MatrixNorm
open scoped Matrix.Norms.Operator

theorem continuous_planeToMat : Continuous planeToMat := by
  let L : PlaneOp →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := planeToMat, map_add' := map_add planeToMat, map_smul' := fun c X => by
        ext i j; simp [planeToMat_apply] }
  exact L.continuous_of_finiteDimensional

theorem planeToMat_exp (X : PlaneOp) :
    planeToMat (NormedSpace.exp X) = NormedSpace.exp (planeToMat X) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) planeToMat continuous_planeToMat X
    ((NormedSpace.expSeries_radius_eq_top ℝ PlaneOp).symm ▸ edist_lt_top _ _)
end MatrixNorm

theorem planeToMat_traceless (d : ℝ) (θ : FactorParam) :
    planeToMat (d • traceless (toEB θ).1) = d • tracelessMat θ.e := by
  ext i j
  rw [planeToMat_apply]
  fin_cases i <;> fin_cases j <;>
    simp [traceless_apply, tracelessMat, toEB]

/-- The matrix exponential in `factorAffine` acts as the plane operator `exp(d E(e))` of
`AffineDensity.lean`. -/
theorem exp_tracelessMat_mulVec (d : ℝ) (θ : FactorParam) (v : R2) :
    (NormedSpace.exp (d • tracelessMat θ.e)).mulVec v =
      NormedSpace.exp (d • traceless (toEB θ).1) v := by
  rw [← planeToMat_traceless, ← planeToMat_exp, planeToMat_mulVec]

/-! ### The single designated factor of a scheme -/

/-- **One designated factor with a frozen suffix** (the terminal-vector test of `lem:short`,
L851–853, for one path). Let the input of the forward factor `i` be the point `x`
(`‖x − centre‖ ≤ 1`) and the vector `w ≠ 0`, and let `V` be any conservative map (the frozen
suffix). Then the probability, under the factor law, that the terminal vector
`D V (K_θ x) (D K_θ w)` (with `K_θ = factorAffine`) has sup norm `≤ ε₀` is at most
`C a_s⁻² d_s⁻³ ‖w‖⁻² ε₀²`, with `C` and `d₀` absolute, provided `a_s ≤ 1` and `d_s ≤ d₀`. -/
theorem factor_terminal_test_le :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (ε κ : ℝ) (i : FactorIndex),
      0 < ampA ε κ i.size → ampA ε κ i.size ≤ 1 → 0 < ampD ε κ i.size → ampD ε κ i.size ≤ d₀ →
      ∀ x w : R2, ‖x - i.centre‖ ≤ 1 → w ≠ 0 → ∀ V : ConservativeMap, ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      factorLaw {θ | ‖V.derT (tproj (factorAffine ε κ i θ x))
          ((NormedSpace.exp (ampD ε κ i.size • tracelessMat θ.e)).mulVec w)‖ ≤ ε₀} ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ i.size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD ε κ i.size ^ 3)⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)⁻¹ *
          ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := affine_terminal_test_le
  refine ⟨C, d₀, hd₀, fun ε κ i ha ha1 hd hdd x w hx hw V ε₀ hε₀ => ?_⟩
  set a := ampA ε κ i.size
  set d := ampD ε κ i.size
  set M : R2 → (R2 →L[ℝ] R2) := fun y => V.derT (tproj (i.centre + y))
  have hM : Continuous M :=
    V.continuous_derT.comp (continuous_tproj.comp (continuous_const.add continuous_id))
  have hdet : ∀ y, |(M y).det| = 1 := fun y => V.abs_det_derT _
  have hpre : {θ : FactorParam | ‖V.derT (tproj (factorAffine ε κ i θ x))
      ((NormedSpace.exp (d • tracelessMat θ.e)).mulVec w)‖ ≤ ε₀} =
      toEB ⁻¹' {z | ‖M (NormedSpace.exp (d • traceless z.1) (x - i.centre) + a • z.2)
        (NormedSpace.exp (d • traceless z.1) w)‖ ≤ ε₀} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, M, factorAffine, exp_tracelessMat_mulVec]
    rw [add_assoc]
    rfl
  rw [hpre]
  refine (Measure.le_map_apply measurable_toEB.aemeasurable _).trans ?_
  rw [factorLaw_map_toEB]
  exact H a d ha ha1 hd hdd (x - i.centre) w hx hw M hM hdet ε₀ hε₀

/-- The terminal vector of a designated forward use of factor `i` with parameter `θ`, input
point `x`, input vector `w` and frozen suffix `V`. -/
noncomputable def factorVectorOut (ε κ : ℝ) (i : FactorIndex) (x w : R2) (V : ConservativeMap)
    (θ : FactorParam) : R2 :=
  V.derT (tproj (factorAffine ε κ i θ x))
    ((NormedSpace.exp (ampD ε κ i.size • tracelessMat θ.e)).mulVec w)

theorem measurable_factorVectorOut (ε κ : ℝ) (i : FactorIndex) (x w : R2) (V : ConservativeMap) :
    Measurable (factorVectorOut ε κ i x w V) := by
  have h : factorVectorOut ε κ i x w V = (fun z : Params × R2 =>
      V.derT (tproj (i.centre + (NormedSpace.exp (ampD ε κ i.size • traceless z.1) (x - i.centre)
        + ampA ε κ i.size • z.2))) (NormedSpace.exp (ampD ε κ i.size • traceless z.1) w)) ∘ toEB := by
    funext θ
    simp only [factorVectorOut, Function.comp_apply, factorAffine, exp_tracelessMat_mulVec,
      add_assoc]
    rfl
  rw [h]
  have hp := measurable_affine_pair (ampA ε κ i.size) (ampD ε κ i.size) (x - i.centre) w
  have hM : Continuous fun p : R2 × R2 => V.derT (tproj (i.centre + p.1)) p.2 :=
    (V.continuous_derT.comp (continuous_tproj.comp (continuous_const.add continuous_fst))).clm_apply
      continuous_snd
  exact (hM.measurable.comp hp).comp measurable_toEB

/-- **Steps 1–2 of `lem:short`: `q` designated factors, one per path.** Let `S` be a finite
set of factors (the designated factors, distinct, one per path). Suppose that on the event `A`,
for every `i ∈ S`, the parameter `ω i` lies in the cube and the terminal vector `Φ ω i` of the
path designated at `i` equals the comparison `factorVectorOut` with input point `x i ω`
(`‖x i ω − centre‖ ≤ 1`), input vector `w i ω` (`‖w i ω‖ ≥ ρ i > 0`) and suffix `V i ω`, all of
which depend only on the parameters off `S` (`hfrozen`; for the scheme these are
`frozenU`/`frozenV`, see `delete_pointwise_of_far`). Then the probability that `A` holds and
every terminal vector has sup norm `≤ ε₀` is at most `∏_{i ∈ S} C a_i⁻² d_i⁻³ ρ_i⁻² ε₀²`, with
`C`, `d₀` absolute. -/
theorem short_product_bound :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (ε κ : ℝ) (S : Finset FactorIndex),
      (∀ i ∈ S, 0 < ampA ε κ i.size ∧ ampA ε κ i.size ≤ 1 ∧ 0 < ampD ε κ i.size ∧
        ampD ε κ i.size ≤ d₀) →
      ∀ {A : Set ParamSpace}, MeasurableSet A → ∀ {Φ : ParamSpace → S → R2}, Measurable Φ →
      ∀ (x w : S → ParamSpace → R2) (V : S → ParamSpace → ConservativeMap) (ρ : S → ℝ),
      (∀ i, 0 < ρ i) → (∀ i ω, ‖x i ω - (i : FactorIndex).centre‖ ≤ 1 ∧ ρ i ≤ ‖w i ω‖) →
      (∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
        x i ω = x i ω' ∧ w i ω = w i ω' ∧ V i ω = V i ω') →
      (∀ ω ∈ A, ∀ i : S, (ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)) ∧
        Φ ω i = factorVectorOut ε κ i (x i ω) (w i ω) (V i ω) (ω i)) →
      ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw (A ∩ {ω | ∀ i, ‖Φ ω i‖ ≤ ε₀}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD ε κ (i : FactorIndex).size ^ 3)⁻¹ *
          ENNReal.ofReal (ρ i ^ 2)⁻¹ * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := factor_terminal_test_le
  refine ⟨C, d₀, hd₀, fun ε κ S hS A hA Φ hΦ x w V ρ hρ hxw hfz hcomp ε₀ hε₀ => ?_⟩
  have hset : {ω | ∀ i, ‖Φ ω i‖ ≤ ε₀} = Φ ⁻¹' Set.pi univ (fun _ : S => closedBall (0 : R2) ε₀) := by
    ext ω
    simp
  rw [hset]
  refine delete_prob_pi_test S hA hΦ (fun _ => Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1))
    (fun i ω => factorVectorOut ε κ i (x i ω) (w i ω) (V i ω))
    (fun i ω => measurable_factorVectorOut _ _ _ _ _ _) (fun i ω ω' h => by
      obtain ⟨h1, h2, h3⟩ := hfz i ω ω' h
      rw [h1, h2, h3]) hcomp _ (fun _ => measurableSet_closedBall) _ fun i ω' => ?_
  obtain ⟨ha, ha1, hd, hdd⟩ := hS i i.2
  have hw : w i ω' ≠ 0 := fun h0 => by
    have := (hxw i ω').2
    rw [h0, norm_zero] at this
    exact (hρ i).not_ge this
  refine (Measure.restrict_le_self _).trans ?_
  have hpre : factorVectorOut ε κ i (x i ω') (w i ω') (V i ω') ⁻¹' closedBall 0 ε₀ =
      {θ | ‖(V i ω').derT (tproj (factorAffine ε κ i θ (x i ω')))
          ((NormedSpace.exp (ampD ε κ (i : FactorIndex).size • tracelessMat θ.e)).mulVec
            (w i ω'))‖ ≤ ε₀} := by
    ext θ
    simp [factorVectorOut]
  rw [hpre]
  refine (H ε κ i ha ha1 hd hdd (x i ω') (w i ω') (hxw i ω').1 hw (V i ω') ε₀ hε₀).trans ?_
  gcongr
  all_goals first
    | exact pow_pos (hρ i) 2
    | exact (hxw i ω').2
    | exact (hρ i).le

end TorusEoA


import TorusEoA.FactorBounds
import TorusEoA.Colours

/-!
# The concrete factors satisfy `Colours.FactorHyp`

`T6_DESIGN.md`, §1.3 ("Colour bounds"). For every parameter point `ω : ParamSpace`, the family
`F i = (factorCM U ε κ i (ω i)).toFun`, `G i = (factorCM U ε κ i (ω i)).invFun` satisfies the
abstract factor hypotheses of `Colours.lean` with the level constants

* `facC0 U ε κ l = factorC · a_{2^{-l}}`,
* `facC1 U ε κ l = factorC · d_{2^{-l}}`,
* `facC2 U ε κ l = factorC · d_{2^{-l}} / 2^{-l}`,

under the smallness assumption `FactorSmallC U ε κ` (`0 < ε`, `2 < κ`, `factorC U · ε ≤ 1/4`).

## Main results

* `factorCM_eq_self_lift`, `factorCM_mapsTo`: the factor is the identity (as a lift) at torus
  distance `≥ 4s` from its centre, and maps the closed `4s`-disk into itself.
* `factorHyp_factorCM`: the `FactorHyp` instance.
* `facC0_nonneg`, `facC1_nonneg`, `facC2_nonneg`; `summable_facC0`, `summable_facC1`,
  `summable_facC2` (geometric with ratio `2^{-(κ-2)} < 1`, so this needs `κ > 2`);
  `facC_small`: `facC0 l + facC1 l ≤ 1/2`.
* `nearIdSeq_factorCM`, `nearIdInv_factorCM`: the colour maps of the concrete factors satisfy
  `NearIdSeq` and `NearIdInv` (`InfiniteComp.lean`, `InfiniteCompInv.lean`).
-/

open Set Filter Topology

namespace TorusEoA

/-! ### Level constants and the smallness assumption -/

/-- `C⁰` constant at level `l`: `factorC · a_s`, `s = 2^{-l}`. -/
noncomputable def facC0 (U : UnitFamily) (ε κ : ℝ) (l : ℕ) : ℝ := factorC U * ampA ε κ ((2 : ℝ)⁻¹ ^ l)

/-- `C¹` constant at level `l`: `factorC · d_s`. -/
noncomputable def facC1 (U : UnitFamily) (ε κ : ℝ) (l : ℕ) : ℝ := factorC U * ampD ε κ ((2 : ℝ)⁻¹ ^ l)

/-- `C²` constant at level `l`: `factorC · d_s / s`. -/
noncomputable def facC2 (U : UnitFamily) (ε κ : ℝ) (l : ℕ) : ℝ :=
  factorC U * ampD ε κ ((2 : ℝ)⁻¹ ^ l) / (2 : ℝ)⁻¹ ^ l

/-- Smallness of the amplitudes for the colour maps: `0 < ε`, `2 < κ` (summability of the `C²`
constants) and `factorC · ε ≤ 1/4` (so that `C₀ + C₁ ≤ 1/2`). -/
structure FactorSmallC (U : UnitFamily) (ε κ : ℝ) : Prop where
  ε_pos : 0 < ε
  two_lt_κ : 2 < κ
  factorC_mul_le : factorC U * ε ≤ 1 / 4

variable {U : UnitFamily} {ε κ : ℝ}

theorem FactorSmallC.toFactorSmall (h : FactorSmallC U ε κ) : FactorSmall U ε κ := by
  refine ⟨h.ε_pos, by linarith [h.two_lt_κ], ?_⟩
  have h1 := h.factorC_mul_le
  have hd := U.d2_pos
  have hA := U.A2_nonneg
  have hc := U.c_nonneg
  have he := h.ε_pos
  unfold factorC at h1
  have h2 : 1 / U.d2 * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hA he.le, mul_nonneg hc he.le]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd] at h2
  linarith

private theorem lvl_pos (l : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ l := pow_pos (by norm_num) l

private theorem lvl_le_one (l : ℕ) : (2 : ℝ)⁻¹ ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem facC1_nonneg (hε : 0 ≤ ε) (l : ℕ) : 0 ≤ facC1 U ε κ l :=
  mul_nonneg (factorC_nonneg U) (ampD_nonneg hε κ (lvl_pos l))

theorem facC2_nonneg (hε : 0 ≤ ε) (l : ℕ) : 0 ≤ facC2 U ε κ l :=
  div_nonneg (facC1_nonneg hε l) (lvl_pos l).le

theorem facC0_nonneg (hε : 0 ≤ ε) (l : ℕ) : 0 ≤ facC0 U ε κ l :=
  mul_nonneg (factorC_nonneg U) (mul_nonneg hε (Real.rpow_nonneg (lvl_pos l).le κ))

theorem facC0_le_facC1 (hε : 0 ≤ ε) (l : ℕ) : facC0 U ε κ l ≤ facC1 U ε κ l := by
  have hA : ampA ε κ ((2 : ℝ)⁻¹ ^ l) = (2 : ℝ)⁻¹ ^ l * ampD ε κ ((2 : ℝ)⁻¹ ^ l) :=
    (mul_div_cancel₀ _ (lvl_pos l).ne').symm
  rw [facC0, facC1, hA]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (ampD_nonneg hε κ (lvl_pos l)) (lvl_le_one l)) (factorC_nonneg U)

theorem facC1_le_facC2 (hε : 0 ≤ ε) (l : ℕ) : facC1 U ε κ l ≤ facC2 U ε κ l :=
  le_div_self (facC1_nonneg hε l) (lvl_pos l) (lvl_le_one l)

/-- `facC2` is geometric: `factorC · ε · (2^{-(κ-2)})^l`. -/
theorem facC2_eq (ε κ : ℝ) (l : ℕ) :
    facC2 U ε κ l = factorC U * ε * ((2 : ℝ)⁻¹ ^ (κ - 2)) ^ l := by
  have hs := lvl_pos l
  rw [facC2, ampD, ampA, Real.rpow_pow_comm (by norm_num) (κ - 2) l, Real.rpow_sub hs,
    Real.rpow_two]
  field_simp

theorem summable_facC2 (hκ : 2 < κ) : Summable (facC2 U ε κ) := by
  have hq : (2 : ℝ)⁻¹ ^ (κ - 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq0 : 0 ≤ (2 : ℝ)⁻¹ ^ (κ - 2) := Real.rpow_nonneg (by norm_num) _
  rw [show facC2 U ε κ = fun l => factorC U * ε * ((2 : ℝ)⁻¹ ^ (κ - 2)) ^ l from
    funext (facC2_eq ε κ)]
  exact (summable_geometric_of_lt_one hq0 hq).mul_left _

theorem summable_facC1 (hε : 0 ≤ ε) (hκ : 2 < κ) : Summable (facC1 U ε κ) :=
  (summable_facC2 hκ).of_nonneg_of_le (facC1_nonneg hε) (facC1_le_facC2 hε)

theorem summable_facC0 (hε : 0 ≤ ε) (hκ : 2 < κ) : Summable (facC0 U ε κ) :=
  (summable_facC1 hε hκ).of_nonneg_of_le (facC0_nonneg hε) (facC0_le_facC1 hε)

/-- **Smallness**: `facC0 l + facC1 l ≤ 1/2` (at every level). -/
theorem facC_small (h : FactorSmallC U ε κ) (l : ℕ) : facC0 U ε κ l + facC1 U ε κ l ≤ 1 / 2 := by
  have h1 : facC1 U ε κ l ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (ampD_le h.ε_pos.le (by linarith [h.two_lt_κ]) (lvl_pos l)
      (lvl_le_one l)) (factorC_nonneg U)).trans h.factorC_mul_le
  linarith [facC0_le_facC1 (U := U) (κ := κ) h.ε_pos.le l]

/-! ### Support properties of the concrete factor, as lifts -/

private theorem dist_tproj_le_dist_FH (a b : R2) : dist (tproj a) (tproj b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The factor is the identity (as a lift) at torus distance `≥ 4s` from its centre. -/
theorem factorCM_eq_self_lift (U : UnitFamily) (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l) (x : R2)
    (hx : 4 * i.size ≤ distCentre i x) : (factorCM U ε κ i θ).toFun x = x := by
  rw [factorCM_toFun_of_le U ε κ i θ hl]
  apply perLift_eq_of_le_norm _ (factorSize_pos i)
  have := dist_tproj_le_norm_redOff i.centre x
  rw [distCentre] at hx
  linarith [factorSize_pos i]

/-- The factor maps the closed `4s`-disk about its centre (on the torus) into itself. -/
theorem factorCM_mapsTo (U : UnitFamily) (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l) (x : R2)
    (hx : distCentre i x ≤ 4 * i.size) :
    distCentre i ((factorCM U ε κ i θ).toFun x) ≤ 4 * i.size := by
  have hs := factorSize_pos i
  have hs' := factorSize_le i hl
  rw [factorCM_toFun_of_le U ε κ i θ hl]
  set UF := khatUnit U (ampD ε κ i.size) (clampParam θ)
  by_cases hy : 39 / 10 * i.size ≤ ‖redOff i.centre x‖
  · rw [perLift_eq_of_le_norm UF hs _ _ hy]; exact hx
  · push Not at hy
    have hu : ‖i.size⁻¹ • redOff i.centre x‖ < 39 / 10 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_lt_iff₀ hs]
      linarith
    have hK := UF.norm_K_lt hu
    rw [perLift_eq_resc UF hs (by linarith) i.centre x x (by simp)]
    simp only [resc]
    have hxp : x - (i.centre + lat (roundVec (x - i.centre))) = redOff i.centre x := by
      simp only [redOff]; abel
    rw [hxp]
    set w := i.size • UF.K (i.size⁻¹ • redOff i.centre x) with hw
    have ht : tproj (i.centre + lat (roundVec (x - i.centre)) + w) = tproj (i.centre + w) := by
      rw [show i.centre + lat (roundVec (x - i.centre)) + w =
        i.centre + w + lat (roundVec (x - i.centre)) by abel, tproj_add_lat]
    rw [distCentre, ht]
    refine (dist_tproj_le_dist_FH _ _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, hw, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith

/-! ### The instance and its corollaries -/

variable (U)

/-- **The concrete factors satisfy `Colours.FactorHyp`**, for every parameter point `ω`. -/
theorem factorHyp_factorCM (hS : FactorSmallC U ε κ) (ω : ParamSpace) :
    Colours.FactorHyp (fun i => (factorCM U ε κ i (ω i)).toFun)
      (fun i => (factorCM U ε κ i (ω i)).invFun) (facC0 U ε κ) (facC1 U ε κ) (facC2 U ε κ) where
  contDiff i _ := (factorCM U ε κ i (ω i)).contDiff_toFun
  left_inv i _ x := (factorCM U ε κ i (ω i)).left_inv x
  right_inv i _ y := (factorCM U ε κ i (ω i)).right_inv y
  eq_self i hl x hx := factorCM_eq_self_lift U ε κ i (ω i) hl x hx
  mapsTo i hl x hx := factorCM_mapsTo U ε κ i (ω i) hl x hx
  disp i _ x := norm_factorCM_sub_le U hS.toFactorSmall i (ω i) x
  dev i _ x := norm_fderiv_factorCM_sub_id_le' U hS.toFactorSmall i (ω i) x
  second i _ x := norm_fderiv_fderiv_factorCM_le U hS.toFactorSmall i (ω i) x
  abs_det i _ x := (factorCM U ε κ i (ω i)).abs_det x
  add_lat i _ x m := factorCM_toFun_add_lat U i (ω i) x m

/-- The colour maps of the concrete factors satisfy `NearIdSeq`. -/
theorem nearIdSeq_factorCM (hS : FactorSmallC U ε κ) (ω : ParamSpace) (g : Bool) :
    InfiniteComp.NearIdSeq (Colours.colourMap (fun i => (factorCM U ε κ i (ω i)).toFun) g)
      (fun n => facC0 U ε κ (Colours.slotLevel n) + facC1 U ε κ (Colours.slotLevel n))
      (fun n => facC2 U ε κ (Colours.slotLevel n)) :=
  (factorHyp_factorCM U hS ω).nearIdSeq_colourMap (facC0_nonneg hS.ε_pos.le)
    (facC1_nonneg hS.ε_pos.le) (facC2_nonneg hS.ε_pos.le)
    (summable_facC0 hS.ε_pos.le hS.two_lt_κ) (summable_facC1 hS.ε_pos.le hS.two_lt_κ)
    (summable_facC2 hS.two_lt_κ) g

/-- The colour maps of the concrete factors and their inverses satisfy `NearIdInv`. -/
theorem nearIdInv_factorCM (hS : FactorSmallC U ε κ) (ω : ParamSpace) (g : Bool) :
    InfiniteComp.NearIdInv (Colours.colourMap (fun i => (factorCM U ε κ i (ω i)).toFun) g)
      (Colours.colourInv (fun i => (factorCM U ε κ i (ω i)).invFun) g)
      (fun n => facC0 U ε κ (Colours.slotLevel n) + facC1 U ε κ (Colours.slotLevel n)) :=
  (factorHyp_factorCM U hS ω).nearIdInv_colourMap (fun l _ => facC_small hS l) g

end TorusEoA

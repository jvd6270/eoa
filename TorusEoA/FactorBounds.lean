import TorusEoA.FactorTorus

/-!
# Uniform bounds and continuity of the factors

`T6_DESIGN.md`, §1.2 (`bound`, `deriv_lip`, measurability) and §1.3 ("Colour bounds"). For the
factor `K_i(θ) = factorCM U ε κ i θ` of `FactorTorus.lean`, with `s = i.size`,
`d_s = ampD ε κ s` and `a_s = ampA ε κ s`, and under the uniform smallness assumptions
`0 < ε`, `1 ≤ κ`, `ε ≤ U.d2` (`FactorSmall U`), we prove, for **every** `θ` (by clamping) and
for the factor and its inverse:

* `norm_factorCM_sub_le`, `norm_factorCM_inv_sub_le`: `‖K x − x‖ ≤ factorC · a_s`;
* `norm_fderiv_factorCM_sub_id_le'`, `norm_fderiv_factorCM_inv_sub_id_le`:
  `‖DK − I‖ ≤ factorC · d_s`;
* `norm_fderiv_fderiv_factorCM_le`, `norm_fderiv_fderiv_factorCM_inv_le`:
  `‖D²K‖ ≤ factorC · d_s / s`;
* `lip_fderiv_factorCM`, `lip_fderiv_factorCM_inv`: `‖DK x − DK y‖ ≤ factorC · d_s / s · dist x y`;
* `factorCM_A`, `factorCM_B`, `factorCM_toFun_add_lat`, `factorCM_invFun_add_lat`: lattice
  equivariance with `A = B = 1`; the inverse identities, `C²` and `|det| = 1` are the fields of
  `ConservativeMap`;
* `continuous_factorCM`, `continuous_factorCM_inv`: joint continuity of
  `(θ, x) ↦ K_i(θ) x` and of the inverse;
* `ampD_le`, `ampA_le`: `d_s ≤ ε` and `a_s ≤ ε s`.

Here `factorC U = U.A2 + 10 U.c + 1/U.d2` is one constant depending only on the unit-scale
family `U`. These are the hypotheses `disp`, `dev`,
`lip` of `NearIdSeq` (`InfiniteComp.lean`) for a single factor.
-/

open Set Filter Topology
open scoped ContDiff

namespace TorusEoA

/-! ### Amplitudes -/

theorem ampD_nonneg {ε : ℝ} (hε : 0 ≤ ε) (κ : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ ampD ε κ s :=
  div_nonneg (mul_nonneg hε (Real.rpow_nonneg hs.le κ)) hs.le

/-- `d_s = ε s^{κ−1} ≤ ε` for `κ ≥ 1` and `0 < s ≤ 1`. -/
theorem ampD_le {ε κ s : ℝ} (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ampD ε κ s ≤ ε := by
  have h : s ^ κ ≤ s := by
    have := Real.rpow_le_rpow_of_exponent_ge hs hs1 hκ
    rwa [Real.rpow_one] at this
  rw [ampD, ampA, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left h hε

/-- `a_s = ε s^κ ≤ ε s` for `κ ≥ 1` and `0 < s ≤ 1`. -/
theorem ampA_le {ε κ s : ℝ} (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ampA ε κ s ≤ ε * s := by
  have := ampD_le hε hκ hs hs1
  rw [ampD, div_le_iff₀ hs] at this
  exact this

theorem factorSize_le_one (i : FactorIndex) : i.size ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The smallness assumptions on the amplitudes, uniform over all factors: `ε ≤ d₂`, the amplitude
threshold of the `C²` bound of `U`. -/
structure FactorSmall (U : UnitFamily) (ε κ : ℝ) : Prop where
  ε_pos : 0 < ε
  one_le_κ : 1 ≤ κ
  le_d2 : ε ≤ U.d2

theorem FactorSmall.abs_ampD_le {U : UnitFamily} {ε κ : ℝ} (h : FactorSmall U ε κ)
    (i : FactorIndex) : |ampD ε κ i.size| ≤ U.d2 := by
  rw [abs_of_nonneg (ampD_nonneg h.ε_pos.le κ (factorSize_pos i))]
  exact (ampD_le h.ε_pos.le h.one_le_κ (factorSize_pos i) (factorSize_le_one i)).trans h.le_d2

/-- The constant of the factor bounds: `A₂ + 10 c + 1/d₂`. It dominates `A₂` (the bounds), and
`factorC U · ε ≤ 1/4` gives `ε ≤ d₂` and `c ε ≤ 1/10` (`FactorSmallC`). -/
noncomputable def factorC (U : UnitFamily) : ℝ := U.A2 + 10 * U.c + 1 / U.d2

theorem factorC_nonneg (U : UnitFamily) : 0 ≤ factorC U := by
  have := U.A2_nonneg; have := U.c_nonneg; have := U.d2_pos
  unfold factorC; positivity

theorem A2_le_factorC (U : UnitFamily) : U.A2 ≤ factorC U := by
  have := U.c_nonneg; have := U.d2_pos
  unfold factorC
  have : 0 ≤ 1 / U.d2 := by positivity
  linarith

section PerLift

variable (U : UnitFactor) {s : ℝ}

theorem fderiv_resc (hs : 0 < s) (p x : R2) :
    fderiv ℝ (resc U.K s p) x = fderiv ℝ U.K (s⁻¹ • (x - p)) := by
  have hK := (U.contDiff_K.differentiable (by norm_num) (s⁻¹ • (x - p))).hasFDerivAt
  have ha : HasFDerivAt (fun x' : R2 => s⁻¹ • (x' - p)) (s⁻¹ • ContinuousLinearMap.id ℝ R2) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul s⁻¹
  have h : HasFDerivAt (fun x' => p + s • U.K (s⁻¹ • (x' - p)))
      (s • (fderiv ℝ U.K (s⁻¹ • (x - p))).comp (s⁻¹ • ContinuousLinearMap.id ℝ R2)) x :=
    ((hK.comp x ha).const_smul s).const_add p
  rw [show resc U.K s p = fun x' => p + s • U.K (s⁻¹ • (x' - p)) from rfl, h.fderiv]
  ext v i
  simp [smul_smul, mul_inv_cancel₀ hs.ne']

theorem norm_perLift_sub_le (hs : 0 < s) {D0 : ℝ} (hD0 : ∀ v, ‖U.K v - v‖ ≤ D0) (c x : R2) :
    ‖perLift U s c x - x‖ ≤ s * D0 := by
  rw [perLift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hD0 _) hs.le

theorem norm_fderiv_perLift_sub_id_le (hs : 0 < s) (hs' : s ≤ 1 / 16) {D1 : ℝ}
    (hD1 : ∀ v, ‖fderiv ℝ U.K v - ContinuousLinearMap.id ℝ R2‖ ≤ D1) (c x : R2) :
    ‖fderiv ℝ (perLift U s c) x - ContinuousLinearMap.id ℝ R2‖ ≤ D1 := by
  rw [fderiv_perLift U hs hs']; exact hD1 _

/-- **Rescaled `C²` bound**: `‖D² (perLift)‖ ≤ B / s` when `‖D²K‖ ≤ B`. -/
theorem norm_fderiv_fderiv_perLift_le (hs : 0 < s) (hs' : s ≤ 1 / 16) {B : ℝ}
    (hB : ∀ v, ‖fderiv ℝ (fderiv ℝ U.K) v‖ ≤ B) (c x : R2) :
    ‖fderiv ℝ (fderiv ℝ (perLift U s c)) x‖ ≤ B / s := by
  set p := c + lat (roundVec (x - c))
  have hev : fderiv ℝ (perLift U s c) =ᶠ[𝓝 x] fun x' : R2 => fderiv ℝ U.K (s⁻¹ • (x' - p)) := by
    filter_upwards [(perLift_eventuallyEq U hs hs' c x).fderiv (𝕜 := ℝ)] with x' hx'
    rw [hx', fderiv_resc U hs]
  rw [hev.fderiv_eq]
  have hK2 : Differentiable ℝ (fderiv ℝ U.K) :=
    (U.contDiff_K.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have ha : HasFDerivAt (fun x' : R2 => s⁻¹ • (x' - p)) (s⁻¹ • ContinuousLinearMap.id ℝ R2) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul s⁻¹
  have h := (hK2 (s⁻¹ • (x - p))).hasFDerivAt.comp x ha
  rw [show (fun x' : R2 => fderiv ℝ U.K (s⁻¹ • (x' - p))) =
    fderiv ℝ U.K ∘ fun x' : R2 => s⁻¹ • (x' - p) from rfl, h.fderiv]
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ U.K) 0)).trans (hB 0)
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ U.K) (s⁻¹ • (x - p))‖ * ‖s⁻¹ • ContinuousLinearMap.id ℝ R2‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * s⁻¹ := by
        gcongr
        · exact hB _
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
          exact mul_le_of_le_one_right (inv_pos.2 hs).le ContinuousLinearMap.norm_id_le
    _ = B / s := (div_eq_mul_inv B s).symm

/-- **Joint continuity** of the periodized lift of a continuous family of unit factors. -/
theorem continuous_perLift_param {P : Type*} [TopologicalSpace P] (Uf : P → UnitFactor)
    (hU : Continuous fun q : P × R2 => (Uf q.1).K q.2) (hs : 0 < s) (hs' : s ≤ 1 / 16)
    (c : R2) : Continuous fun q : P × R2 => perLift (Uf q.1) s c q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, x₀⟩
  set p := c + lat (roundVec (x₀ - c))
  have hres : Continuous fun q : P × R2 => p + s • (Uf q.1).K (s⁻¹ • (q.2 - p)) :=
    continuous_const.add ((hU.comp (continuous_fst.prodMk
      ((continuous_snd.sub continuous_const).const_smul s⁻¹))).const_smul s)
  refine hres.continuousAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4))] with q hq
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hq
  exact (perLift_eq_resc (Uf q.1) hs hs' c x₀ q.2 hq).symm

end PerLift

/-! ### The factor `K_i(θ)` -/

variable (U : UnitFamily) {ε κ : ℝ}

theorem factorCM_invFun_of_le (i : FactorIndex) (θ : FactorParam) (h : 5 ≤ i.l) :
    (factorCM U ε κ i θ).invFun =
      perLift (khatUnit U (ampD ε κ i.size) (clampParam θ)).symm i.size i.centre := by
  rw [factorCM, dite_eq_left_of_eq_true (eq_true h)]; rfl

theorem factorCM_invFun_of_lt (i : FactorIndex) (θ : FactorParam) (h : ¬ 5 ≤ i.l) :
    (factorCM U ε κ i θ).invFun = id := by
  rw [factorCM, dite_eq_right_of_eq_false (eq_false h)]; rfl

theorem factorCM_A (i : FactorIndex) (θ : FactorParam) : (factorCM U ε κ i θ).A = 1 := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM, dite_eq_left_of_eq_true (eq_true h)]; rfl
  · rw [factorCM, dite_eq_right_of_eq_false (eq_false h)]; rfl

theorem factorCM_B (i : FactorIndex) (θ : FactorParam) : (factorCM U ε κ i θ).B = 1 := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM, dite_eq_left_of_eq_true (eq_true h)]; rfl
  · rw [factorCM, dite_eq_right_of_eq_false (eq_false h)]; rfl

theorem factorCM_toFun_add_lat (i : FactorIndex) (θ : FactorParam) (x : R2) (n : Fin 2 → ℤ) :
    (factorCM U ε κ i θ).toFun (x + lat n) = (factorCM U ε κ i θ).toFun x + lat n := by
  rw [(factorCM U ε κ i θ).toFun_add_lat, factorCM_A, Matrix.one_mulVec]

theorem factorCM_invFun_add_lat (i : FactorIndex) (θ : FactorParam) (y : R2) (n : Fin 2 → ℤ) :
    (factorCM U ε κ i θ).invFun (y + lat n) = (factorCM U ε κ i θ).invFun y + lat n := by
  rw [(factorCM U ε κ i θ).invFun_add_lat, factorCM_B, Matrix.one_mulVec]

section Bounds

variable (hS : FactorSmall U ε κ) (i : FactorIndex) (θ : FactorParam)
include hS

private theorem absd : |ampD ε κ i.size| = ampD ε κ i.size :=
  abs_of_nonneg (ampD_nonneg hS.ε_pos.le κ (factorSize_pos i))

/-- **`C⁰` displacement** `‖K x − x‖ ≤ factorC · a_s`. -/
theorem norm_factorCM_sub_le (x : R2) :
    ‖(factorCM U ε κ i θ).toFun x - x‖ ≤ factorC U * ampA ε κ i.size := by
  have ha := (ampA_pos_of hS.ε_pos κ i).le
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h]
    have hK : ∀ v, ‖(khatUnit U (ampD ε κ i.size) (clampParam θ)).K v - v‖ ≤
        U.A2 * |ampD ε κ i.size| := fun v =>
      UnitFamily.norm_K_sub_le (clampParam_mem θ) (hS.abs_ampD_le i) v
    refine (norm_perLift_sub_le _ (factorSize_pos i) hK i.centre x).trans ?_
    rw [absd U hS i]
    calc i.size * (U.A2 * ampD ε κ i.size) = U.A2 * (i.size * ampD ε κ i.size) := by ring
      _ = U.A2 * ampA ε κ i.size := by rw [size_mul_ampD]
      _ ≤ factorC U * ampA ε κ i.size := mul_le_mul_of_nonneg_right (A2_le_factorC U) ha
  · rw [factorCM_toFun_of_lt U ε κ i θ h, id, sub_self, norm_zero]
    exact mul_nonneg (factorC_nonneg U) ha

theorem norm_factorCM_inv_sub_le (y : R2) :
    ‖(factorCM U ε κ i θ).invFun y - y‖ ≤ factorC U * ampA ε κ i.size := by
  have h := norm_factorCM_sub_le U hS i θ ((factorCM U ε κ i θ).invFun y)
  rwa [(factorCM U ε κ i θ).right_inv, norm_sub_rev] at h

/-- **`C¹` deviation** `‖DK − I‖ ≤ factorC · d_s`. -/
theorem norm_fderiv_factorCM_sub_id_le' (x : R2) :
    ‖fderiv ℝ (factorCM U ε κ i θ).toFun x - ContinuousLinearMap.id ℝ R2‖ ≤
      factorC U * ampD ε κ i.size := by
  refine (norm_fderiv_factorCM_sub_id_le U ε κ i θ (hS.abs_ampD_le i) x).trans ?_
  rw [absd U hS i]
  exact mul_le_mul_of_nonneg_right (A2_le_factorC U)
    (ampD_nonneg hS.ε_pos.le κ (factorSize_pos i))

theorem norm_fderiv_factorCM_inv_sub_id_le (x : R2) :
    ‖fderiv ℝ (factorCM U ε κ i θ).invFun x - ContinuousLinearMap.id ℝ R2‖ ≤
      factorC U * ampD ε κ i.size := by
  have hd0 := ampD_nonneg hS.ε_pos.le κ (factorSize_pos i)
  by_cases h : 5 ≤ i.l
  · rw [factorCM_invFun_of_le U i θ h, fderiv_perLift _ (factorSize_pos i)
      ((factorSize_le i h).trans (by norm_num))]
    refine (UnitFamily.norm_fderiv_Kinv_sub_id_le (clampParam_mem θ) (hS.abs_ampD_le i) _).trans ?_
    rw [absd U hS i]
    exact mul_le_mul_of_nonneg_right (A2_le_factorC U) hd0
  · rw [factorCM_invFun_of_lt U i θ h, fderiv_id, sub_self, norm_zero]
    exact mul_nonneg (factorC_nonneg U) hd0

/-- **Rescaled `C²` bound** `‖D²K‖ ≤ factorC · d_s / s`. -/
theorem norm_fderiv_fderiv_factorCM_le (x : R2) :
    ‖fderiv ℝ (fderiv ℝ (factorCM U ε κ i θ).toFun) x‖ ≤
      factorC U * ampD ε κ i.size / i.size := by
  have hd0 := ampD_nonneg hS.ε_pos.le κ (factorSize_pos i)
  have hR : 0 ≤ factorC U * ampD ε κ i.size / i.size :=
    div_nonneg (mul_nonneg (factorC_nonneg U) hd0) (factorSize_pos i).le
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h]
    refine norm_fderiv_fderiv_perLift_le _ (factorSize_pos i)
      ((factorSize_le i h).trans (by norm_num)) (fun v => ?_) _ x
    refine (UnitFamily.norm_fderiv_fderiv_K_le (clampParam_mem θ) (hS.abs_ampD_le i) v).trans ?_
    rw [absd U hS i]
    exact mul_le_mul_of_nonneg_right (A2_le_factorC U) hd0
  · rw [factorCM_toFun_of_lt U ε κ i θ h]
    have : fderiv ℝ (id : R2 → R2) = fun _ => ContinuousLinearMap.id ℝ R2 := by
      funext z; exact fderiv_id
    rw [this, fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
    exact hR

theorem norm_fderiv_fderiv_factorCM_inv_le (x : R2) :
    ‖fderiv ℝ (fderiv ℝ (factorCM U ε κ i θ).invFun) x‖ ≤
      factorC U * ampD ε κ i.size / i.size := by
  have hd0 := ampD_nonneg hS.ε_pos.le κ (factorSize_pos i)
  have hR : 0 ≤ factorC U * ampD ε κ i.size / i.size :=
    div_nonneg (mul_nonneg (factorC_nonneg U) hd0) (factorSize_pos i).le
  by_cases h : 5 ≤ i.l
  · rw [factorCM_invFun_of_le U i θ h]
    refine norm_fderiv_fderiv_perLift_le _ (factorSize_pos i)
      ((factorSize_le i h).trans (by norm_num)) (fun v => ?_) _ x
    refine (UnitFamily.norm_fderiv_fderiv_Kinv_le (clampParam_mem θ) (hS.abs_ampD_le i) v).trans ?_
    rw [absd U hS i]
    exact mul_le_mul_of_nonneg_right (A2_le_factorC U) hd0
  · rw [factorCM_invFun_of_lt U i θ h]
    have : fderiv ℝ (id : R2 → R2) = fun _ => ContinuousLinearMap.id ℝ R2 := by
      funext z; exact fderiv_id
    rw [this, fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
    exact hR

/-- **Lipschitz derivative** `‖DK x − DK y‖ ≤ factorC · d_s / s · dist x y`. -/
theorem lip_fderiv_factorCM (x y : R2) :
    ‖fderiv ℝ (factorCM U ε κ i θ).toFun x - fderiv ℝ (factorCM U ε κ i θ).toFun y‖ ≤
      factorC U * ampD ε κ i.size / i.size * dist x y :=
  lip_fderiv_of_norm_fderiv_fderiv_le (factorCM U ε κ i θ).contDiff_toFun
    (norm_fderiv_fderiv_factorCM_le U hS i θ) x y

theorem lip_fderiv_factorCM_inv (x y : R2) :
    ‖fderiv ℝ (factorCM U ε κ i θ).invFun x - fderiv ℝ (factorCM U ε κ i θ).invFun y‖ ≤
      factorC U * ampD ε κ i.size / i.size * dist x y :=
  lip_fderiv_of_norm_fderiv_fderiv_le (factorCM U ε κ i θ).contDiff_invFun
    (norm_fderiv_fderiv_factorCM_inv_le U hS i θ) x y

end Bounds

/-! ### Joint continuity in `(θ, x)` -/

theorem continuous_factorCM (ε κ : ℝ) (i : FactorIndex) :
    Continuous fun q : FactorParam × R2 => (factorCM U ε κ i q.1).toFun q.2 := by
  by_cases h : 5 ≤ i.l
  · simp only [factorCM_toFun_of_le U ε κ i _ h]
    exact continuous_perLift_param (fun θ => khatUnit U (ampD ε κ i.size) (clampParam θ))
      (U.continuous _) (factorSize_pos i) ((factorSize_le i h).trans (by norm_num)) _
  · simp only [factorCM_toFun_of_lt U ε κ i _ h]
    exact continuous_snd

theorem continuous_factorCM_inv (ε κ : ℝ) (i : FactorIndex) :
    Continuous fun q : FactorParam × R2 => (factorCM U ε κ i q.1).invFun q.2 := by
  by_cases h : 5 ≤ i.l
  · simp only [factorCM_invFun_of_le U i _ h]
    exact continuous_perLift_param (fun θ => (khatUnit U (ampD ε κ i.size) (clampParam θ)).symm)
      (U.continuous_inv _) (factorSize_pos i) ((factorSize_le i h).trans (by norm_num)) _
  · simp only [factorCM_invFun_of_lt U i _ h]
    exact continuous_snd

end TorusEoA

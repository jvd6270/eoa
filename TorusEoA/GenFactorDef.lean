import TorusEoA.GenFactor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Generating-function factors, part 2: the generating function and its smallness

The generating function `S(x, Y) = xY + ρ(x, Y) q_p(x, Y)` of the affine map
`u ↦ A u + c`, `A = exp(d' E(θ')) = [[α, β], [γ, δ]]`, `c = d' θ'.b`, where

  `q_p = (1/δ − 1) x Y − γ x²/(2δ) − (c₂/δ) x + β Y²/(2δ) + (c₁ − β c₂/δ) Y`.

The reciprocal `1/δ` is replaced by the smooth `rinv δ` (equal to `1/δ` for `δ ≥ 1/2`), so that
`(p, v) ↦ q_p v` is `C^∞` on all of `(ℝ × FactorParam) × R2`.

## Main definitions

* `gPhi p v = ∂ₓ(ρ q_p)(v) e₁` and `gPsi p v = ∂_Y(ρ q_p)(v) e₀`.

## Main results

* `exists_eps`: for `|d'| ≤ ε` and `‖θ'‖ ≤ 2`, `δ ≥ 1/2` and `gPhi`, `gPsi` are `1/5`-small in
  `C⁰` and `1/2`-small in `C¹` (compactness, no quantitative estimates).
-/

open Set Filter Topology
open scoped ContDiff NNReal

set_option linter.unusedSectionVars false

namespace TorusEoA

namespace GenFactor

/-- The basis vectors. -/
def e0 : R2 := Pi.single 0 1
def e1 : R2 := Pi.single 1 1

@[simp] theorem e0_zero : e0 0 = 1 := by simp [e0]
@[simp] theorem e0_one : e0 1 = 0 := by simp [e0]
@[simp] theorem e1_zero : e1 0 = 0 := by simp [e1]
@[simp] theorem e1_one : e1 1 = 1 := by simp [e1]

theorem eq_e (v : R2) : v = v 0 • e0 + v 1 • e1 := by
  funext i; fin_cases i <;> simp

theorem planeOp_apply (L : PlaneOp) (v : R2) : L v = v 0 • L e0 + v 1 • L e1 := by
  conv_lhs => rw [eq_e v]
  simp

/-- `det L` through the entries. -/
theorem det_R2 (L : R2 →L[ℝ] R2) : L.det = L e0 0 * L e1 1 - L e1 0 * L e0 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, e0, e1]

/-! ### Parametric derivatives -/

theorem contDiff_param_fderiv {Q F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Q → R2 → F}
    (hf : ContDiff ℝ ∞ fun z : Q × R2 => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : Q × R2 => fderiv ℝ (f z.1) z.2 :=
  ContDiff.fderiv (f := fun z w => f z.1 w) (g := Prod.snd)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)

/-! ### Smooth saturation and reciprocal -/

/-- A smooth saturation: the identity on `[−1, 1]`, bounded by `2`. -/
noncomputable def sat (t : ℝ) : ℝ := t * Real.smoothTransition ((4 - t ^ 2) / 3)

theorem contDiff_sat : ContDiff ℝ ∞ sat :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem sat_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : sat t = t := by
  have : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  rw [sat, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
    mul_one]

theorem sat_zero : sat 0 = 0 := by simp [sat]

theorem abs_sat_le (t : ℝ) : |sat t| ≤ 2 := by
  rcases le_or_gt 4 (t ^ 2) with h | h
  · rw [sat, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by norm_num)), mul_zero, abs_zero]
    norm_num
  · have ht : |t| < 2 := by nlinarith [abs_nonneg t, sq_abs t]
    rw [sat, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    nlinarith [Real.smoothTransition.le_one ((4 - t ^ 2) / 3),
      Real.smoothTransition.nonneg ((4 - t ^ 2) / 3), abs_nonneg t]

theorem rinv_denom_pos (δ : ℝ) : 0 < δ ^ 2 + Real.smoothTransition (1 - 2 * δ) := by
  rcases le_or_gt (1 / 2) δ with h | h
  · nlinarith [Real.smoothTransition.nonneg (1 - 2 * δ)]
  · nlinarith [Real.smoothTransition.pos_of_pos (x := 1 - 2 * δ) (by linarith), sq_nonneg δ]

/-- A smooth reciprocal, equal to `1/δ` for `δ ≥ 1/2`. -/
noncomputable def rinv (δ : ℝ) : ℝ := δ / (δ ^ 2 + Real.smoothTransition (1 - 2 * δ))

theorem contDiff_rinv : ContDiff ℝ ∞ rinv :=
  contDiff_id.div (contDiff_id.pow 2 |>.add (Real.smoothTransition.contDiff.comp (by fun_prop)))
    fun δ => (rinv_denom_pos δ).ne'

theorem rinv_eq {δ : ℝ} (h : 1 / 2 ≤ δ) : rinv δ = δ⁻¹ := by
  rw [rinv, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  have : δ ≠ 0 := by positivity
  field_simp

/-! ### The affine data and the generating function -/

/-- The linear part `A = exp(d' E(θ'))`. -/
noncomputable def expOp (p : ℝ × FactorParam) : PlaneOp :=
  NormedSpace.exp (p.1 • traceless (toEB p.2).1)

theorem contDiff_toEB_fst : ContDiff ℝ ∞ fun θ : FactorParam => (toEB θ).1 := by
  have h : ∀ k : Fin 5, ContDiff ℝ ∞ fun θ : FactorParam => θ k := fun k =>
    contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) k
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) ?_
  · fin_cases i
    · exact h _
    · exact h _
  · exact h _

theorem contDiff_expOp : ContDiff ℝ ∞ expOp := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : PlaneOp → PlaneOp) :=
    contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt
  exact he.comp (contDiff_fst.smul (traceless.contDiff.comp (contDiff_toEB_fst.comp contDiff_snd)))

/-- The translation part `c = d' θ'.b`. -/
noncomputable def cvec (p : ℝ × FactorParam) : R2 := p.1 • p.2.b

theorem contDiff_cvec : ContDiff ℝ ∞ cvec := by
  unfold cvec FactorParam.b
  exact contDiff_fst.smul (contDiff_pi.2 fun i => by fun_prop)

/-- Entries of `A`. -/
noncomputable def αc (p : ℝ × FactorParam) : ℝ := expOp p e0 0
noncomputable def γc (p : ℝ × FactorParam) : ℝ := expOp p e0 1
noncomputable def βc (p : ℝ × FactorParam) : ℝ := expOp p e1 0
noncomputable def δc (p : ℝ × FactorParam) : ℝ := expOp p e1 1

/-- The quadratic polynomial `a xY + b x² + c x + d Y² + e Y`. -/
def quad (a b c d e : ℝ) (v : R2) : ℝ :=
  a * (v 0 * v 1) + b * (v 0 * v 0) + c * v 0 + d * (v 1 * v 1) + e * v 1

theorem hasFDerivAt_quad (a b c d e : ℝ) (w : R2) :
    HasFDerivAt (quad a b c d e)
      (a • (w 0 • ContinuousLinearMap.proj 1 + w 1 • ContinuousLinearMap.proj 0) +
        b • (w 0 • ContinuousLinearMap.proj 0 + w 0 • ContinuousLinearMap.proj 0) +
        c • ContinuousLinearMap.proj 0 +
        d • (w 1 • ContinuousLinearMap.proj 1 + w 1 • ContinuousLinearMap.proj 1) +
        e • ContinuousLinearMap.proj 1 : R2 →L[ℝ] ℝ) w := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  exact (((((h0.mul h1).const_mul a).add ((h0.mul h0).const_mul b)).add (h0.const_mul c)).add
    ((h1.mul h1).const_mul d)).add (h1.const_mul e)

theorem fderiv_quad_e0 (a b c d e : ℝ) (w : R2) :
    fderiv ℝ (quad a b c d e) w e0 = a * w 1 + 2 * b * w 0 + c := by
  rw [(hasFDerivAt_quad a b c d e w).fderiv]
  simp
  ring

theorem fderiv_quad_e1 (a b c d e : ℝ) (w : R2) :
    fderiv ℝ (quad a b c d e) w e1 = a * w 0 + 2 * d * w 1 + e := by
  rw [(hasFDerivAt_quad a b c d e w).fderiv]
  simp
  ring

theorem contDiff_quad_param {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {a b c d e : Q → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ fun z : Q × R2 => quad (a z.1) (b z.1) (c z.1) (d z.1) (e z.1) z.2 := by
  unfold quad
  have h0 : ContDiff ℝ ∞ fun z : Q × R2 => z.2 0 :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : Q × R2 => z.2 1 :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1).comp contDiff_snd
  have ha' : ContDiff ℝ ∞ fun z : Q × R2 => a z.1 := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ fun z : Q × R2 => b z.1 := hb.comp contDiff_fst
  have hc' : ContDiff ℝ ∞ fun z : Q × R2 => c z.1 := hc.comp contDiff_fst
  have hd' : ContDiff ℝ ∞ fun z : Q × R2 => d z.1 := hd.comp contDiff_fst
  have he' : ContDiff ℝ ∞ fun z : Q × R2 => e z.1 := he.comp contDiff_fst
  exact ((((ha'.mul (h0.mul h1)).add (hb'.mul (h0.mul h0))).add (hc'.mul h0)).add
    (hd'.mul (h1.mul h1))).add (he'.mul h1)

/-- The coefficients of `q_p`. -/
noncomputable def qa (p : ℝ × FactorParam) : ℝ := rinv (δc p) - 1
noncomputable def qb (p : ℝ × FactorParam) : ℝ := -(rinv (δc p) * γc p) / 2
noncomputable def qc (p : ℝ × FactorParam) : ℝ := -(rinv (δc p) * cvec p 1)
noncomputable def qd (p : ℝ × FactorParam) : ℝ := rinv (δc p) * βc p / 2
noncomputable def qe (p : ℝ × FactorParam) : ℝ := cvec p 0 - rinv (δc p) * βc p * cvec p 1

/-- `q_p = S − xY`. -/
noncomputable def qfun (p : ℝ × FactorParam) (v : R2) : ℝ :=
  quad (qa p) (qb p) (qc p) (qd p) (qe p) v

/-- `ρ q_p`. -/
noncomputable def Gfun (p : ℝ × FactorParam) (v : R2) : ℝ := cutoff v * qfun p v

theorem contDiff_entry (u : R2) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × FactorParam => expOp p u i :=
  (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ R2 u).contDiff.comp contDiff_expOp)

theorem contDiff_Gfun : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => Gfun z.1 z.2 := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × FactorParam => rinv (δc p) :=
    contDiff_rinv.comp (contDiff_entry e1 1)
  have hc0 : ContDiff ℝ ∞ fun p : ℝ × FactorParam => cvec p 0 :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0).comp contDiff_cvec
  have hc1 : ContDiff ℝ ∞ fun p : ℝ × FactorParam => cvec p 1 :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1).comp contDiff_cvec
  have hq := contDiff_quad_param (a := qa) (b := qb) (c := qc) (d := qd) (e := qe)
    (hr.sub contDiff_const) ((hr.mul (contDiff_entry e0 1)).neg.div_const 2) (hr.mul hc1).neg
    ((hr.mul (contDiff_entry e1 0)).div_const 2) (hc0.sub ((hr.mul (contDiff_entry e1 0)).mul hc1))
  exact (contDiff_cutoff.comp contDiff_snd).mul hq

/-- `ℓ ↦ ℓ(e₀) e₁` and `ℓ ↦ ℓ(e₁) e₀`. -/
noncomputable def L0 : (R2 →L[ℝ] ℝ) →L[ℝ] R2 := (ContinuousLinearMap.apply ℝ ℝ e0).smulRight e1
noncomputable def L1 : (R2 →L[ℝ] ℝ) →L[ℝ] R2 := (ContinuousLinearMap.apply ℝ ℝ e1).smulRight e0

@[simp] theorem L0_apply (ℓ : R2 →L[ℝ] ℝ) : L0 ℓ = ℓ e0 • e1 := rfl
@[simp] theorem L1_apply (ℓ : R2 →L[ℝ] ℝ) : L1 ℓ = ℓ e1 • e0 := rfl

/-- `Φ(v) = v + ∂ₓ(ρq)(v) e₁` and `Ψ(v) = v + ∂_Y(ρq)(v) e₀`. -/
noncomputable def gPhi (p : ℝ × FactorParam) (v : R2) : R2 := L0 (fderiv ℝ (Gfun p) v)
noncomputable def gPsi (p : ℝ × FactorParam) (v : R2) : R2 := L1 (fderiv ℝ (Gfun p) v)

theorem contDiff_DGfun :
    ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => fderiv ℝ (Gfun z.1) z.2 :=
  contDiff_param_fderiv contDiff_Gfun

theorem contDiff_gPhi : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => gPhi z.1 z.2 :=
  L0.contDiff.comp contDiff_DGfun

theorem contDiff_gPsi : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => gPsi z.1 z.2 :=
  L1.contDiff.comp contDiff_DGfun

/-! ### Vanishing: outside the disk and at the zero parameter -/

theorem Gfun_eventually_zero (p : ℝ × FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    Gfun p =ᶠ[𝓝 v] 0 := by
  have ho : IsOpen {u : R2 | 15 < sqNorm u} := isOpen_lt continuous_const continuous_sqNorm
  filter_upwards [ho.mem_nhds (lt_sqNorm_of_le_norm hv)] with u hu
  simp [Gfun, cutoff_eq_zero (le_of_lt hu)]

theorem gPhi_eventually_zero (p : ℝ × FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    gPhi p =ᶠ[𝓝 v] 0 := by
  filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) (Gfun_eventually_zero p hv)] with u hu
  simp [gPhi, hu]

theorem gPsi_eventually_zero (p : ℝ × FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    gPsi p =ᶠ[𝓝 v] 0 := by
  filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) (Gfun_eventually_zero p hv)] with u hu
  simp [gPsi, hu]

theorem qfun_eq_zero {p : ℝ × FactorParam} (hA : expOp p = 1) (hc : cvec p = 0) (v : R2) :
    qfun p v = 0 := by
  have hδ : δc p = 1 := by simp [δc, hA]
  have hr : rinv (δc p) = 1 := by rw [hδ, rinv_eq (by norm_num), inv_one]
  simp [qfun, quad, qa, qb, qc, qd, qe, hr, hc, γc, βc, hA]

theorem Gfun_eq_zero {p : ℝ × FactorParam} (hA : expOp p = 1) (hc : cvec p = 0) :
    Gfun p = 0 := funext fun v => by simp [Gfun, qfun_eq_zero hA hc]

theorem expOp_zero (θ : FactorParam) : expOp (0, θ) = 1 := by simp [expOp]

theorem cvec_zero (θ : FactorParam) : cvec (0, θ) = 0 := by simp [cvec]

theorem gPhi_zero (θ : FactorParam) (v : R2) : gPhi (0, θ) v = 0 := by
  simp [gPhi, Gfun_eq_zero (expOp_zero θ) (cvec_zero θ)]

theorem gPsi_zero (θ : FactorParam) (v : R2) : gPsi (0, θ) v = 0 := by
  simp [gPsi, Gfun_eq_zero (expOp_zero θ) (cvec_zero θ)]

theorem fderiv_gPhi_zero (θ : FactorParam) (v : R2) : fderiv ℝ (gPhi (0, θ)) v = 0 := by
  have : gPhi (0, θ) = fun _ => 0 := funext (gPhi_zero θ)
  simp [this]

theorem fderiv_gPsi_zero (θ : FactorParam) (v : R2) : fderiv ℝ (gPsi (0, θ)) v = 0 := by
  have : gPsi (0, θ) = fun _ => 0 := funext (gPsi_zero θ)
  simp [this]

end GenFactor

end TorusEoA

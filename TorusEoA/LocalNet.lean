import TorusEoA.BoxProp
import TorusEoA.LocalControl
import TorusEoA.GridCount

/-!
# `lem:local` at the net scale, and the unconditional `prop:box`

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, `lem:local`
(L985–1006), used at the net scale in the bridge (eq:bridge, L1062–1068).

* `segProd_comp_segProd`, `norm_segProd_le`: segment products from products from the start; with
  `|det| = 1` and all prefix products `≤ M`, every segment product is `≤ 2M²` (`M' = M²` in
  the paper, up to the factor `2` of sup norms).
* `segProd_eq_fderiv_chainMap`: at the origin the derivative of `chainMap` is `segProd`.
* `norm_fderiv_fderiv_shift_le`, `FactorScheme.letter_fderiv_lip`: the uniform `C²` bound
  `C₂ = L⁴` for all letters (generators via `deriv_lip`; inverses via
  `D(h⁻¹)(z) = (D h (h⁻¹ z))⁻¹`).
* **`FactorScheme.local_det`**: deterministic `lem:local` for a signed path from a lift of the
  source, instantiating `LocalControl.lean` (`localControl_pos`, `localControl_deriv2` and the
  mean value theorem for the derivative).
* `eventually_local_arith`, `local_arith_pure`: the scales (`4096 n L⁴ M⁶ e^{r B √3^r} ≤ e^T`).
* **`FactorScheme.localNet`**: `LocalNet B J K` for every factor scheme, assuming `1 ≤ B`,
  `1 ≤ J`, `B^{2K} ≤ 3^J` (`4 ≤ K` is not needed here).
* **`FactorScheme.box_ae`**: `prop:box` (eq:jet) for almost every pair and all large `r`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-! ### Products along a segment -/

lemma segProd_comp_segProd (A : ℕ → R2 →L[ℝ] R2) {i j : ℕ} (h : i ≤ j) :
    (segProd A i j).comp (segProd A 0 i) = segProd A 0 j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [segProd_self, ContinuousLinearMap.id_comp]
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · rw [segProd_succ A (Nat.lt_succ_iff.1 h'), segProd_succ A (Nat.zero_le j),
        ContinuousLinearMap.comp_assoc, ih (Nat.lt_succ_iff.1 h')]
    · rw [segProd_self, ContinuousLinearMap.id_comp]

/-- If all products from `0` have norm `≤ M` and determinant `±1`, every segment product has
norm `≤ 2 M²` (sup norms). -/
lemma norm_segProd_le (A : ℕ → R2 →L[ℝ] R2) {n : ℕ} {M : ℝ}
    (hM : ∀ j ≤ n, ‖segProd A 0 j‖ ≤ M) (hdet : ∀ j ≤ n, |(segProd A 0 j).det| = 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : ‖segProd A i j‖ ≤ 2 * M ^ 2 := by
  set P := segProd A 0 i
  have hP := hdet i (hij.trans hj)
  have hPM := hM i (hij.trans hj)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hPM
  have hinj : Function.Injective (P : R2 →ₗ[ℝ] R2) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := norm_le_two_mul_opNorm_mul_norm_apply P hP u
    simp only [ContinuousLinearMap.coe_coe] at hu
    rw [hu, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨u, rfl⟩ := hsurj v
  simp only [ContinuousLinearMap.coe_coe]
  have e : segProd A i j (P u) = segProd A 0 j u := by
    rw [← segProd_comp_segProd A hij]; rfl
  rw [e]
  have h1 := norm_le_two_mul_opNorm_mul_norm_apply P hP u
  calc ‖segProd A 0 j u‖ ≤ M * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM j hj) (norm_nonneg _))
    _ ≤ M * (2 * M * ‖P u‖) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 2 * M ^ 2 * ‖P u‖ := by ring

/-- At the origin, the derivative of the composite map is the product of one-step derivatives. -/
lemma segProd_eq_fderiv_chainMap {φ : ℕ → R2 → R2} (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) (j : ℕ) :
    segProd (fun i => fderiv ℝ (φ i) 0) 0 j = fderiv ℝ (chainMap φ j) 0 := by
  have hc0 : ∀ j, chainMap φ j 0 = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => show φ j (chainMap φ j 0) = 0; rw [ih, hφ0]
  induction j with
  | zero => rw [segProd_self]; exact fderiv_fun_id.symm
  | succ j ih =>
    rw [segProd_succ _ (Nat.zero_le j), fderiv_chainMap_succ hφ, ih, hc0]

/-- A translated and recentred map has Hessian bounded by the Lipschitz constant of the
derivative. -/
lemma norm_fderiv_fderiv_shift_le {f : R2 → R2} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ z z' : R2, ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ C * dist z z') (c v : R2) :
    ‖fderiv ℝ (fderiv ℝ (fun v => f (v + c) - f c)) v‖ ≤ C := by
  have e : fderiv ℝ (fun v => f (v + c) - f c) = fun v => fderiv ℝ f (v + c) := by
    funext v
    rw [fderiv_sub_const, fderiv_comp_add_right]
  rw [e]
  have hL : LipschitzWith ⟨C, hC⟩ (fun v => fderiv ℝ f (v + c)) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [dist_eq_norm]
    show _ ≤ C * dist z z'
    refine (hlip _ _).trans_eq ?_
    rw [dist_add_right]
  exact norm_fderiv_le_of_lipschitz ℝ hL

namespace FactorScheme

variable (Sc : FactorScheme)

/-- **Uniform `C²` bound for the letters**: the derivative of every letter (generators and
their inverses) is `L⁴`-Lipschitz on the plane, uniformly in the pair. For the inverses this
uses `D(h⁻¹)(z) = (D h (h⁻¹ z))⁻¹`, `‖D h^{±1}‖ ≤ L` and `deriv_lip`. -/
theorem letter_fderiv_lip (ω : ParamSpace) (a : Bool × Bool) (z z' : R2) :
    ‖fderiv ℝ ((Sc.pair ω).letterCM a).toFun z - fderiv ℝ ((Sc.pair ω).letterCM a).toFun z'‖ ≤
      Sc.L ^ 4 * dist z z' := by
  have hL1 : 1 ≤ Sc.L := Sc.one_le_L
  have hL0 : 0 ≤ Sc.L := by linarith
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  obtain ⟨g, s⟩ := a
  set h := (Sc.pair ω).sel g with hh
  cases s
  · have hl : (Sc.pair ω).letterCM (g, false) = h.inv := rfl
    rw [hl]
    show ‖fderiv ℝ h.invFun z - fderiv ℝ h.invFun z'‖ ≤ Sc.L ^ 4 * dist z z'
    have hXY : ∀ z, (fderiv ℝ h.invFun z).comp (fderiv ℝ h.toFun (h.invFun z)) =
        ContinuousLinearMap.id ℝ R2 := fun z => by
      have := h.fderiv_inv_comp (h.invFun z)
      rwa [h.right_inv] at this
    have hYX : ∀ z, (fderiv ℝ h.toFun (h.invFun z)).comp (fderiv ℝ h.invFun z) =
        ContinuousLinearMap.id ℝ R2 := fun z => h.inv.fderiv_inv_comp z
    have hX : ∀ z, ‖fderiv ℝ h.invFun z‖ ≤ Sc.L := fun z => (Sc.bound ω g (tproj z)).2
    have hinv : dist (h.invFun z) (h.invFun z') ≤ Sc.L * dist z z' := by
      have hdiff : ∀ v ∈ (Set.univ : Set R2), DifferentiableAt ℝ h.invFun v := fun v _ =>
        (h.contDiff_invFun.differentiable (by norm_num)) v
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff (fun v _ => hX v)
        (Set.mem_univ z') (Set.mem_univ z)
      rwa [← dist_eq_norm, ← dist_eq_norm] at hmv
    have hY : ‖fderiv ℝ h.toFun (h.invFun z') - fderiv ℝ h.toFun (h.invFun z)‖ ≤
        Sc.L * (Sc.L * dist z z') := by
      have := Sc.deriv_lip ω g (tproj (h.invFun z')) (tproj (h.invFun z))
      rw [ConservativeMap.derT_tproj, ConservativeMap.derT_tproj] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_comm]
      exact (dist_tproj_le_dist _ _).trans hinv
    have e : fderiv ℝ h.invFun z - fderiv ℝ h.invFun z' =
        ((fderiv ℝ h.invFun z).comp (fderiv ℝ h.toFun (h.invFun z') -
          fderiv ℝ h.toFun (h.invFun z))).comp (fderiv ℝ h.invFun z') := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hXY,
        ContinuousLinearMap.comp_assoc, hYX, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]
    rw [e]
    calc _ ≤ ‖fderiv ℝ h.invFun z‖ * ‖fderiv ℝ h.toFun (h.invFun z') -
            fderiv ℝ h.toFun (h.invFun z)‖ * ‖fderiv ℝ h.invFun z'‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ Sc.L * (Sc.L * (Sc.L * dist z z')) * Sc.L :=
          mul_le_mul (mul_le_mul (hX z) hY (norm_nonneg _) hL0) (hX z') (norm_nonneg _)
            (by positivity)
      _ = Sc.L ^ 4 * dist z z' := by ring
  · have hl : (Sc.pair ω).letterCM (g, true) = h := rfl
    rw [hl]
    have := Sc.deriv_lip ω g (tproj z) (tproj z')
    rw [ConservativeMap.derT_tproj, ConservativeMap.derT_tproj] at this
    refine this.trans ?_
    have hL4 : Sc.L ≤ Sc.L ^ 4 := by
      calc Sc.L = Sc.L ^ 1 := (pow_one _).symm
        _ ≤ Sc.L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    exact mul_le_mul hL4 (dist_tproj_le_dist _ _) dist_nonneg (by positivity)

/-- **`lem:local`, deterministic form** for a signed path `u` from a lift `p` of the source:
if every prefix derivative at `p` has norm `≤ M` (slowness), and the displacement `q - p` is
at most `δ` with `4 n L⁴ (2M²)³ δ ≤ 1` and `4 M² δ ≤ 1`, then every prefix moves `q` within
`4 M² δ` of its image of `p`, and the derivative of the whole path moves by at most
`8 n L⁴ (2M²)³ δ`. This instantiates `LocalControl.lean` with `M' = 2M²`, `C₂ = L⁴`. -/
theorem local_det (ω : ParamSpace) (u : List (Bool × Bool)) (p q : R2) {M δ : ℝ}
    (hslow : ∀ j ≤ u.length, ‖((Sc.pair ω).signedCM (u.take j)).derT (tproj p)‖ ≤ M)
    (hδ : ‖q - p‖ ≤ δ)
    (hsmall : 4 * u.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * δ ≤ 1)
    (hchart : 2 * (2 * M ^ 2) * δ ≤ 1) :
    (∀ j ≤ u.length, ‖((Sc.pair ω).signedCM (u.take j)).toFun q -
        ((Sc.pair ω).signedCM (u.take j)).toFun p‖ ≤ 2 * (2 * M ^ 2) * δ) ∧
    ‖fderiv ℝ ((Sc.pair ω).signedCM u).toFun q - fderiv ℝ ((Sc.pair ω).signedCM u).toFun p‖ ≤
      8 * u.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * δ := by
  set F := Sc.pair ω with hF
  set n := u.length with hn
  set H : ℕ → ConservativeMap := fun j => F.signedCM (u.take j) with hH
  set g : ℕ → ConservativeMap := fun i => F.letterCM (u.getD i (true, true)) with hg
  set Pt : ℕ → R2 := fun j => (H j).toFun p with hPt
  set φ : ℕ → R2 → R2 := fun i v => (g i).toFun (v + Pt i) - (g i).toFun (Pt i) with hφdef
  have hL1 : 1 ≤ Sc.L := Sc.one_le_L
  have hstep : ∀ i < n, ∀ z, (H (i + 1)).toFun z = (g i).toFun ((H i).toFun z) := by
    intro i hi z
    simp only [hH, hg]
    rw [List.take_succ_eq_append_getElem hi, ConservativePair.signedCM_append_toFun,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  have hφ : ∀ i, ContDiff ℝ 2 (φ i) := fun i =>
    ((g i).contDiff_toFun.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hφ0 : ∀ i, φ i 0 = 0 := fun i => by simp [hφdef]
  have hchain : ∀ j ≤ n, chainMap φ j = fun v => (H j).toFun (v + p) - (H j).toFun p := by
    intro j
    induction j with
    | zero =>
      intro _
      funext v
      simp [hH, chainMap, ConservativePair.signedCM, ConservativeMap.id]
    | succ j ih =>
      intro hj
      funext v
      have ih' := congrFun (ih (by omega)) v
      show φ j (chainMap φ j v) = _
      rw [ih', hstep j (by omega), hstep j (by omega)]
      simp only [hφdef, hPt, sub_add_cancel]
  have hfd : ∀ j ≤ n, ∀ z, fderiv ℝ (chainMap φ j) z = fderiv ℝ (H j).toFun (z + p) := by
    intro j hj z
    rw [hchain j hj, fderiv_sub_const, fderiv_comp_add_right]
  have hD2 : ∀ i < n, ∀ y : R2, ‖y‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ (φ i)) y‖ ≤ Sc.L ^ 4 :=
    fun i _ y _ => norm_fderiv_fderiv_shift_le (by positivity) (Sc.letter_fderiv_lip ω _) _ y
  set A : ℕ → R2 →L[ℝ] R2 := fun i => fderiv ℝ (φ i) 0 with hA
  have hA0 : ∀ j ≤ n, segProd A 0 j = fderiv ℝ (H j).toFun p := by
    intro j hj
    rw [segProd_eq_fderiv_chainMap hφ hφ0, hfd j hj, zero_add]
  have hM : ∀ j ≤ n, ‖segProd A 0 j‖ ≤ M := fun j hj => by
    rw [hA0 j hj]; exact hslow j hj
  have hdet : ∀ j ≤ n, |(segProd A 0 j).det| = 1 := fun j hj => by
    rw [hA0 j hj]; exact (H j).abs_det p
  have hP : ∀ i j, i ≤ j → j ≤ n → ‖segProd A i j‖ ≤ 2 * M ^ 2 :=
    fun i j hij hj => norm_segProd_le A hM hdet hij hj
  have hM' : 0 ≤ 2 * M ^ 2 := by positivity
  have hc : 0 ≤ 4 * (n : ℝ) * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 := by positivity
  -- conditions at any point of the ball of radius `‖q - p‖`
  have hρz : ∀ z : R2, ‖z‖ ≤ ‖q - p‖ → 2 * (2 * M ^ 2) * ‖z‖ ≤ 1 := fun z hz =>
    (mul_le_mul_of_nonneg_left (hz.trans hδ) (by positivity)).trans hchart
  have hsz : ∀ z : R2, ‖z‖ ≤ ‖q - p‖ → 4 * n * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * ‖z‖ ≤ 1 :=
    fun z hz => (mul_le_mul_of_nonneg_left (hz.trans hδ) hc).trans hsmall
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := (localControl_pos hφ hφ0 (by positivity) hD2 hP (hρz _ le_rfl)
      (hsz _ le_rfl) j hj).2
    rw [hchain j hj] at h
    simp only [sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  · have hdiff : Differentiable ℝ (fderiv ℝ (chainMap φ n)) :=
      ((contDiff_chainMap hφ n).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)
    have hbd : ∀ z ∈ closedBall (0 : R2) ‖q - p‖,
        ‖fderiv ℝ (fderiv ℝ (chainMap φ n)) z‖ ≤ 8 * n * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 := by
      intro z hz
      have hz' := mem_closedBall_zero_iff.1 hz
      exact localControl_deriv2 hφ hφ0 (by positivity) hD2 hP (hρz z hz') (hsz z hz') n le_rfl
    have hmv := (convex_closedBall (0 : R2) ‖q - p‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) hbd (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_zero_iff.2 le_rfl)
    rw [hfd n le_rfl, hfd n le_rfl, zero_add, sub_add_cancel, sub_zero] at hmv
    have hHn : H n = F.signedCM u := by simp only [hH, hn, List.take_length]
    rw [hHn] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left hδ (by positivity))

/-! ### Scales -/

/-- **The scales of `lem:local` at the net**: with `n = 3^r`, `M = exp(n^{2/3})`,
`T = n^{3/4}` and `√3^r = n^{1/2}`, eventually `4096 n L⁴ M⁶ e^{r B √3^r} ≤ e^T`. -/
lemma eventually_local_arith {B : ℝ} (hB : 1 ≤ B) {L : ℝ} (hL : 1 ≤ L) :
    ∀ᶠ r : ℕ in atTop, 4096 * ((3 ^ r : ℕ) : ℝ) * L ^ 4 *
      Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 6 * Real.exp (r * (B * Real.sqrt 3 ^ r)) ≤
        Real.exp (boxT r) := by
  set b : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 12) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  set c₀ := Real.log (4096 * L ^ 4) with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 4) hL])
  set C := c₀ + 18 + B with hC
  have hC0 : 0 < C := by linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hb1
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C))),
    eventually_ge_atTop 1] with r hr hr1
  obtain ⟨e12, e6, e8, e9⟩ := tuple_scales r
  rw [← hb] at e12 e6 e8 e9
  set ρ := b ^ r with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hb1.le
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  simp only [pow_one] at hr
  have hCr : 2 * C * r ≤ ρ := by
    have := (div_le_div_iff₀ hρ0 (by positivity : (0 : ℝ) < 2 * C)).1 hr
    linarith
  have hn : ((3 ^ r : ℕ) : ℝ) = ρ ^ 12 := by push_cast; exact e12
  have hM : ((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = ρ ^ 8 := by push_cast; exact e8
  have hT : boxT r = ρ ^ 9 := e9
  rw [hM, hn, hT, e6]
  have h4096 : 4096 * L ^ 4 = Real.exp c₀ := (Real.exp_log (by positivity)).symm
  have hρexp : ρ ^ 12 ≤ Real.exp (12 * ρ) := by
    have h1 : ρ ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
    calc ρ ^ 12 ≤ Real.exp ρ ^ 12 := pow_le_pow_left₀ hρ0.le h1 12
      _ = Real.exp (12 * ρ) := by rw [← Real.exp_nat_mul]; norm_num
  calc 4096 * ρ ^ 12 * L ^ 4 * Real.exp (ρ ^ 8) ^ 6 * Real.exp (r * (B * ρ ^ 6))
      = (4096 * L ^ 4) * ρ ^ 12 * Real.exp (ρ ^ 8) ^ 6 * Real.exp (r * (B * ρ ^ 6)) := by ring
    _ ≤ Real.exp c₀ * Real.exp (12 * ρ) * Real.exp (ρ ^ 8) ^ 6 * Real.exp (r * (B * ρ ^ 6)) := by
        rw [h4096]; gcongr
    _ = Real.exp (c₀ + 12 * ρ + 6 * ρ ^ 8 + r * (B * ρ ^ 6)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
    _ ≤ Real.exp (ρ ^ 9) := by
        apply Real.exp_le_exp.2
        have h8 : 1 ≤ ρ ^ 8 := one_le_pow₀ hρ1
        have h6 : ρ ^ 6 ≤ ρ ^ 8 := pow_le_pow_right₀ hρ1 (by norm_num)
        have h1 : ρ ≤ ρ ^ 8 := by
          calc ρ = ρ ^ 1 := (pow_one _).symm
            _ ≤ ρ ^ 8 := pow_le_pow_right₀ hρ1 (by norm_num)
        have hB0 : 0 ≤ B := by linarith
        set Z := (r : ℝ) * ρ ^ 8 with hZ
        have hρZ : ρ ^ 8 ≤ Z := le_mul_of_one_le_left (by positivity) hr1'
        have hZ1 : 1 ≤ Z := h8.trans hρZ
        have k1 : c₀ ≤ c₀ * Z := le_mul_of_one_le_right hc₀0 hZ1
        have k2 : 12 * ρ ≤ 12 * Z := by linarith
        have k3 : 6 * ρ ^ 8 ≤ 6 * Z := by linarith
        have k4 : (r : ℝ) * (B * ρ ^ 6) ≤ B * Z := by
          rw [hZ, show (r : ℝ) * (B * ρ ^ 6) = B * (r * ρ ^ 6) by ring]
          gcongr
        have hCr' : C * r ≤ ρ := by
          have : 0 ≤ C * r := by positivity
          linarith [show 2 * C * r = 2 * (C * r) by ring]
        have k5 : C * Z ≤ ρ ^ 9 := by
          rw [hZ, show ρ ^ 9 = ρ * ρ ^ 8 by ring, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hCr' (by positivity)
        have eC : C * Z = c₀ * Z + 18 * Z + B * Z := by rw [hC]; ring
        linarith

/-- The pure inequalities used by `localNet`, with `Q = n L⁴ M⁶ X`, `4096 Q ≤ e^T`,
`δ ≤ e^{−7T}`, `e^T e^{−7T} = e^{−6T} ≤ e^{−2T} ≤ 1`. -/
lemma local_arith_pure {n L M X δ eT e7 e6 e2 : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hX : 1 ≤ X) (hδ0 : 0 ≤ δ) (hδ : δ ≤ e7) (hQ : 4096 * n * L ^ 4 * M ^ 6 * X ≤ eT)
    (he : eT * e7 = e6) (he6 : e6 ≤ e2) (he2 : e2 ≤ 1) :
    4 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * δ ≤ 1 ∧ 2 * (2 * M ^ 2) * δ ≤ 1 ∧
      2 * (2 * M ^ 2) * δ * X ≤ 1 / 64 ∧ 2 * (2 * M ^ 2) * δ ≤ e6 / 2 ∧
      8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * δ ≤ e2 := by
  set Q := n * L ^ 4 * M ^ 6 * X with hQdef
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hM6 : M ^ 6 = M ^ 2 * M ^ 4 := by ring
  have hnL : 1 ≤ n * L ^ 4 := by nlinarith
  have hQ1 : M ^ 2 * X ≤ Q := by
    rw [hQdef, hM6]
    have : 0 ≤ M ^ 2 * X := by positivity
    have : 1 ≤ n * L ^ 4 * M ^ 4 := by nlinarith
    nlinarith
  have hQ0 : 0 ≤ Q := by positivity
  have hQ2 : n * L ^ 4 * M ^ 6 ≤ Q := by
    rw [hQdef]; have : 0 ≤ n * L ^ 4 * M ^ 6 := by positivity
    nlinarith
  have hQδ : 4096 * (Q * δ) ≤ e6 := by
    have he7 : 0 ≤ e7 := hδ0.trans hδ
    calc 4096 * (Q * δ) ≤ 4096 * (Q * e7) := by gcongr
      _ = (4096 * n * L ^ 4 * M ^ 6 * X) * e7 := by rw [hQdef]; ring
      _ ≤ eT * e7 := by gcongr
      _ = e6 := he
  have hM2X : M ^ 2 ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) hX) hQ1
  have h1 : M ^ 2 * δ ≤ Q * δ := mul_le_mul_of_nonneg_right hM2X hδ0
  have h2 : M ^ 2 * X * δ ≤ Q * δ := mul_le_mul_of_nonneg_right hQ1 hδ0
  have h3 : n * L ^ 4 * M ^ 6 * δ ≤ Q * δ := mul_le_mul_of_nonneg_right hQ2 hδ0
  have e1 : 4 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * δ = 32 * (n * L ^ 4 * M ^ 6 * δ) := by ring
  have e2' : 8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * δ = 64 * (n * L ^ 4 * M ^ 6 * δ) := by ring
  have hQδ0 : 0 ≤ Q * δ := mul_nonneg hQ0 hδ0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; linarith
  · linarith
  · have : 2 * (2 * M ^ 2) * δ * X = 4 * (M ^ 2 * X * δ) := by ring
    rw [this]; linarith
  · linarith
  · rw [e2']; linarith

end FactorScheme

lemma abs_frameOf_sub_le (X Y : R2 →L[ℝ] R2) (j : Fin 2) :
    |(frameOf X).1 j - (frameOf Y).1 j| ≤ ‖X - Y‖ ∧
      |(frameOf X).2 j - (frameOf Y).2 j| ≤ ‖X - Y‖ := by
  have h0 := frame_entry_le (X - Y) 0 j
  have h1 := frame_entry_le (X - Y) 1 j
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, Matrix.sub_apply] at h0 h1
  exact ⟨h0, h1⟩

lemma inv_netN_le (r : ℕ) : 1 / (netN r : ℝ) ≤ Real.exp (-7 * boxT r) := by
  have h : Real.exp (7 * boxT r) ≤ netN r := Nat.le_ceil _
  have hN : (0 : ℝ) < netN r := (Real.exp_pos _).trans_le h
  rw [div_le_iff₀ hN]
  calc (1 : ℝ) = Real.exp (-7 * boxT r) * Real.exp (7 * boxT r) := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
    _ ≤ Real.exp (-7 * boxT r) * netN r := by gcongr

lemma exp_neg_le_treeDelta {B : ℝ} (hB : 1 ≤ B) {J K : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) (r : ℕ) :
    Real.exp (-(r * (B * Real.sqrt 3 ^ r))) ≤ ConservativePair.treeDelta B J r (K * r) := by
  rw [ConservativePair.treeDelta]
  apply Real.exp_le_exp.2
  have := pow_ceil_le_sqrt_three hB hJ hBKJ r
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left this hr)

namespace FactorScheme

variable (Sc : FactorScheme)

/-- **`lem:local` at the net scale** (L985–1006, L1064), for every factor scheme: for all
large `r`, uniformly in the pair, moving the source of a slow reduced path by at most the mesh
`1/⌈e^{7T}⌉` moves every vertex by at most `τ/4`, the endpoint by at most `1/⌈e^{6T}⌉`, and
every entry of the final derivative by at most `e^{−2T}`. -/
theorem localNet {B : ℝ} (hB : 1 ≤ B) {J K : ℕ} (hJ : 1 ≤ J) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    Sc.LocalNet B J K := by
  filter_upwards [eventually_local_arith hB Sc.one_le_L] with r hr
  intro ω x y hxy w hw hslow
  set M := Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) with hMdef
  set X := Real.exp (r * (B * Real.sqrt 3 ^ r)) with hXdef
  have hlen : w.reverse.length = 3 ^ r := by
    rw [List.length_reverse]; exact (ConservativePair.mem_reducedWords.1 hw).1
  have hT1 := one_le_boxT r
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hn1 : (1 : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5⟩ := local_arith_pure (δ := Real.exp (-7 * boxT r))
    (e7 := Real.exp (-7 * boxT r)) (e6 := Real.exp (-6 * boxT r)) (e2 := boxW r) hn1
    Sc.one_le_L hM1 hX1 (Real.exp_pos _).le le_rfl hr
    (by rw [← Real.exp_add]; ring_nf)
    (by rw [boxW]; exact Real.exp_le_exp.2 (by linarith))
    ((boxW_le r).trans (by norm_num))
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q', rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨k, hk⟩ := exists_rep_dist_eq p q'
  set q := q' + lat k with hq
  have hqy : tproj q' = tproj q := (tproj_add_lat q' k).symm
  have hδ : ‖q - p‖ ≤ Real.exp (-7 * boxT r) := by
    rw [← dist_eq_norm, dist_comm, hk]
    exact hxy.trans (inv_netN_le r)
  have hslow' : ∀ j ≤ w.reverse.length,
      ‖((Sc.pair ω).signedCM (w.reverse.take j)).derT (tproj p)‖ ≤ M := by
    intro j _
    rw [List.take_reverse]
    exact hslow _ (Nat.sub_le _ _)
  obtain ⟨hpos, hder⟩ := Sc.local_det ω w.reverse p q hslow' hδ (by rw [hlen]; exact h1) h2
  rw [hlen] at hder
  set H := (Sc.pair ω).signedCM w.reverse with hH
  have hHn : (Sc.pair ω).signedCM (w.reverse.take w.reverse.length) = H := by
    rw [List.take_length]
  have hend := hpos _ le_rfl
  rw [hHn] at hend
  refine ⟨fun t ht => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · have hv := hpos t (by rw [hlen]; exact ht)
    have e1 : Sc.vtx ω w.reverse (tproj p) t =
        tproj (((Sc.pair ω).signedCM (w.reverse.take t)).toFun p) := rfl
    have e2 : Sc.vtx ω w.reverse (tproj q') t =
        tproj (((Sc.pair ω).signedCM (w.reverse.take t)).toFun q) := by rw [hqy]; rfl
    rw [e1, e2]
    have hE : Real.exp (-(r * (B * Real.sqrt 3 ^ r))) * X = 1 := by
      rw [hXdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have htd := exp_neg_le_treeDelta hB hJ hBKJ (K := K) r
    calc _ ≤ dist (((Sc.pair ω).signedCM (w.reverse.take t)).toFun p)
            (((Sc.pair ω).signedCM (w.reverse.take t)).toFun q) := dist_tproj_le_dist _ _
      _ = ‖((Sc.pair ω).signedCM (w.reverse.take t)).toFun q -
            ((Sc.pair ω).signedCM (w.reverse.take t)).toFun p‖ := by
          rw [dist_comm, dist_eq_norm]
      _ ≤ 2 * (2 * M ^ 2) * Real.exp (-7 * boxT r) := hv
      _ = (2 * (2 * M ^ 2) * Real.exp (-7 * boxT r) * X) *
            Real.exp (-(r * (B * Real.sqrt 3 ^ r))) := by
          rw [mul_assoc _ X, mul_comm X, hE, mul_one]
      _ ≤ 1 / 64 * Real.exp (-(r * (B * Real.sqrt 3 ^ r))) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ ≤ ConservativePair.treeDelta B J r (K * r) / 16 / 4 := by linarith
  · show dist (H.torusMap (tproj p)) (H.torusMap (tproj q')) ≤ 1 / (boxN r : ℝ)
    rw [hqy, ConservativeMap.torusMap_tproj, ConservativeMap.torusMap_tproj]
    have hN : (boxN r : ℝ) ≤ 2 * Real.exp (6 * boxT r) := ceil_exp_le _ (by linarith)
    have hN0 : (0 : ℝ) < boxN r := by exact_mod_cast boxN_pos r
    have hb : Real.exp (-6 * boxT r) / 2 ≤ 1 / (boxN r : ℝ) := by
      rw [le_div_iff₀ hN0]
      calc Real.exp (-6 * boxT r) / 2 * boxN r
          ≤ Real.exp (-6 * boxT r) / 2 * (2 * Real.exp (6 * boxT r)) := by gcongr
        _ = 1 := by
          rw [show Real.exp (-6 * boxT r) / 2 * (2 * Real.exp (6 * boxT r)) =
            Real.exp (-6 * boxT r) * Real.exp (6 * boxT r) by ring, ← Real.exp_add]
          ring_nf; exact Real.exp_zero
    calc _ ≤ dist (H.toFun p) (H.toFun q) := dist_tproj_le_dist _ _
      _ = ‖H.toFun q - H.toFun p‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ _ := hend
      _ ≤ _ := h4
      _ ≤ _ := hb
  · refine (abs_frameOf_sub_le (H.derT (tproj p)) (H.derT (tproj q')) j).1.trans ?_
    rw [hqy, ConservativeMap.derT_tproj, ConservativeMap.derT_tproj, norm_sub_rev]
    exact hder.trans h5
  · refine (abs_frameOf_sub_le (H.derT (tproj p)) (H.derT (tproj q')) j).2.trans ?_
    rw [hqy, ConservativeMap.derT_tproj, ConservativeMap.derT_tproj, norm_sub_rev]
    exact hder.trans h5

/-- **`prop:box`** (L1015–1020): for every factor scheme, (eq:jet) holds for almost every pair
and all large `r`. -/
theorem box_ae {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J) (hK : 4 ≤ K)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BoxBound B J K ω r :=
  Sc.box_ae_of_local hB hJ hK hBKJ (Sc.localNet hB hJ hBKJ)

end FactorScheme

end TorusEoA

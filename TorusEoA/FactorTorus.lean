import TorusEoA.UnitFamily

/-!
# Rescaling and periodization of the factor

`T6_DESIGN.md`, §1 (layer 2 of the construction), §1.3 ("Periodization") and §4, round R2,
helper A. A unit-scale factor `K` (a `C²` diffeomorphism of `ℝ²` that is the identity where
`‖v‖ ≥ 3.9`, bundled as a `UnitFactor`) is rescaled to size `s` about a centre `c` and periodized:

  `perLift U s c x = x + s • (K (s⁻¹ • y) − s⁻¹ • y)`, where `y = x − c − lat (round (x − c))`.

## Main results

* `perLift_eq_resc`: **local form.** Near any `x` (within `1/4`), `perLift` is the single rescaled
  copy `resc K s p x' = p + s • K (s⁻¹ • (x' − p))`, where `p = c + lat (round (x − c))`. This
  gives smoothness and the inverse without a partition of unity.
* `perCM U s c`: the periodized map as a `ConservativeMap` with `A = B = 1`, for
  `0 < s ≤ 1/32` and `det DK = 1`.
* `factorCM U ε κ i θ`: **the factor** `K_i(θ)`. It is `perCM` of `K̂` with amplitude
  `d_s = ampD ε κ s` and parameter `clampParam θ` if `5 ≤ i.l`, and the identity otherwise.
* `factorCM_eq_self` (`factor_eq_self`), `factorCM_affine` (`factor_affine`, given
  `U.c · d_s ≤ 1/10`), `factorCM_disp` (`factor_disp`, with `motionC = U.A2`, given `d_s ≤ U.d2`),
  `factorCM_zero` (`K(0) = id`).
* `fderiv_perLift`: `D(perLift)(x) = DK(s⁻¹ y)`. Hence `norm_fderiv_factorCM_sub_id_le`:
  `‖DK_i − I‖ ≤ U.A2 · d_s`, given `d_s ≤ U.d2`.

Here `U : UnitFamily` is the unit-scale factor interface (`UnitFamily.lean`); `U.A2`, `U.d2` are
the constants of its `C²` bound `U.bound 2`.
-/

open Set Filter Topology
open scoped ContDiff

namespace TorusEoA

/-- A unit-scale factor: a `C²` diffeomorphism of `ℝ²` that is the identity where `‖v‖ ≥ 3.9`. -/
structure UnitFactor where
  K : R2 → R2
  K' : R2 → R2
  contDiff_K : ContDiff ℝ 2 K
  contDiff_K' : ContDiff ℝ 2 K'
  left_inv : ∀ v, K' (K v) = v
  right_inv : ∀ v, K (K' v) = v
  K_eq : ∀ v, 39 / 10 ≤ ‖v‖ → K v = v
  K'_eq : ∀ v, 39 / 10 ≤ ‖v‖ → K' v = v

namespace UnitFactor

/-- The inverse unit-scale factor. -/
def symm (U : UnitFactor) : UnitFactor :=
  ⟨U.K', U.K, U.contDiff_K', U.contDiff_K, U.right_inv, U.left_inv, U.K'_eq, U.K_eq⟩

theorem norm_K_lt (U : UnitFactor) {v : R2} (hv : ‖v‖ < 39 / 10) : ‖U.K v‖ < 39 / 10 := by
  by_contra h
  have h' := U.K'_eq _ (not_lt.1 h)
  rw [U.left_inv] at h'
  rw [h'] at hv
  exact h hv

theorem norm_K_sub_lt (U : UnitFactor) (v : R2) : ‖U.K v - v‖ < 8 := by
  by_cases hv : 39 / 10 ≤ ‖v‖
  · rw [U.K_eq v hv, sub_self, norm_zero]; norm_num
  · push Not at hv
    have := U.norm_K_lt hv
    calc ‖U.K v - v‖ ≤ ‖U.K v‖ + ‖v‖ := norm_sub_le _ _
      _ < 8 := by linarith

end UnitFactor

/-! ### Constants of a unit-scale family -/

/-- `D(g − id) = Dg − I`. -/
theorem fderiv_sub_self_eq {g : R2 → R2} (hg : Differentiable ℝ g) :
    fderiv ℝ (fun y => g y - y) = fun y => fderiv ℝ g y - ContinuousLinearMap.id ℝ R2 := by
  funext y
  exact ((hg y).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv

theorem norm_fderiv_sub_id_eq_iter {g : R2 → R2} (hg : Differentiable ℝ g) (x : R2) :
    ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ R2‖ =
      ‖iteratedFDeriv ℝ 1 (fun y => g y - y) x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_sub_self_eq hg]

theorem norm_fderiv_fderiv_eq_iter {g : R2 → R2} (hg : Differentiable ℝ g) (x : R2) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 (fun y => g y - y) x‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y => g y - y) (x := x) (n := 1)
  rw [norm_iteratedFDeriv_one, fderiv_sub_self_eq hg, fderiv_sub_const] at h
  exact h

namespace UnitFamily

variable (U : UnitFamily)

/-- The `C^k` constant of `U.bound k`. -/
noncomputable def Ak (k : ℕ) : ℝ := Classical.choose (U.bound k)

/-- The amplitude threshold of `U.bound k`. -/
noncomputable def dk (k : ℕ) : ℝ := Classical.choose (Classical.choose_spec (U.bound k))

theorem Ak_nonneg (k : ℕ) : 0 ≤ U.Ak k :=
  (Classical.choose_spec (Classical.choose_spec (U.bound k))).1

theorem dk_pos (k : ℕ) : 0 < U.dk k :=
  (Classical.choose_spec (Classical.choose_spec (U.bound k))).2.1

/-- `U.bound k` with the chosen constants `U.Ak k`, `U.dk k`. -/
theorem bound_spec (k : ℕ) {d : ℝ} {θ : FactorParam} (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1)
    (hd : |d| ≤ U.dk k) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => U.K d θ y - y) x‖ ≤ U.Ak k * |d| ∧
      ‖iteratedFDeriv ℝ j (fun y => U.Kinv d θ y - y) x‖ ≤ U.Ak k * |d| :=
  (Classical.choose_spec (Classical.choose_spec (U.bound k))).2.2 d θ hθ hd j hj x

/-- The `C²` constant `A₂`. -/
noncomputable def A2 : ℝ := U.Ak 2

/-- The `C²` amplitude threshold `d₂`. -/
noncomputable def d2 : ℝ := U.dk 2

theorem A2_nonneg : 0 ≤ U.A2 := U.Ak_nonneg 2

theorem d2_pos : 0 < U.d2 := U.dk_pos 2

theorem Kinv_eq_self (d : ℝ) (θ : FactorParam) (v : R2) (hv : 39 / 10 ≤ ‖v‖) :
    U.Kinv d θ v = v := by
  have h := U.left_inv d θ v
  rwa [U.eq_self d θ v hv] at h

theorem contDiff_two_K (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (U.K d θ) :=
  (U.smooth d θ).of_le (WithTop.coe_le_coe.2 le_top)

theorem contDiff_two_Kinv (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (U.Kinv d θ) :=
  (U.smooth_inv d θ).of_le (WithTop.coe_le_coe.2 le_top)

variable {U} {d : ℝ} {θ : FactorParam}

/-- **`C⁰`**: `‖K̂ v − v‖ ≤ A₂ |d|` for `θ` in the cube and `|d| ≤ d₂`. -/
theorem norm_K_sub_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2) (v : R2) :
    ‖U.K d θ v - v‖ ≤ U.A2 * |d| := by
  have h := (U.bound_spec 2 hθ hd (Nat.zero_le 2) v).1
  rwa [norm_iteratedFDeriv_zero] at h

theorem norm_Kinv_sub_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2) (v : R2) :
    ‖U.Kinv d θ v - v‖ ≤ U.A2 * |d| := by
  have h := (U.bound_spec 2 hθ hd (Nat.zero_le 2) v).2
  rwa [norm_iteratedFDeriv_zero] at h

/-- **`C¹`**: `‖DK̂ − I‖ ≤ A₂ |d|`. -/
theorem norm_fderiv_K_sub_id_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2) (v : R2) :
    ‖fderiv ℝ (U.K d θ) v - ContinuousLinearMap.id ℝ R2‖ ≤ U.A2 * |d| := by
  rw [norm_fderiv_sub_id_eq_iter ((U.contDiff_two_K d θ).differentiable (by norm_num))]
  exact (U.bound_spec 2 hθ hd (by norm_num : 1 ≤ 2) v).1

theorem norm_fderiv_Kinv_sub_id_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2)
    (v : R2) : ‖fderiv ℝ (U.Kinv d θ) v - ContinuousLinearMap.id ℝ R2‖ ≤ U.A2 * |d| := by
  rw [norm_fderiv_sub_id_eq_iter ((U.contDiff_two_Kinv d θ).differentiable (by norm_num))]
  exact (U.bound_spec 2 hθ hd (by norm_num : 1 ≤ 2) v).2

/-- **`C²`**: `‖D²K̂‖ ≤ A₂ |d|`. -/
theorem norm_fderiv_fderiv_K_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2) (v : R2) :
    ‖fderiv ℝ (fderiv ℝ (U.K d θ)) v‖ ≤ U.A2 * |d| := by
  rw [norm_fderiv_fderiv_eq_iter ((U.contDiff_two_K d θ).differentiable (by norm_num))]
  exact (U.bound_spec 2 hθ hd le_rfl v).1

theorem norm_fderiv_fderiv_Kinv_le (hθ : ∀ i, θ i ∈ Icc (-1 : ℝ) 1) (hd : |d| ≤ U.d2)
    (v : R2) : ‖fderiv ℝ (fderiv ℝ (U.Kinv d θ)) v‖ ≤ U.A2 * |d| := by
  rw [norm_fderiv_fderiv_eq_iter ((U.contDiff_two_Kinv d θ).differentiable (by norm_num))]
  exact (U.bound_spec 2 hθ hd le_rfl v).2

end UnitFamily

/-! ### Continuity of the parameter maps -/

theorem continuous_clampParam : Continuous clampParam :=
  continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

theorem continuous_ePart : Continuous ePart :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ θ' => by
    rw [dist_eq_norm, dist_eq_norm, ← ePart_sub, NNReal.coe_one, one_mul]
    exact norm_ePart_le _).continuous

theorem continuous_bPart : Continuous bPart :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ θ' => by
    rw [dist_eq_norm, dist_eq_norm, ← bPart_sub, NNReal.coe_one, one_mul]
    exact norm_bPart_le _).continuous

/-- The unit-scale factor `K̂_{d,θ}` of a `UnitFamily`, as a `UnitFactor`. -/
noncomputable def khatUnit (U : UnitFamily) (d : ℝ) (θ : FactorParam) : UnitFactor :=
  ⟨U.K d θ, U.Kinv d θ, U.contDiff_two_K d θ, U.contDiff_two_Kinv d θ, U.left_inv d θ,
    U.right_inv d θ, fun v hv => U.eq_self d θ v hv, fun v hv => U.Kinv_eq_self d θ v hv⟩

/-! ### Rescaling and periodization -/

/-- The nearest lattice point, coordinatewise. -/
noncomputable def roundVec (y : R2) : Fin 2 → ℤ := fun k => round (y k)

/-- The reduced offset `x − c − lat (round (x − c))`, in `[−1/2, 1/2]²`. -/
noncomputable def redOff (c x : R2) : R2 := x - c - lat (roundVec (x - c))

/-- The rescaled copy of `K` at `p`: `x ↦ p + s • K (s⁻¹ • (x − p))`. -/
noncomputable def resc (K : R2 → R2) (s : ℝ) (p x : R2) : R2 := p + s • K (s⁻¹ • (x - p))

/-- The periodized rescaled lift. -/
noncomputable def perLift (U : UnitFactor) (s : ℝ) (c x : R2) : R2 :=
  x + s • (U.K (s⁻¹ • redOff c x) - s⁻¹ • redOff c x)

theorem abs_redOff_le (c x : R2) (k : Fin 2) : |redOff c x k| ≤ 1 / 2 := by
  simp only [redOff, roundVec, lat, Pi.sub_apply]
  exact abs_sub_round _

theorem redOff_add_lat (c x : R2) (m : Fin 2 → ℤ) : redOff c (x + lat m) = redOff c x := by
  have : roundVec (x + lat m - c) = roundVec (x - c) + m := by
    funext k
    simp only [roundVec, Pi.sub_apply, Pi.add_apply, lat]
    rw [show x k + (m k : ℝ) - c k = x k - c k + (m k : ℝ) by ring, round_add_intCast]
  funext k
  simp only [redOff, this, lat, Pi.sub_apply, Pi.add_apply, Int.cast_add]
  ring

theorem perLift_add_lat (U : UnitFactor) (s : ℝ) (c x : R2) (m : Fin 2 → ℤ) :
    perLift U s c (x + lat m) = perLift U s c x + lat m := by
  simp only [perLift, redOff_add_lat]
  abel

section PerLift

variable (U : UnitFactor) {s : ℝ}

theorem perLift_eq_of_le_norm (hs : 0 < s) (c x : R2) (hy : 39 / 10 * s ≤ ‖redOff c x‖) :
    perLift U s c x = x := by
  have : 39 / 10 ≤ ‖s⁻¹ • redOff c x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, le_inv_mul_iff₀ hs]
    linarith
  rw [perLift, U.K_eq _ this, sub_self, smul_zero, add_zero]

theorem resc_eq_self (hs : 0 < s) (p x : R2) (hy : 39 / 10 * s ≤ ‖x - p‖) :
    resc U.K s p x = x := by
  have : 39 / 10 ≤ ‖s⁻¹ • (x - p)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, le_inv_mul_iff₀ hs]
    linarith
  rw [resc, U.K_eq _ this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  abel

/-- **Local form of the periodized lift.** -/
theorem perLift_eq_resc (hs : 0 < s) (hs' : s ≤ 1 / 16) (c x x' : R2) (hx : ‖x' - x‖ < 1 / 4) :
    perLift U s c x' = resc U.K s (c + lat (roundVec (x - c))) x' := by
  set n := roundVec (x - c)
  set n' := roundVec (x' - c)
  by_cases hn : n' = n
  · have hy : redOff c x' = x' - (c + lat n) := by
      simp only [redOff]; rw [show roundVec (x' - c) = n from hn]; abel
    rw [perLift, resc, hy, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  · obtain ⟨k, hk⟩ : ∃ k, n' k ≠ n k := by
      by_contra h; push Not at h; exact hn (funext h)
    have hm : (1 : ℝ) ≤ |((n' k - n k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
    have h1 : |(x - c - lat n) k| ≤ 1 / 2 := abs_redOff_le c x k
    have h2 : |redOff c x' k| ≤ 1 / 2 := abs_redOff_le c x' k
    have h3 : |x' k - x k| < 1 / 4 := by
      have := norm_le_pi_norm (x' - x) k; rw [Real.norm_eq_abs] at this
      simp only [Pi.sub_apply] at this; linarith
    simp only [redOff, lat, Pi.sub_apply] at h1 h2
    push_cast at hm
    -- the coordinate `k` of `y' = x' − c − lat n` and of `y'' = redOff c x'`
    have e : (x' k - c k - n k) - (x' k - c k - n' k) = (n' k : ℝ) - n k := by ring
    have h4 : |x' k - c k - n k| < 3 / 4 := by
      rw [show x' k - c k - n k = (x' k - x k) + (x k - c k - n k) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have h5 : 1 / 2 ≤ |x' k - c k - n k| := by
      have := abs_sub_abs_le_abs_sub (x' k - c k - n k) (x' k - c k - n' k)
      rw [e] at this
      have := abs_sub (x' k - c k - n k) (x' k - c k - n' k)
      rw [e] at this; linarith
    have h6 : 1 / 4 < |x' k - c k - n' k| := by
      have := abs_sub (x' k - c k - n k) (x' k - c k - n' k)
      rw [e] at this; linarith
    rw [perLift_eq_of_le_norm U hs, resc_eq_self U hs]
    · refine le_trans ?_ (norm_le_pi_norm _ k)
      simp only [Pi.sub_apply, Pi.add_apply, lat, Real.norm_eq_abs]
      rw [show x' k - (c k + n k) = x' k - c k - n k by ring]; linarith
    · refine le_trans ?_ (norm_le_pi_norm _ k)
      simp only [redOff, lat, Pi.sub_apply, Real.norm_eq_abs]
      linarith

theorem contDiff_resc (p : R2) : ContDiff ℝ 2 (resc U.K s p) :=
  contDiff_const.add ((U.contDiff_K.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul s)

theorem perLift_eventuallyEq (hs : 0 < s) (hs' : s ≤ 1 / 16) (c x : R2) :
    perLift U s c =ᶠ[𝓝 x] resc U.K s (c + lat (roundVec (x - c))) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with x' hx'
  exact perLift_eq_resc U hs hs' c x x' (by rwa [Metric.mem_ball, dist_eq_norm] at hx')

theorem contDiff_perLift (hs : 0 < s) (hs' : s ≤ 1 / 16) (c : R2) :
    ContDiff ℝ 2 (perLift U s c) :=
  contDiff_iff_contDiffAt.2 fun x =>
    ((contDiff_resc U _).contDiffAt).congr_of_eventuallyEq (perLift_eventuallyEq U hs hs' c x)

theorem resc_symm_resc (hs : 0 < s) (p x : R2) : resc U.K' s p (resc U.K s p x) = x := by
  simp only [resc, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, U.left_inv,
    mul_inv_cancel₀ hs.ne']
  abel

theorem norm_perLift_sub_lt (hs : 0 < s) (c x : R2) : ‖perLift U s c x - x‖ < 8 * s := by
  rw [perLift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  exact mul_lt_mul_of_pos_right (U.norm_K_sub_lt _) hs

theorem perLift_symm_perLift (hs : 0 < s) (hs' : s ≤ 1 / 32) (c x : R2) :
    perLift U.symm s c (perLift U s c x) = x := by
  have h1 := perLift_eq_resc U hs (by linarith) c x x (by simp)
  have h2 := perLift_eq_resc U.symm hs (by linarith) c x (perLift U s c x)
    ((norm_perLift_sub_lt U hs c x).trans_le (by linarith))
  rw [h2, h1]
  exact resc_symm_resc U hs _ x

/-- The derivative of the periodized lift is the derivative of `K` at the rescaled offset. -/
theorem fderiv_perLift (hs : 0 < s) (hs' : s ≤ 1 / 16) (c x : R2) :
    fderiv ℝ (perLift U s c) x = fderiv ℝ U.K (s⁻¹ • redOff c x) := by
  rw [(perLift_eventuallyEq U hs hs' c x).fderiv_eq]
  set p := c + lat (roundVec (x - c))
  have hp : s⁻¹ • (x - p) = s⁻¹ • redOff c x := by
    simp only [redOff, p]; congr 1; abel
  have hK := (U.contDiff_K.differentiable (by norm_num) (s⁻¹ • (x - p))).hasFDerivAt
  have ha : HasFDerivAt (fun x' : R2 => s⁻¹ • (x' - p)) (s⁻¹ • ContinuousLinearMap.id ℝ R2) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul s⁻¹
  have h : HasFDerivAt (fun x' => p + s • U.K (s⁻¹ • (x' - p)))
      (s • (fderiv ℝ U.K (s⁻¹ • (x - p))).comp (s⁻¹ • ContinuousLinearMap.id ℝ R2)) x :=
    ((hK.comp x ha).const_smul s).const_add p
  rw [show resc U.K s p = fun x' => p + s • U.K (s⁻¹ • (x' - p)) from rfl, h.fderiv, ← hp]
  ext v i
  simp [smul_smul, mul_inv_cancel₀ hs.ne']

/-- The periodized rescaled factor as a conservative map (`A = B = 1`). -/
noncomputable def perCM (hs : 0 < s) (hs' : s ≤ 1 / 32) (c : R2)
    (hdet : ∀ v, (fderiv ℝ U.K v).det = 1) : ConservativeMap where
  toFun := perLift U s c
  invFun := perLift U.symm s c
  contDiff_toFun := contDiff_perLift U hs (by linarith) c
  contDiff_invFun := contDiff_perLift U.symm hs (by linarith) c
  left_inv x := perLift_symm_perLift U hs hs' c x
  right_inv y := perLift_symm_perLift U.symm hs hs' c y
  A := 1
  B := 1
  toFun_add_lat x n := by rw [Matrix.one_mulVec]; exact perLift_add_lat U s c x n
  invFun_add_lat y n := by rw [Matrix.one_mulVec]; exact perLift_add_lat U.symm s c y n
  abs_det x := by rw [fderiv_perLift U hs (by linarith), hdet, abs_one]

theorem dist_tproj_le_norm_redOff (c x : R2) : dist (tproj x) (tproj c) ≤ ‖redOff c x‖ := by
  have : tproj (redOff c x) = tproj (x - c) := by
    rw [redOff, sub_eq_add_neg (x - c),
      show -lat (roundVec (x - c)) = lat (-roundVec (x - c)) by funext k; simp [lat],
      tproj_add_lat]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  show ‖tproj (x - c)‖ ≤ _
  rw [← this]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem dist_tproj_le_dist_aux (a b : R2) : dist (tproj a) (tproj b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

end PerLift

/-! ### The factor `K_i(θ)` -/

theorem factorSize_pos (i : FactorIndex) : 0 < i.size := pow_pos (by norm_num) _

theorem factorSize_le (i : FactorIndex) (h : 5 ≤ i.l) : i.size ≤ 1 / 32 :=
  calc (2 : ℝ)⁻¹ ^ i.l ≤ (2 : ℝ)⁻¹ ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = 1 / 32 := by norm_num

/-- **The factor** `K_i(θ)`: for `5 ≤ i.l`, the periodized rescaling to size `s = i.size` about
`i.centre` of `K̂` with amplitude `d_s = ampD ε κ s` and parameter `clampParam θ`; for `l < 5`,
the identity. -/
noncomputable def factorCM (U : UnitFamily) (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) :
    ConservativeMap :=
  if h : 5 ≤ i.l then
    perCM (khatUnit U (ampD ε κ i.size) (clampParam θ)) (factorSize_pos i)
      (factorSize_le i h) i.centre (U.det _ _)
  else ConservativeMap.id

variable (U : UnitFamily) (ε κ : ℝ)

theorem factorCM_toFun_of_le (i : FactorIndex) (θ : FactorParam) (h : 5 ≤ i.l) :
    (factorCM U ε κ i θ).toFun =
      perLift (khatUnit U (ampD ε κ i.size) (clampParam θ)) i.size i.centre := by
  rw [factorCM, dite_eq_left_of_eq_true (eq_true h)]; rfl

theorem factorCM_toFun_of_lt (i : FactorIndex) (θ : FactorParam) (h : ¬ 5 ≤ i.l) :
    (factorCM U ε κ i θ).toFun = id := by
  rw [factorCM, dite_eq_right_of_eq_false (eq_false h)]; rfl

/-- **`factor_eq_self`.** -/
theorem factorCM_eq_self (i : FactorIndex) (θ : FactorParam) (x : R2)
    (hx : 4 * i.size ≤ distCentre i x) :
    tproj ((factorCM U ε κ i θ).toFun x) = tproj x := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h, perLift_eq_of_le_norm _ (factorSize_pos i)]
    have := dist_tproj_le_norm_redOff i.centre x
    rw [distCentre] at hx
    linarith [factorSize_pos i]
  · rw [factorCM_toFun_of_lt U ε κ i θ h]; rfl

/-- **`K(0) = id`.** -/
theorem factorCM_zero (i : FactorIndex) : (factorCM U ε κ i 0).toFun = id := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i 0 h, clampParam_zero]
    funext x
    simp only [perLift, khatUnit, U.zero, sub_self, smul_zero, add_zero, id]
  · exact factorCM_toFun_of_lt U ε κ i 0 h

theorem ampA_pos_of {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (i : FactorIndex) : 0 < ampA ε κ i.size :=
  mul_pos hε (Real.rpow_pos_of_pos (factorSize_pos i) κ)

theorem size_mul_ampD (ε κ : ℝ) (i : FactorIndex) : i.size * ampD ε κ i.size = ampA ε κ i.size :=
  mul_div_cancel₀ _ (factorSize_pos i).ne'

/-- **`factor_disp`**, with `motionC = A₂`, for `|d_s| ≤ d₂`. -/
theorem factorCM_disp {ε : ℝ} (hε : 0 < ε) (i : FactorIndex) (θ : FactorParam)
    (hd : |ampD ε κ i.size| ≤ U.d2) (x : R2) :
    dist (tproj ((factorCM U ε κ i θ).toFun x)) (tproj x) ≤ U.A2 * ampA ε κ i.size := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h]
    refine (dist_tproj_le_dist_aux _ _).trans ?_
    rw [dist_eq_norm, perLift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (factorSize_pos i)]
    have hK := UnitFamily.norm_K_sub_le (clampParam_mem θ) hd ((i.size)⁻¹ • redOff i.centre x)
    have hd' : |ampD ε κ i.size| = ampD ε κ i.size :=
      abs_of_pos (div_pos (ampA_pos_of hε κ i) (factorSize_pos i))
    rw [hd'] at hK
    calc i.size * ‖U.K (ampD ε κ i.size) (clampParam θ) ((i.size)⁻¹ • redOff i.centre x) -
          (i.size)⁻¹ • redOff i.centre x‖ ≤ i.size * (U.A2 * ampD ε κ i.size) :=
          mul_le_mul_of_nonneg_left hK (factorSize_pos i).le
      _ = U.A2 * (i.size * ampD ε κ i.size) := by ring
      _ = U.A2 * ampA ε κ i.size := by rw [size_mul_ampD]
  · rw [factorCM_toFun_of_lt U ε κ i θ h, id, dist_self]
    exact mul_nonneg U.A2_nonneg (ampA_pos_of hε κ i).le

/-- **`factor_affine`**, for `5 ≤ l`, `θ` in the cube and `c |d_s| ≤ 1/10`. -/
theorem factorCM_affine (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l)
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (hd : U.c * |ampD ε κ i.size| ≤ 1 / 10) (x : R2)
    (hx : ‖x - i.centre‖ ≤ 2 * i.size) :
    (factorCM U ε κ i θ).toFun x = factorAffine ε κ i θ x := by
  have hs := factorSize_pos i
  have hs' := factorSize_le i hl
  rw [factorCM_toFun_of_le U ε κ i θ hl, perLift_eq_resc _ hs (by linarith) _ x x (by simp)]
  have hr : roundVec (x - i.centre) = 0 := by
    funext k
    have := norm_le_pi_norm (x - i.centre) k
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [roundVec, Pi.zero_apply]
    rw [round_eq_zero_iff]
    constructor <;> linarith [this.1, this.2]
  have hlat : lat 0 = 0 := by funext k; simp [lat]
  have hv : ‖(i.size)⁻¹ • (x - i.centre)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
    linarith
  rw [hr, hlat, add_zero, resc]
  simp only [khatUnit]
  rw [clampParam_of_mem hθ, U.core _ _ hθ hd _ hv, factorAffine, exp_tracelessMat_mulVec,
    map_smul, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_smul,
    size_mul_ampD, add_assoc]

/-- **`C¹` bound**: `‖DK_i − I‖ ≤ A₂ |d_s|` when `|d_s| ≤ d₂`. -/
theorem norm_fderiv_factorCM_sub_id_le (i : FactorIndex) (θ : FactorParam)
    (hd : |ampD ε κ i.size| ≤ U.d2) (x : R2) :
    ‖fderiv ℝ (factorCM U ε κ i θ).toFun x - ContinuousLinearMap.id ℝ R2‖ ≤
      U.A2 * |ampD ε κ i.size| := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h,
      fderiv_perLift _ (factorSize_pos i) ((factorSize_le i h).trans (by norm_num))]
    exact UnitFamily.norm_fderiv_K_sub_id_le (clampParam_mem θ) hd _
  · rw [factorCM_toFun_of_lt U ε κ i θ h, fderiv_id, sub_self, norm_zero]
    exact mul_nonneg U.A2_nonneg (abs_nonneg _)

end TorusEoA

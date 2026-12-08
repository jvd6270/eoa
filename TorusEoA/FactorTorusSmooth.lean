import TorusEoA.FactorBounds

/-!
# The factors `K_i(θ)` are `C^∞`, with `C^k` bounds `‖D^j(K_i − id)‖ ≤ C_k ε s^{κ − j}`

`lem:bounds` of the torus paper, for every order `k`, for any unit-scale family `U : UnitFamily`.
The factor is the periodized rescaling `x ↦ p + s K̂(s⁻¹(x − p))` (`perLift_eq_resc`) of the
unit-scale factor `K̂` with amplitude `d_s = ε s^κ / s`, so its `j`-th derivative is `s^{1 − j}`
times that of `K̂` (`norm_iteratedFDeriv_resc_sub`, `norm_iteratedFDeriv_perLift_sub`), and
`U.bound k` bounds the latter by `U.Ak k · d_s` for `d_s ≤ U.dk k`.

## Main results

* `contDiff_perLift_of`: the periodized lift is as smooth as the unit-scale map.
* `contDiff_infty_factorCM_toFun`, `contDiff_infty_factorCM_invFun`: `K_i(θ)` and its inverse
  are `C^∞`.
* `norm_iteratedFDeriv_factorCM_sub_le`: for `ε > 0`, `d_s ≤ U.dk k` and `j ≤ k`,
  `‖D^j(K_i(θ) − id)‖ ≤ U.Ak k · ε · s^{κ − j}` (`s = i.size`, real power).
  `norm_iteratedFDeriv_factorCM_invFun_sub_le`: the same for `K_i(θ)⁻¹`.
-/

open Set Filter Topology
open scoped ContDiff

namespace TorusEoA

/-! ### Rescaling -/

/-- **Derivatives of a rescaled copy.** The `j`-th derivative of `resc K s p − id` at `x` is
`s · s⁻ʲ` times the `j`-th derivative of `K − id` at `s⁻¹ (x − p)`. -/
theorem norm_iteratedFDeriv_resc_sub {K : R2 → R2} {j : ℕ} (hK : ContDiff ℝ j K) {s : ℝ}
    (hs : 0 < s) (p x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => resc K s p y - y) x‖ =
      s * s⁻¹ ^ j * ‖iteratedFDeriv ℝ j (fun y => K y - y) (s⁻¹ • (x - p))‖ := by
  set G : R2 → R2 := fun y => K y - y
  have hG : ContDiff ℝ j G := hK.sub contDiff_id
  have he : (fun y => resc K s p y - y) = fun y => s • G (s⁻¹ • (y - p)) := by
    funext y
    simp only [resc, G, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hc : ContDiff ℝ j (fun y => G (s⁻¹ • (y - p))) :=
    hG.comp ((contDiff_id.sub contDiff_const).const_smul _)
  rw [he, iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    iteratedFDeriv_comp_sub (f := fun z => G (s⁻¹ • z)) j p x,
    iteratedFDeriv_comp_const_smul s⁻¹ hG, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hs, mul_assoc]

variable (U : UnitFactor) {s : ℝ}

/-- The periodized lift is as smooth as the unit-scale map. -/
theorem contDiff_perLift_of {n : WithTop ℕ∞} (hK : ContDiff ℝ n U.K) (hs : 0 < s)
    (hs' : s ≤ 1 / 16) (c : R2) : ContDiff ℝ n (perLift U s c) :=
  contDiff_iff_contDiffAt.2 fun x =>
    ((contDiff_const.add ((hK.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul
      s)).contDiffAt).congr_of_eventuallyEq (perLift_eventuallyEq U hs hs' c x)

/-- **Derivatives of the periodized lift**: `‖D^j(perLift − id)(x)‖ = s · s⁻ʲ ‖D^j(K − id)‖` at
the rescaled offset `s⁻¹ redOff c x`. -/
theorem norm_iteratedFDeriv_perLift_sub {j : ℕ} (hK : ContDiff ℝ j U.K) (hs : 0 < s)
    (hs' : s ≤ 1 / 16) (c x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => perLift U s c y - y) x‖ =
      s * s⁻¹ ^ j * ‖iteratedFDeriv ℝ j (fun y => U.K y - y) (s⁻¹ • redOff c x)‖ := by
  set p := c + lat (roundVec (x - c))
  have hev : (fun y => perLift U s c y - y) =ᶠ[𝓝 x] fun y => resc U.K s p y - y := by
    filter_upwards [perLift_eventuallyEq U hs hs' c x] with y hy
    rw [hy]
  have hp : s⁻¹ • (x - p) = s⁻¹ • redOff c x := by
    simp only [redOff, p]; congr 1; abel
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_resc_sub hK hs, hp]

/-! ### The factor `K_i(θ)` -/

section Factor

variable (U : UnitFamily) (ε κ : ℝ)

/-- **`K_i(θ)` is `C^∞`.** -/
theorem contDiff_infty_factorCM_toFun (i : FactorIndex) (θ : FactorParam) :
    ContDiff ℝ ∞ (factorCM U ε κ i θ).toFun := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_toFun_of_le U ε κ i θ h]
    exact contDiff_perLift_of _ (U.smooth _ _) (factorSize_pos i)
      ((factorSize_le i h).trans (by norm_num)) _
  · rw [factorCM_toFun_of_lt U ε κ i θ h]; exact contDiff_id

/-- **`K_i(θ)⁻¹` is `C^∞`.** -/
theorem contDiff_infty_factorCM_invFun (i : FactorIndex) (θ : FactorParam) :
    ContDiff ℝ ∞ (factorCM U ε κ i θ).invFun := by
  by_cases h : 5 ≤ i.l
  · rw [factorCM_invFun_of_le U i θ h]
    exact contDiff_perLift_of _ (U.smooth_inv _ _) (factorSize_pos i)
      ((factorSize_le i h).trans (by norm_num)) _
  · rw [factorCM_invFun_of_lt U i θ h]; exact contDiff_id

/-- **`lem:bounds` in `C^k`.** For `ε > 0`, `d_s ≤ U.dk k` (`d_s = ampD ε κ s`, `s = i.size`)
and `j ≤ k`, `‖D^j(K_i(θ) − id)‖ ≤ U.Ak k · ε · s^{κ − j}`. -/
theorem norm_iteratedFDeriv_factorCM_sub_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) (i : FactorIndex)
    (θ : FactorParam) (hd : ampD ε κ i.size ≤ U.dk k) {j : ℕ} (hj : j ≤ k) (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => (factorCM U ε κ i θ).toFun y - y) x‖ ≤
      U.Ak k * ε * i.size ^ (κ - j) := by
  have hs := factorSize_pos i
  have hC : 0 ≤ U.Ak k := U.Ak_nonneg k
  by_cases h : 5 ≤ i.l
  · have hdpos : 0 < ampD ε κ i.size := div_pos (ampA_pos_of hε κ i) hs
    rw [factorCM_toFun_of_le U ε κ i θ h, norm_iteratedFDeriv_perLift_sub _
      ((U.smooth _ _).of_le (by exact_mod_cast le_top)) hs
      ((factorSize_le i h).trans (by norm_num))]
    have hK := (U.bound_spec k (clampParam_mem θ) (by rwa [abs_of_pos hdpos]) hj
      ((i.size)⁻¹ • redOff i.centre x)).1
    rw [abs_of_pos hdpos] at hK
    have hpow : 0 ≤ i.size * (i.size)⁻¹ ^ j := by positivity
    refine (mul_le_mul_of_nonneg_left hK hpow).trans_eq ?_
    rw [Real.rpow_sub hs, Real.rpow_natCast, ampD, ampA, inv_pow]
    field_simp
  · rw [factorCM_toFun_of_lt U ε κ i θ h]
    have : (fun y => id y - y) = (0 : R2 → R2) := by funext y; simp
    rw [this, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    have := Real.rpow_nonneg hs.le (κ - j)
    positivity

/-- The same bound for the inverse factor `K_i(θ)⁻¹`. -/
theorem norm_iteratedFDeriv_factorCM_invFun_sub_le {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (i : FactorIndex) (θ : FactorParam) (hd : ampD ε κ i.size ≤ U.dk k) {j : ℕ} (hj : j ≤ k)
    (x : R2) :
    ‖iteratedFDeriv ℝ j (fun y => (factorCM U ε κ i θ).invFun y - y) x‖ ≤
      U.Ak k * ε * i.size ^ (κ - j) := by
  have hs := factorSize_pos i
  have hC : 0 ≤ U.Ak k := U.Ak_nonneg k
  by_cases h : 5 ≤ i.l
  · have hdpos : 0 < ampD ε κ i.size := div_pos (ampA_pos_of hε κ i) hs
    rw [factorCM_invFun_of_le U i θ h, norm_iteratedFDeriv_perLift_sub _
      ((U.smooth_inv _ _).of_le (by exact_mod_cast le_top)) hs
      ((factorSize_le i h).trans (by norm_num))]
    have hK := (U.bound_spec k (clampParam_mem θ) (by rwa [abs_of_pos hdpos]) hj
      ((i.size)⁻¹ • redOff i.centre x)).2
    rw [abs_of_pos hdpos] at hK
    have hpow : 0 ≤ i.size * (i.size)⁻¹ ^ j := by positivity
    refine (mul_le_mul_of_nonneg_left hK hpow).trans_eq ?_
    rw [Real.rpow_sub hs, Real.rpow_natCast, ampD, ampA, inv_pow]
    field_simp
  · rw [factorCM_invFun_of_lt U i θ h]
    have : (fun y => id y - y) = (0 : R2 → R2) := by funext y; simp
    rw [this, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    have := Real.rpow_nonneg hs.le (κ - j)
    positivity

end Factor

end TorusEoA

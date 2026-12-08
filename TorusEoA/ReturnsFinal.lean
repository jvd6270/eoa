import TorusEoA.ReturnsProp
import TorusEoA.LocalNet
import TorusEoA.Freeness
import TorusEoA.Exclude
import TorusEoA.FrequentlyGood
import TorusEoA.SlowProp
import TorusEoA.TreeLoss
import TorusEoA.GraphFree
import TorusEoA.ExpandingAE

/-!
# `prop:returns` for the sampled pairs, and no common lift almost surely

Torus paper L1080–1180. This file completes `prop:returns` from the combinatorial core and
packing of `ReturnsProp.lean`, using the slow-path `lem:local` (`FactorScheme.local_det`).

* Linear algebra at `|det| = 1`: `exists_preimage_norm_le`, `norm_left_inv_le` (`‖X⁻¹‖ ≤ 2‖X‖`),
  `norm_comp_right_le`, `matCLM_inv_jetMat_eq`.
* Inverse paths: `ConservativePair.signedCM_wordInvF_toFun` (the lift of `wordInvF u` is an exact
  left inverse of the lift of `u`), `fderiv_wordInvF_comp`, `take_wordInvF`, and
  `slow_wordInvF` (the inverse path is slow with `4M²`).
* `ConservativePair.returnsAt_of_unif`: `ReturnsAt` from a value bound `Λ e^{-6T}` and a uniform
  derivative bound `ρ t + Λ e^{-5T/2}` on the ball of radius `4 e^{-5T/2}`.
* **`FactorScheme.return_estimates`** (L1148–1160, eq:hess): for `h = β ++ α⁻¹` with a lattice
  shift, the value and derivative estimates, from `local_det` for `β` and for the inverse path of
  `α`.
* `cell_shift`, `slow_reverse`, `final_arith` (the numerical conditions with
  `Λ = 2^{24} L⁴ n M^{15}`), `tendsto_log_three_pow_div`.
* **`FactorScheme.returnsAt_of_good`** (`prop:returns`): from `∀ᶠ r, BoxBound` and good mass
  `≥ 1/2` for infinitely many `r` at `x`, `ReturnsAt` holds at a lift of `x`.
* **`FactorScheme.noCommonLift_ae`**: no common lift for almost every pair, with the scales of
  `exists_scales`; and `FactorScheme.expanding_ae` (given Kingman, E2).
-/

open scoped Matrix.Norms.Frobenius Matrix
open Finset Filter Topology

namespace TorusEoA

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### Linear algebra at determinant `±1` -/

lemma injective_of_abs_det_one (X : R2 →L[ℝ] R2) (hX : |X.det| = 1) :
    Function.Injective X := by
  intro u v huv
  have h := norm_le_two_mul_opNorm_mul_norm_apply X hX (u - v)
  rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

lemma exists_preimage_norm_le (X : R2 →L[ℝ] R2) (hX : |X.det| = 1) (v : R2) :
    ∃ w, X w = v ∧ ‖w‖ ≤ 2 * ‖X‖ * ‖v‖ := by
  have hinj : Function.Injective (X : R2 →ₗ[ℝ] R2) := injective_of_abs_det_one X hX
  have hsurj : Function.Surjective (X : R2 →ₗ[ℝ] R2) :=
    LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨w, hw⟩ := hsurj v
  have hw' : X w = v := hw
  refine ⟨w, hw', ?_⟩
  have := norm_le_two_mul_opNorm_mul_norm_apply X hX w
  rwa [hw'] at this

/-- A left inverse of a determinant-`±1` map has norm at most `2‖X‖`. -/
lemma norm_left_inv_le (X Z : R2 →L[ℝ] R2) (hX : |X.det| = 1)
    (hZX : Z.comp X = ContinuousLinearMap.id ℝ R2) : ‖Z‖ ≤ 2 * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨w, hw, hwn⟩ := exists_preimage_norm_le X hX v
  have : Z v = w := by
    rw [← hw]; exact congrArg (fun L : R2 →L[ℝ] R2 => L w) hZX
  rw [this]; exact hwn

/-- If `Xa = Xs ∘ Xt` with `|det Xt| = 1`, then `‖Xs‖ ≤ 2 ‖Xa‖ ‖Xt‖`. -/
lemma norm_comp_right_le (Xs Xt Xa : R2 →L[ℝ] R2) (hXt : |Xt.det| = 1)
    (h : Xs.comp Xt = Xa) : ‖Xs‖ ≤ 2 * ‖Xa‖ * ‖Xt‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨w, hw, hwn⟩ := exists_preimage_norm_le Xt hXt v
  have : Xs v = Xa w := by
    rw [← hw, ← h]; rfl
  rw [this]
  calc ‖Xa w‖ ≤ ‖Xa‖ * ‖w‖ := Xa.le_opNorm w
    _ ≤ ‖Xa‖ * (2 * ‖Xt‖ * ‖v‖) := mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
    _ = 2 * ‖Xa‖ * ‖Xt‖ * ‖v‖ := by ring

/-- The inverse matrix of a derivative is its left inverse. -/
lemma matCLM_inv_jetMat_eq (X Z : R2 →L[ℝ] R2) (hX : |X.det| = 1)
    (hZX : Z.comp X = ContinuousLinearMap.id ℝ R2) : matCLM (jetMat (frameOf X))⁻¹ = Z := by
  set P := jetMat (frameOf X) with hP
  have hdet : P.det ≠ 0 := by
    rw [hP, det_jetMat_frameOf]; intro h; rw [h, abs_zero] at hX; norm_num at hX
  have hXW : X.comp (matCLM P⁻¹) = ContinuousLinearMap.id ℝ R2 := by
    rw [← matCLM_jetMat_frameOf X, ← hP, ← matCLM_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), matCLM_one]
  calc matCLM P⁻¹ = (Z.comp X).comp (matCLM P⁻¹) := by rw [hZX]; rfl
    _ = Z.comp (X.comp (matCLM P⁻¹)) := rfl
    _ = Z := by rw [hXW]; rfl

/-! ### Inverse paths -/

namespace ConservativePair

variable (F : ConservativePair)

lemma signedCM_single_toFun (a : Bool × Bool) (z : R2) :
    (F.signedCM [a]).toFun z = (F.letterCM a).toFun z := rfl

lemma letterCM_letterInv_toFun (a : Bool × Bool) (z : R2) :
    (F.letterCM (letterInv a)).toFun ((F.letterCM a).toFun z) = z := by
  rcases a with ⟨g, s⟩
  cases s
  · show (F.sel g).toFun ((F.sel g).invFun z) = z
    exact (F.sel g).right_inv z
  · show (F.sel g).invFun ((F.sel g).toFun z) = z
    exact (F.sel g).left_inv z

/-- The lift of the inverse path is a left inverse of the lift of the path. -/
lemma signedCM_wordInvF_toFun (u : List (Bool × Bool)) (y : R2) :
    (F.signedCM (wordInvF u)).toFun ((F.signedCM u).toFun y) = y := by
  induction u generalizing y with
  | nil => rfl
  | cons a u ih =>
    have e1 : wordInvF (a :: u) = wordInvF u ++ [letterInv a] := by
      simp [wordInvF]
    have e2 : (a :: u) = [a] ++ u := rfl
    rw [e1, F.signedCM_append_toFun, e2, F.signedCM_append_toFun]
    simp only [Function.comp]
    rw [ih, signedCM_single_toFun, signedCM_single_toFun, letterCM_letterInv_toFun]

lemma fderiv_wordInvF_comp (u : List (Bool × Bool)) (y : R2) :
    (fderiv ℝ (F.signedCM (wordInvF u)).toFun ((F.signedCM u).toFun y)).comp
      (fderiv ℝ (F.signedCM u).toFun y) = ContinuousLinearMap.id ℝ R2 := by
  have hcomp : (F.signedCM (wordInvF u)).toFun ∘ (F.signedCM u).toFun = id :=
    funext (F.signedCM_wordInvF_toFun u)
  have hd1 : DifferentiableAt ℝ (F.signedCM (wordInvF u)).toFun ((F.signedCM u).toFun y) :=
    ((F.signedCM (wordInvF u)).contDiff_toFun.differentiable (by norm_num)) _
  have hd2 : DifferentiableAt ℝ (F.signedCM u).toFun y :=
    ((F.signedCM u).contDiff_toFun.differentiable (by norm_num)) _
  rw [← fderiv_comp y hd1 hd2, hcomp, fderiv_id]

lemma take_wordInvF (u : List (Bool × Bool)) (j : ℕ) :
    (wordInvF u).take j = wordInvF (u.drop (u.length - j)) := by
  simp only [wordInvF, ← List.map_take, List.take_reverse]

/-- **The inverse path is slow** (L1150–1151): if every prefix of the path `u` from `y` has
derivative norm at most `M`, every prefix of the inverse path from `u(y)` has derivative norm at
most `4M²`. -/
lemma slow_wordInvF (u : List (Bool × Bool)) (y : R2) {M : ℝ}
    (hslow : ∀ j ≤ u.length, ‖fderiv ℝ (F.signedCM (u.take j)).toFun y‖ ≤ M) :
    ∀ j ≤ u.length, ‖fderiv ℝ (F.signedCM ((wordInvF u).take j)).toFun
      ((F.signedCM u).toFun y)‖ ≤ 4 * M ^ 2 := by
  intro j hj
  rw [take_wordInvF]
  set k := u.length - j
  set t := u.take k
  set s := u.drop k
  have hsplit : u = t ++ s := (List.take_append_drop k u).symm
  have hval : (F.signedCM u).toFun y = (F.signedCM s).toFun ((F.signedCM t).toFun y) := by
    conv_lhs => rw [hsplit]
    rw [F.signedCM_append_toFun]; rfl
  have hder : fderiv ℝ (F.signedCM u).toFun y =
      (fderiv ℝ (F.signedCM s).toFun ((F.signedCM t).toFun y)).comp
        (fderiv ℝ (F.signedCM t).toFun y) := by
    conv_lhs => rw [hsplit]
    exact F.fderiv_signedCM_append t s y
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hslow 0 (Nat.zero_le _))
  have hXt : ‖fderiv ℝ (F.signedCM t).toFun y‖ ≤ M := hslow k (Nat.sub_le _ _)
  have hXa : ‖fderiv ℝ (F.signedCM u).toFun y‖ ≤ M := by
    have := hslow u.length le_rfl
    rwa [List.take_length] at this
  have hXs := norm_comp_right_le _ _ _ ((F.signedCM t).abs_det y) hder.symm
  have hZ := norm_left_inv_le _ _ ((F.signedCM s).abs_det _)
    (F.fderiv_wordInvF_comp s ((F.signedCM t).toFun y))
  rw [hval]
  calc _ ≤ 2 * ‖fderiv ℝ (F.signedCM s).toFun ((F.signedCM t).toFun y)‖ := hZ
    _ ≤ 2 * (2 * M * M) := by
        gcongr
        exact hXs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hXa (by norm_num)) hXt
          (norm_nonneg _) (by positivity))
    _ = 4 * M ^ 2 := by ring

end ConservativePair

/-! ### `ReturnsAt` with a uniform derivative bound -/

namespace ConservativePair

variable (F : ConservativePair)

/-- A variant of `returnsAt_of_scales` with one derivative bound on the whole ball:
`‖D_y H - I - tA_{i,r}‖ ≤ ρ t + Λ e^{-5T/2}` for `|y - x̃| ≤ 4 e^{-5T/2}`. -/
theorem returnsAt_of_unif (x0 : R2) (T Λ : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hΛ1 : ∀ r, 1 ≤ Λ r) (hΛ : Tendsto (fun r => Real.log (Λ r) / T r) atTop (𝓝 0))
    (A : Fin 3 → ℕ → M₂) (htr : ∀ i r, (A i r).trace = 0) (hn : ∀ i r, ‖A i r‖ = 1)
    (hdet : ∀ r, 1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i r))ᵀ.det|)
    (h : Fin 3 → ℕ → List (Bool × Bool)) (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ)
    (hsteps : ∀ i r, Real.exp (-2 * T r) / Λ r ≤ t i r ∧ t i r ≤ Λ r * Real.exp (-T r))
    (ρ : ℕ → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ : Tendsto ρ atTop (𝓝 0))
    (hval : ∀ i, ∀ᶠ r in atTop,
      ‖(F.signedCM (h i r)).toFun x0 + lat (n i r) - x0‖ ≤ Λ r * Real.exp (-6 * T r))
    (hD : ∀ i, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T r)),
      ‖fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 -
        t i r • matCLM (A i r)‖ ≤ ρ r * t i r + Λ r * Real.exp (-(5 / 2) * T r)) :
    F.ReturnsAt x0 := by
  have hΛ0 : ∀ r, 0 < Λ r := fun r => lt_of_lt_of_le one_pos (hΛ1 r)
  have ht : ∀ i r, 0 < t i r := fun i r =>
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (hΛ0 r)) (hsteps i r).1
  have ht0 : ∀ i, Tendsto (t i) atTop (𝓝 0) := by
    intro i
    have := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 1 one_pos
    simp only [pow_one, neg_mul, one_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun r => (ht i r).le) (fun r => (hsteps i r).2)
  have hlow : ∀ i r, Real.exp (-2 * T r) ≤ Λ r * t i r := fun i r => by
    have := (div_le_iff₀ (hΛ0 r)).1 (hsteps i r).1; linarith
  refine F.returnsAt_of_steps x0 T hT A htr hn hdet h n t ht ht0
    (fun _ r => Λ r * Real.exp (-6 * T r))
    (fun _ r => ρ r * t _ r + Λ r * Real.exp (-(5 / 2) * T r)) hval hD (fun i => ?_)
    (fun i => ?_)
  · have hlim := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 2 (c := 1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun r => div_nonneg (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (ht i r).le)) (fun r => ?_)
    have hE := Real.exp_pos (-(7 / 2) * T r)
    rw [div_le_iff₀ (mul_pos hE (ht i r))]
    have key : Real.exp (-6 * T r) = Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) *
        Real.exp (-2 * T r) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [key]
    have := hlow i r
    have hpos : 0 ≤ Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) :=
      mul_nonneg (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le) (Real.exp_pos _).le
    calc Λ r * (Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) * Real.exp (-2 * T r))
        = Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) *
          Real.exp (-2 * T r) := by ring
      _ ≤ Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) * (Λ r * t i r) :=
          mul_le_mul_of_nonneg_left this hpos
      _ = Λ r ^ 2 * Real.exp (-(1 / 2) * T r) * (Real.exp (-(7 / 2) * T r) * t i r) := by ring
  · have hl2 := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 2 (c := 1 / 2) (by norm_num)
    have hsum := hρ.add hl2
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun r => div_nonneg (add_nonneg (mul_nonneg (hρ0 r) (ht i r).le)
        (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le)) (ht i r).le) (fun r => ?_)
    rw [div_le_iff₀ (ht i r)]
    have hlo := hlow i r
    have k2 : Real.exp (-(5 / 2) * T r) = Real.exp (-(1 / 2) * T r) * Real.exp (-2 * T r) := by
      rw [← Real.exp_add]; ring_nf
    rw [k2]
    have p2 : 0 ≤ Λ r * Real.exp (-(1 / 2) * T r) := mul_nonneg (hΛ0 r).le (Real.exp_pos _).le
    have a2 := mul_le_mul_of_nonneg_left hlo p2
    nlinarith

end ConservativePair

/-! ### The returns `h = α⁻¹β` near the source (L1148–1160) -/

namespace FactorScheme

variable (Sc : FactorScheme)

open ConservativePair (wordInvF)

lemma length_wordInvF (u : List (Bool × Bool)) : (wordInvF u).length = u.length := by
  simp [wordInvF]

/-- **Estimates for `h = α⁻¹β`** (L1148–1160, eq:hess). Let the paths `α`, `β` (of lengths
`nα`, `nβ`) be slow from the lift `x̃` (prefix derivatives `≤ M`), let `β(x̃) = α(x̃) + d + m`
with `‖d‖ ≤ ν` and `m` integral, and let the step matrix satisfy
`‖D_α⁻¹ D_β - I - tA‖ ≤ ε`. For the signed word `h = β ++ α⁻¹` (`β` first) and the shift
`n = -B m`, the return moves `x̃` by at most `2 (2 M_u²) ν`, `M_u = 4M²`, and on the ball of
radius `R₀` its derivative is within `2ε + C_u δ_u (M + C₁ R₀) + M_u C₁ R₀` of `I + tA`, where
`C₁ = 8 nβ L⁴ (2M²)³`, `C_u = 8 nα L⁴ (2M_u²)³` and `δ_u = ν + 2 (2M²) R₀`. -/
theorem return_estimates (ω : ParamSpace) (α β : List (Bool × Bool)) (x0 : R2) {M ν R0 t ε : ℝ}
    (A : M₂)
    (hα : ∀ j ≤ α.length, ‖fderiv ℝ ((Sc.pair ω).signedCM (α.take j)).toFun x0‖ ≤ M)
    (hβ : ∀ j ≤ β.length, ‖fderiv ℝ ((Sc.pair ω).signedCM (β.take j)).toFun x0‖ ≤ M)
    (d : R2) (m : Fin 2 → ℤ) (hd : ‖d‖ ≤ ν)
    (hcell : ((Sc.pair ω).signedCM β).toFun x0 = ((Sc.pair ω).signedCM α).toFun x0 + d + lat m)
    (hstep : ‖(jetMat (frameOf (fderiv ℝ ((Sc.pair ω).signedCM α).toFun x0)))⁻¹ *
      jetMat (frameOf (fderiv ℝ ((Sc.pair ω).signedCM β).toFun x0)) - 1 - t • A‖ ≤ ε)
    (hR0 : 0 ≤ R0)
    (s1 : 4 * β.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * R0 ≤ 1) (s2 : 2 * (2 * M ^ 2) * R0 ≤ 1)
    (s3 : 4 * α.length * Sc.L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (ν + 2 * (2 * M ^ 2) * R0) ≤ 1)
    (s4 : 2 * (2 * (4 * M ^ 2) ^ 2) * (ν + 2 * (2 * M ^ 2) * R0) ≤ 1) :
    ‖((Sc.pair ω).signedCM (β ++ wordInvF α)).toFun x0 +
        lat (-(((Sc.pair ω).signedCM (wordInvF α)).A.mulVec m)) - x0‖ ≤
      2 * (2 * (4 * M ^ 2) ^ 2) * ν ∧
    ∀ y, ‖y - x0‖ ≤ R0 →
      ‖fderiv ℝ ((Sc.pair ω).signedCM (β ++ wordInvF α)).toFun y - ContinuousLinearMap.id ℝ R2 -
        t • matCLM A‖ ≤ 2 * ε +
          8 * α.length * Sc.L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (ν + 2 * (2 * M ^ 2) * R0) *
            (M + 8 * β.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * R0) +
          4 * M ^ 2 * (8 * β.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 * R0) := by
  set F := Sc.pair ω with hF
  set u := wordInvF α with hu
  set G := (F.signedCM u).toFun with hG
  set Hα := (F.signedCM α).toFun with hHα
  set Hβ := (F.signedCM β).toFun with hHβ
  set A0 := Hα x0 with hA0
  set Mu := 4 * M ^ 2 with hMu
  set δu := ν + 2 * (2 * M ^ 2) * R0 with hδu
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hα 0 (Nat.zero_le _))
  have hulen : u.length = α.length := length_wordInvF α
  -- slowness of the inverse path from `A0`
  have huslow : ∀ j ≤ u.length, ‖(F.signedCM (u.take j)).derT (tproj A0)‖ ≤ Mu := by
    intro j hj
    rw [ConservativeMap.derT_tproj]
    exact F.slow_wordInvF α x0 hα j (hulen ▸ hj)
  have hβslow : ∀ j ≤ β.length, ‖(F.signedCM (β.take j)).derT (tproj x0)‖ ≤ M := by
    intro j hj; rw [ConservativeMap.derT_tproj]; exact hβ j hj
  have hGA0 : G A0 = x0 := F.signedCM_wordInvF_toFun α x0
  have hHh : (F.signedCM (β ++ u)).toFun = G ∘ Hβ := F.signedCM_append_toFun β u
  -- the value
  have hδν : ν ≤ δu := by have : 0 ≤ 2 * (2 * M ^ 2) * R0 := by positivity
                          linarith
  have hMu0 : 0 ≤ 2 * (2 * Mu ^ 2) := by positivity
  have hval := (Sc.local_det ω u A0 (A0 + d) (δ := ν) huslow
    (by rw [add_sub_cancel_left]; exact hd)
    (le_trans (by rw [hulen]; gcongr) s3) (le_trans (by gcongr) s4)).1 u.length le_rfl
  rw [List.take_length] at hval
  refine ⟨?_, ?_⟩
  · have e : (F.signedCM (β ++ u)).toFun x0 + lat (-((F.signedCM u).A.mulVec m)) - x0 =
        G (A0 + d) - G A0 := by
      have hadd : G (A0 + d + lat m) = G (A0 + d) + lat ((F.signedCM u).A.mulVec m) :=
        (F.signedCM u).toFun_add_lat (A0 + d) m
      rw [hHh, Function.comp, hcell, hadd, hGA0]
      funext i; simp [lat]
    rw [e]; exact hval
  · intro y hy
    -- `lem:local` for `β` from `x0`
    obtain ⟨hβpos, hβder⟩ := Sc.local_det ω β x0 y hβslow hy s1 s2
    have hβpos' := hβpos β.length le_rfl
    rw [List.take_length] at hβpos'
    set C1 := 8 * β.length * Sc.L ^ 4 * (2 * M ^ 2) ^ 3 with hC1
    set Cu := 8 * α.length * Sc.L ^ 4 * (2 * Mu ^ 2) ^ 3 with hCu
    -- the point where `D G` is evaluated, moved back by the lattice
    set q := Hβ y - lat m with hq
    have hqA0 : ‖q - A0‖ ≤ δu := by
      have : q - A0 = (Hβ y - Hβ x0) + d := by rw [hq, hcell]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [hδu]; linarith
    obtain ⟨-, hGder⟩ := Sc.local_det ω u A0 q huslow hqA0 (by rw [hulen]; exact s3) s4
    rw [hulen] at hGder
    have hDGq : fderiv ℝ G (Hβ y) = fderiv ℝ G q := by
      have : Hβ y = q + lat m := by rw [hq]; abel
      rw [this]; exact (F.signedCM u).toLift.fderiv_add_lat q m
    set Z0 := fderiv ℝ G A0 with hZ0
    set Xα := fderiv ℝ Hα x0 with hXα
    set Xβ := fderiv ℝ Hβ x0 with hXβ
    have hZX : Z0.comp Xα = ContinuousLinearMap.id ℝ R2 := F.fderiv_wordInvF_comp α x0
    have hZ0n : ‖Z0‖ ≤ Mu := by
      have := F.slow_wordInvF α x0 hα α.length le_rfl
      rwa [← hulen, List.take_length] at this
    have hXβn : ‖Xβ‖ ≤ M := by
      have := hβ β.length le_rfl
      rwa [List.take_length] at this
    have hstep' := step_clm_bound Xα Xβ t A hstep
    rw [matCLM_inv_jetMat_eq Xα Z0 ((F.signedCM α).abs_det x0) hZX] at hstep'
    have hderH : fderiv ℝ (F.signedCM (β ++ u)).toFun y =
        (fderiv ℝ G q).comp (fderiv ℝ Hβ y) := by
      rw [F.fderiv_signedCM_append β u y, ← hDGq]
    have hβy : ‖fderiv ℝ Hβ y‖ ≤ M + C1 * R0 := by
      have : fderiv ℝ Hβ y = Xβ + (fderiv ℝ Hβ y - Xβ) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add hXβn hβder)
    have heq : (fderiv ℝ G q).comp (fderiv ℝ Hβ y) - ContinuousLinearMap.id ℝ R2 -
        t • matCLM A = (Z0.comp Xβ - ContinuousLinearMap.id ℝ R2 - t • matCLM A) +
          (fderiv ℝ G q - Z0).comp (fderiv ℝ Hβ y) + Z0.comp (fderiv ℝ Hβ y - Xβ) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [hderH, heq]
    have hGq : ‖fderiv ℝ G q - Z0‖ ≤ Cu * δu := hGder
    have hCu0 : 0 ≤ Cu * δu := (norm_nonneg _).trans hGq
    have hβd : ‖fderiv ℝ Hβ y - Xβ‖ ≤ C1 * R0 := hβder
    calc _ ≤ ‖Z0.comp Xβ - ContinuousLinearMap.id ℝ R2 - t • matCLM A‖ +
          ‖(fderiv ℝ G q - Z0).comp (fderiv ℝ Hβ y)‖ + ‖Z0.comp (fderiv ℝ Hβ y - Xβ)‖ :=
          norm_add₃_le
      _ ≤ 2 * ε + Cu * δu * (M + C1 * R0) + Mu * (C1 * R0) := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hGq hβy (norm_nonneg _) hCu0)
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hZ0n hβd (norm_nonneg _) (by positivity))

/-! ### Assembly -/

/-- Two lifted points whose torus images have the same fine position cell differ by a
lattice vector plus a vector of sup norm at most `1/N`. -/
lemma cell_shift (r : ℕ) (z z' : R2) (P P' : RowFrame)
    (h : (fineBoxOf r (tproj z, P)).pos = (fineBoxOf r (tproj z', P')).pos) :
    ∃ (d : R2) (m : Fin 2 → ℤ), ‖d‖ ≤ 1 / (boxN r : ℝ) ∧ z' = z + d + lat m := by
  have hN : (0 : ℝ) < boxN r := by exact_mod_cast boxN_pos r
  obtain ⟨ma, hma⟩ := (tproj_eq_iff z (torusRep (tproj z))).1 (tproj_torusRep _).symm
  obtain ⟨mb, hmb⟩ := (tproj_eq_iff z' (torusRep (tproj z'))).1 (tproj_torusRep _).symm
  set ra := torusRep (tproj z)
  set rb := torusRep (tproj z')
  refine ⟨rb - ra, ma - mb, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hi := congrFun h i
    simp only [fineBoxOf] at hi
    have := Int.abs_sub_lt_one_of_floor_eq_floor hi
    rw [← sub_mul, abs_mul, abs_of_pos hN] at this
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, le_div_iff₀ hN]
    exact this.le
  · rw [lat_sub, hma, hmb]; abel

lemma slow_reverse (F : ConservativePair) (w : List (Bool × Bool)) (x0 : R2) {M : ℝ}
    (hs : F.SlowAt w (tproj x0) M) :
    ∀ j ≤ w.reverse.length, ‖fderiv ℝ (F.signedCM (w.reverse.take j)).toFun x0‖ ≤ M := by
  intro j hj
  rw [List.take_reverse]
  have := hs (w.length - j) (Nat.sub_le _ _)
  rwa [ConservativeMap.derT_tproj] at this

lemma term_le {c M P : ℝ} {a : ℕ} (_hc : 0 ≤ c) (hc' : c ≤ 2 ^ 24) (hM : 1 ≤ M) (ha : a ≤ 15)
    (hP : 0 ≤ P) : c * (M ^ a * P) ≤ 2 ^ 24 * (M ^ 15 * P) :=
  mul_le_mul hc' (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM ha) hP)
    (mul_nonneg (pow_nonneg (by linarith) _) hP) (by norm_num)

/-- The numerical conditions of `return_estimates` at the paper's scales, with `R₀ = 4e`,
`e = e^{-5T/2}`, `ν ≤ e^{-6T} ≤ e` and `Λ = 2^{24} L⁴ n M^{15}`, once `Λ e ≤ 1`. -/
lemma final_arith {n L M e ν e6 : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hM : 1 ≤ M) (he : 0 ≤ e)
    (hν0 : 0 ≤ ν) (hν : ν ≤ e6) (he6 : e6 ≤ e) (hΛe : 2 ^ 24 * L ^ 4 * n * M ^ 15 * e ≤ 1) :
    4 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e) ≤ 1 ∧ 2 * (2 * M ^ 2) * (4 * e) ≤ 1 ∧
    4 * n * L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (ν + 2 * (2 * M ^ 2) * (4 * e)) ≤ 1 ∧
    2 * (2 * (4 * M ^ 2) ^ 2) * (ν + 2 * (2 * M ^ 2) * (4 * e)) ≤ 1 ∧
    2 * (2 * (4 * M ^ 2) ^ 2) * ν ≤ 2 ^ 24 * L ^ 4 * n * M ^ 15 * e6 ∧
    8 * n * L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (ν + 2 * (2 * M ^ 2) * (4 * e)) *
        (M + 8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e)) +
      4 * M ^ 2 * (8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e)) ≤
      2 ^ 24 * L ^ 4 * n * M ^ 15 * e := by
  set P := n * L ^ 4 * e with hP
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hnL : 1 ≤ n * L ^ 4 := one_le_mul_of_one_le_of_one_le hn hL4
  have hP0 : 0 ≤ P := by positivity
  have heP : e ≤ P := by rw [hP]; exact le_mul_of_one_le_left he hnL
  have hΛ : 2 ^ 24 * (M ^ 15 * P) ≤ 1 := by
    have : 2 ^ 24 * L ^ 4 * n * M ^ 15 * e = 2 ^ 24 * (M ^ 15 * P) := by rw [hP]; ring
    linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM0 : 0 ≤ M := by linarith
  have hδ : ν + 2 * (2 * M ^ 2) * (4 * e) ≤ 17 * M ^ 2 * e := by
    have : e ≤ M ^ 2 * e := le_mul_of_one_le_left he hM2
    nlinarith
  have hδ0 : 0 ≤ ν + 2 * (2 * M ^ 2) * (4 * e) := by positivity
  have s1 : 4 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e) ≤ 1 := by
    have e1 : 4 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e) = 128 * (M ^ 6 * P) := by rw [hP]; ring
    rw [e1]; exact (term_le (by norm_num) (by norm_num) hM (by norm_num) hP0).trans hΛ
  have hC1 : 8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e) ≤ 2 := by linarith
  refine ⟨s1, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : 2 * (2 * M ^ 2) * (4 * e) = 16 * (M ^ 2 * e) := by ring
    rw [e1]
    calc 16 * (M ^ 2 * e) ≤ 16 * (M ^ 2 * P) := by gcongr
      _ ≤ 2 ^ 24 * (M ^ 15 * P) := term_le (by norm_num) (by norm_num) hM (by norm_num) hP0
      _ ≤ 1 := hΛ
  · calc _ ≤ 4 * n * L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (17 * M ^ 2 * e) := by gcongr
      _ = 2228224 * (M ^ 14 * P) := by rw [hP]; ring
      _ ≤ 2 ^ 24 * (M ^ 15 * P) := term_le (by norm_num) (by norm_num) hM (by norm_num) hP0
      _ ≤ 1 := hΛ
  · calc _ ≤ 2 * (2 * (4 * M ^ 2) ^ 2) * (17 * M ^ 2 * e) := by gcongr
      _ = 1088 * (M ^ 6 * e) := by ring
      _ ≤ 1088 * (M ^ 6 * P) := by gcongr
      _ ≤ 2 ^ 24 * (M ^ 15 * P) := term_le (by norm_num) (by norm_num) hM (by norm_num) hP0
      _ ≤ 1 := hΛ
  · have he60 : 0 ≤ e6 := hν0.trans hν
    calc _ ≤ 2 * (2 * (4 * M ^ 2) ^ 2) * e6 := by gcongr
      _ = 64 * (M ^ 4 * 1) * e6 := by ring
      _ ≤ 2 ^ 24 * (M ^ 15 * (n * L ^ 4)) * e6 := by
          have hc : 64 * (M ^ 4 * 1) ≤ 2 ^ 24 * (M ^ 15 * (n * L ^ 4)) :=
            (term_le (by norm_num) (by norm_num) hM (by norm_num) zero_le_one).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnL (by positivity))
                (by norm_num))
          exact mul_le_mul_of_nonneg_right hc he60
      _ = 2 ^ 24 * L ^ 4 * n * M ^ 15 * e6 := by ring
  · have hMC : M + 8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e) ≤ 3 * M := by linarith
    have hfirst : 8 * n * L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 *
        (ν + 2 * (2 * M ^ 2) * (4 * e)) * (M + 8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e)) ≤
        13369344 * (M ^ 15 * P) := by
      calc _ ≤ 8 * n * L ^ 4 * (2 * (4 * M ^ 2) ^ 2) ^ 3 * (17 * M ^ 2 * e) * (3 * M) := by
            gcongr
        _ = 13369344 * (M ^ 15 * P) := by rw [hP]; ring
    have hsecond : 4 * M ^ 2 * (8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e)) ≤
        1024 * (M ^ 15 * P) := by
      have e1 : 4 * M ^ 2 * (8 * n * L ^ 4 * (2 * M ^ 2) ^ 3 * (4 * e)) = 1024 * (M ^ 8 * P) := by
        rw [hP]; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hM (by norm_num)) hP0) (by norm_num)
    have : 2 ^ 24 * L ^ 4 * n * M ^ 15 * e = 2 ^ 24 * (M ^ 15 * P) := by rw [hP]; ring
    rw [this]
    have hMP : 0 ≤ M ^ 15 * P := by positivity
    linarith

lemma boxM_eq (r : ℕ) : Real.exp ((((3 ^ r : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)) = boxM r := by
  rw [boxM]; push_cast; rfl

lemma tendsto_log_three_pow_div :
    Tendsto (fun r : ℕ => Real.log (((3 ^ r : ℕ) : ℝ)) / boxT r) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero
  refine (h.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))).congr ?_
  intro r
  simp only [Function.comp, boxT]
  push_cast
  rfl

open Classical in
/-- **`prop:returns`** (L1080–1175). If (eq:jet) holds for all large `r` and the good words at
`x` have mass at least `1/2` for infinitely many `r`, the local-return property holds at a lift
of `x`. -/
theorem returnsAt_of_good (B : ℝ) (J K : ℕ) (ω : ParamSpace) (x : Torus)
    (hbox : ∀ᶠ r in atTop, Sc.BoxBound B J K ω r)
    (hgood : ∃ᶠ r in atTop, (1 / 2 : ℝ) ≤ (((ConservativePair.reducedWords (3 ^ r)).filter
        fun w => (Sc.pair ω).GoodW B J K r x w).card : ℝ) /
          (ConservativePair.reducedWords (3 ^ r)).card) :
    ∃ x0 : R2, tproj x0 = x ∧ (Sc.pair ω).ReturnsAt x0 := by
  obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨x0, rfl, ?_⟩
  obtain ⟨φ, hφ, hk⟩ := Sc.frequently_three_jet_steps B J K ω (tproj x0) hbox hgood
  choose a b t A hab hA ht hdet3 hstep using hk
  set F := Sc.pair ω with hF
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- scales
  set T : ℕ → ℝ := fun k => boxT (φ k) with hT
  set M : ℕ → ℝ := fun k => boxM (φ k) with hM
  set nn : ℕ → ℝ := fun k => ((3 ^ φ k : ℕ) : ℝ) with hnn
  set Λ : ℕ → ℝ := fun k => 2 ^ 24 * Sc.L ^ 4 * nn k * M k ^ 15 with hΛ
  set ρ0 : ℕ → ℝ := fun k => 2 * M k * (4 * (1 + 3 * M k ^ 2) * Real.exp (-T k)) with hρ0
  have hM1 : ∀ k, 1 ≤ M k := fun k => Real.one_le_exp (by positivity)
  have hT1 : ∀ k, 1 ≤ T k := fun k => one_le_boxT _
  have hnn1 : ∀ k, 1 ≤ nn k := fun k => by
    simp only [hnn]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have hL1 : 1 ≤ Sc.L := Sc.one_le_L
  have hΛ1 : ∀ k, 1 ≤ Λ k := fun k => by
    simp only [hΛ]
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL1)) (hnn1 k))
      (one_le_pow₀ (hM1 k))
  have hTt : Tendsto T atTop atTop := tendsto_boxT.comp hφt
  have hlogM : Tendsto (fun k => Real.log (M k) / T k) atTop (𝓝 0) :=
    tendsto_log_boxM_div.comp hφt
  have hlogn : Tendsto (fun k => Real.log (nn k) / T k) atTop (𝓝 0) :=
    tendsto_log_three_pow_div.comp hφt
  have hlogΛ : Tendsto (fun k => Real.log (Λ k) / T k) atTop (𝓝 0) := by
    have hc : Tendsto (fun k => Real.log (2 ^ 24 * Sc.L ^ 4) / T k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hTt
    have := (hc.add hlogn).add (hlogM.const_mul 15)
    simp only [add_zero, mul_zero] at this
    refine this.congr fun k => ?_
    have h1 : (2 : ℝ) ^ 24 * Sc.L ^ 4 ≠ 0 := by positivity
    have h2 : nn k ≠ 0 := by linarith [hnn1 k]
    have h3 : M k ^ 15 ≠ 0 := by have := hM1 k; positivity
    simp only [hΛ]
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_pow]
    have hT0 : T k ≠ 0 := by linarith [hT1 k]
    field_simp
    push_cast
    ring
  -- the steps
  have hρ0nn : ∀ k, 0 ≤ ρ0 k := fun k => by
    have := hM1 k; simp only [hρ0]; positivity
  have hρ0le : ∀ k, ρ0 k ≤ 32 * (M k ^ 3 * Real.exp (-1 * T k)) := fun k => by
    have hm := hM1 k
    have h4 : 1 + 3 * M k ^ 2 ≤ 4 * M k ^ 2 := by nlinarith
    have he := Real.exp_pos (-T k)
    simp only [hρ0, neg_mul, one_mul]
    have : 2 * M k * (4 * (1 + 3 * M k ^ 2) * Real.exp (-T k)) ≤
        2 * M k * (4 * (4 * M k ^ 2) * Real.exp (-T k)) := by gcongr
    nlinarith
  have hρt : Tendsto (fun k => 2 * (14 * ρ0 k)) atTop (𝓝 0) := by
    have hl := (tendsto_pow_mul_exp_neg hTt hM1 hlogM 3 one_pos).const_mul (28 * 32)
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun k => by have := hρ0nn k; positivity) (fun k => ?_)
    have := hρ0le k
    linarith
  have hsteps : ∀ i k, Real.exp (-2 * T k) / Λ k ≤ t k i ∧ t k i ≤ Λ k * Real.exp (-T k) := by
    intro i k
    obtain ⟨h1, h2⟩ := ht k i
    have hm := hM1 k
    have h8 : 8 * M k ≤ Λ k := by
      simp only [hΛ]
      have : M k ≤ M k ^ 15 := by
        calc M k = M k ^ 1 := (pow_one _).symm
          _ ≤ M k ^ 15 := pow_le_pow_right₀ hm (by norm_num)
      have hLn : 1 ≤ Sc.L ^ 4 * nn k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (hnn1 k)
      nlinarith
    constructor
    · refine le_trans ?_ h1
      have hW : boxW (φ k) = Real.exp (-2 * T k) := rfl
      rw [hW]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h8
    · have h64 : 64 * M k ^ 3 ≤ Λ k := by
        simp only [hΛ]
        have : M k ^ 3 ≤ M k ^ 15 := pow_le_pow_right₀ hm (by norm_num)
        have hLn : 1 ≤ Sc.L ^ 4 * nn k :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (hnn1 k)
        have h15 : 0 ≤ M k ^ 15 := by positivity
        nlinarith
      have he := Real.exp_pos (-T k)
      have h := hρ0le k
      change 2 * M k * (4 * (1 + 3 * M k ^ 2) * Real.exp (-T k)) ≤
        32 * (M k ^ 3 * Real.exp (-1 * T k)) at h
      rw [neg_one_mul] at h
      have key : 2 * (2 * M k * (4 * (1 + 3 * M k ^ 2) * Real.exp (-T k))) ≤
          Λ k * Real.exp (-T k) :=
        calc _ ≤ 2 * (32 * (M k ^ 3 * Real.exp (-T k))) := by linarith
          _ = (64 * M k ^ 3) * Real.exp (-T k) := by ring
          _ ≤ Λ k * Real.exp (-T k) := mul_le_mul_of_nonneg_right h64 he.le
      exact h2.trans key
  -- paths and shifts
  have hshift : ∀ k i, ∃ (d : R2) (m : Fin 2 → ℤ), ‖d‖ ≤ 1 / (boxN (φ k) : ℝ) ∧
      (F.signedCM (b k i).reverse).toFun x0 =
        (F.signedCM (a k i).reverse).toFun x0 + d + lat m := fun k i =>
    cell_shift (φ k) _ _ _ _ (hab k i).2.2
  choose d m hd hcell using hshift
  -- the eventual smallness
  have hQ : ∀ᶠ k in atTop, Λ k * Real.exp (-(5 / 2) * T k) ≤ 1 := by
    have := tendsto_pow_mul_exp_neg hTt hΛ1 hlogΛ 1 (c := 5 / 2) (by norm_num)
    simp only [pow_one] at this
    exact this.eventually (Iic_mem_nhds one_pos)
  have hlen : ∀ k (w : List (Bool × Bool)), w ∈ ConservativePair.reducedWords (3 ^ φ k) →
      (w.reverse.length : ℝ) = nn k := fun k w hw => by
    rw [List.length_reverse, (ConservativePair.mem_reducedWords.1 hw).1]
  have hslowP : ∀ k (w : List (Bool × Bool)), (Sc.pair ω).GoodW B J K (φ k) (tproj x0) w →
      ∀ j ≤ w.reverse.length, ‖fderiv ℝ (F.signedCM (w.reverse.take j)).toFun x0‖ ≤ M k :=
    fun k w hw => slow_reverse F w x0 (by have := hw.1; rwa [boxM_eq] at this)
  have hest : ∀ i, ∀ᶠ k in atTop,
      ‖(F.signedCM ((b k i).reverse ++ wordInvF (a k i).reverse)).toFun x0 +
          lat (-((F.signedCM (wordInvF (a k i).reverse)).A.mulVec (m k i))) - x0‖ ≤
        Λ k * Real.exp (-6 * T k) ∧
      ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T k)),
        ‖fderiv ℝ (F.signedCM ((b k i).reverse ++ wordInvF (a k i).reverse)).toFun y -
          ContinuousLinearMap.id ℝ R2 - t k i • matCLM (A k i)‖ ≤
          2 * (14 * ρ0 k) * t k i + Λ k * Real.exp (-(5 / 2) * T k) := by
    intro i
    filter_upwards [hQ] with k hk
    obtain ⟨⟨ha, hga⟩, ⟨hb, hgb⟩, -⟩ := hab k i
    have hν : 1 / (boxN (φ k) : ℝ) ≤ Real.exp (-6 * T k) := inv_boxN_le (φ k)
    have he6 : Real.exp (-6 * T k) ≤ Real.exp (-(5 / 2) * T k) :=
      Real.exp_le_exp.2 (by nlinarith [hT1 k])
    obtain ⟨s1, s2, s3, s4, hV, hDb⟩ := final_arith (hnn1 k) hL1 (hM1 k)
      (Real.exp_pos (-(5 / 2) * T k)).le (by positivity) hν he6 hk
    obtain ⟨hv, hdd⟩ := Sc.return_estimates ω (a k i).reverse (b k i).reverse x0 (A k i)
      (hslowP k _ hga) (hslowP k _ hgb) (d k i) (m k i) (hd k i) (hcell k i) (hstep k i)
      (by positivity) (by rw [hlen k _ hb]; exact s1) s2 (by rw [hlen k _ ha]; exact s3) s4
    rw [hlen k _ ha, hlen k _ hb] at hdd
    refine ⟨hv.trans hV, fun y hy => ?_⟩
    have hy' : ‖y - x0‖ ≤ 4 * Real.exp (-(5 / 2) * T k) := by
      rw [← dist_eq_norm]; exact hy
    refine (hdd y hy').trans ?_
    have e : 2 * (14 * (2 * boxM (φ k) * (4 * (1 + 3 * boxM (φ k) ^ 2) *
        Real.exp (-boxT (φ k)))) * t k i) = 2 * (14 * ρ0 k) * t k i := by
      simp only [hρ0]; ring
    rw [e]
    linarith
  exact F.returnsAt_of_unif x0 T Λ hTt hΛ1 hlogΛ (fun i k => A k i) (fun i k => (hA k i).1)
    (fun i k => (hA k i).2) hdet3 (fun i k => (b k i).reverse ++ wordInvF (a k i).reverse)
    (fun i k => -((F.signedCM (wordInvF (a k i).reverse)).A.mulVec (m k i)))
    (fun i k => t k i) hsteps (fun k => 2 * (14 * ρ0 k)) (fun k => by have := hρ0nn k; positivity)
    hρt (fun i => (hest i).mono fun k hk => hk.1) (fun i => (hest i).mono fun k hk => hk.2)

/-! ### No common lift for almost every pair -/

open MeasureTheory in
lemma isStationary_of_commonLift {X : Type*} [MeasurableSpace X] {T₁ T₂ : X → X}
    {μ : Measure X} (h : IsCommonLift T₁ T₂ μ) : IsStationary T₁ T₂ μ := by
  rw [IsStationary, markovDual, h.1, h.2, ← two_smul ENNReal μ, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

open MeasureTheory Classical in
/-- **No common lift for almost every pair** (L1176–1180): `prop:box` (`box_ae`), `prop:slow`
(`tendsto_integral_good`, with `treeLossBound_ae`, `graph_ae` and `free_ae`), the passage to
frequently good points (`ae_frequently_half_le`), `prop:returns` (`returnsAt_of_good`) and
`prop:exclude` (`noCommonLift_of_returns`). -/
theorem noCommonLift_ae : ∀ᵐ ω ∂paramLaw, (Sc.pair ω).NoCommonLift := by
  obtain ⟨B, hB, J, hJ, hBKJ⟩ := Sc.exists_scales
  have hB1 : 1 < B := by linarith [Sc.hκ]
  filter_upwards [Sc.box_ae hB1.le hJ (le_refl 4) hBKJ, Sc.treeLossBound_ae hB hJ, Sc.graph_ae,
    Sc.free_ae] with ω hbox htree hgraph hfree
  refine (Sc.pair ω).noCommonLift_of_returns fun ρ hρp hρ => ?_
  have hst : IsStationary (Sc.pair ω).1.torusMap (Sc.pair ω).2.torusMap (ρ.map Prod.fst) :=
    isStationary_of_commonLift ⟨(Sc.pair ω).1.map_torusMap_fst hρ.1,
      (Sc.pair ω).2.map_torusMap_fst hρ.2⟩
  have hprob : IsProbabilityMeasure (ρ.map Prod.fst) :=
    (inferInstance : IsProbabilityMeasure ρ.fst)
  have hfree' := hfree (ρ.map Prod.fst) hprob hst
  have hint := (Sc.pair ω).tendsto_integral_good B hB1 J 4 (le_refl 4) (htree hgraph.1) ρ hρ
    hfree'
  set g : ℕ → Torus → ℝ := fun r q => (((ConservativePair.reducedWords (3 ^ r)).filter
    fun w => (Sc.pair ω).GoodW B J 4 r q w).card : ℝ) /
      (ConservativePair.reducedWords (3 ^ r)).card with hg
  have hg1 : ∀ r q, g r q ≤ 1 := fun r q => by
    simp only [hg]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have hint' : Tendsto (fun r => ∫ q, g r q ∂(ρ.map Prod.fst)) atTop (𝓝 1) := by
    refine hint.congr fun r => ?_
    congr 1
    funext q
    simp only [hg, ConservativePair.GoodW]
    congr
  have hfreq := ae_frequently_half_le (ρ.map Prod.fst) g hg1 hint'
  have hfst : ρ.fst = ρ.map Prod.fst := rfl
  rw [hfst]
  filter_upwards [hfreq] with q hq
  exact Sc.returnsAt_of_good B J 4 ω q hbox hq

/-- **Expansion on average for almost every pair** (`prop:sample`, expansion half), given
Kingman (E2): `expanding_ae_of_noCommonLift` with `noCommonLift_ae`. -/
theorem expanding_ae (hK : KingmanStatement) :
    ∀ᵐ ω ∂paramLaw, ExpandingOnAverage (Sc.pair ω) :=
  Sc.expanding_ae_of_noCommonLift hK Sc.noCommonLift_ae

end FactorScheme

end TorusEoA

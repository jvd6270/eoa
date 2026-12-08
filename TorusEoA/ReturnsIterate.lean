import TorusEoA.Returns
import TorusEoA.IterReturn
import TorusEoA.DerivLipschitz

/-!
# Iterated returns on the torus (`lem:iter` in torus coordinates)

The proof of `prop:exclude` (torus paper L1245–1300) applies `lem:iter` to the rescaled returns
`G_r(z) = (H_r(x̃ + R_r z) + n_r − x̃)/R_r` of the lifts `H_r` of signed words `w_r`, and reads
the result on the torus. The `k`-fold iterate of `G_r` is the rescaled lift of the `k`-fold
repetition `iterWord w_r k`, up to an integer translation (`returnMap_iterate`). The affine
rescaling `z ↦ x̃ + R_r z` cancels in derivatives (`fderiv_returnMap_iterate`). So the torus map
of `Θ_r = iterWord w_r ⌊s/t_r⌋` sends `B(x, R_r)` into `B(x, 4R_r)`, and `D Θ_r → exp(sA)`
uniformly on `B(x, R_r)` (`returns_iterate_torus`).
-/

open Filter Topology

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The lift of a concatenated signed word: `u` acts first. -/
lemma signedCM_append_toFun (u v : List (Bool × Bool)) :
    (F.signedCM (u ++ v)).toFun = (F.signedCM v).toFun ∘ (F.signedCM u).toFun := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show (F.signedCM (u ++ v)).toFun ∘ (F.letterCM a).toFun = _
    rw [ih]
    rfl

/-- The lift of the `k`-fold repetition of `w` is the `k`-th iterate of the lift of `w`. -/
lemma signedCM_iterWord_toFun (w : List (Bool × Bool)) (k : ℕ) :
    (F.signedCM (iterWord w k)).toFun = (F.signedCM w).toFun^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : iterWord w (k + 1) = w ++ iterWord w k := by
      simp [iterWord, List.replicate_succ]
    rw [this, signedCM_append_toFun, ih, Function.iterate_succ]

/-- The lattice shift accumulated by `k` rescaled returns. -/
def accLat (h : ConservativeMap) (n : Fin 2 → ℤ) : ℕ → (Fin 2 → ℤ)
  | 0 => 0
  | j + 1 => h.A.mulVec (accLat h n j) + n

/-- Iterates of the rescaled return: `G^[k] z = R⁻¹ (H^[k](x̃ + R z) + m_k − x̃)`, with the
accumulated lattice shift `m_k = accLat (signedCM w) n k`. -/
lemma returnMap_iterate (x0 : R2) (w : List (Bool × Bool)) (n : Fin 2 → ℤ) {R : ℝ}
    (hR : R ≠ 0) (k : ℕ) (z : R2) :
    (F.returnMap x0 w n R)^[k] z =
      R⁻¹ • ((F.signedCM w).toFun^[k] (x0 + R • z) + lat (accLat (F.signedCM w) n k) - x0) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, accLat, lat_zero, add_zero, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ hR, one_smul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, returnMap, smul_smul, mul_inv_cancel₀ hR, one_smul,
      add_sub_cancel, (F.signedCM w).toFun_add_lat, Function.iterate_succ_apply', accLat, lat_add]
    congr 1
    abel

/-- The affine rescaling cancels in derivatives: `D_z (G^[k]) = D_{x̃ + R z} (H^[k])`. -/
lemma fderiv_returnMap_iterate (x0 : R2) (w : List (Bool × Bool)) (n : Fin 2 → ℤ) {R : ℝ}
    (hR : R ≠ 0) (k : ℕ) (z : R2) :
    fderiv ℝ ((F.returnMap x0 w n R)^[k]) z =
      fderiv ℝ ((F.signedCM w).toFun^[k]) (x0 + R • z) := by
  have hfun : (F.returnMap x0 w n R)^[k] = fun z =>
      R⁻¹ • ((F.signedCM w).toFun^[k] (x0 + R • z) + lat (accLat (F.signedCM w) n k) - x0) :=
    funext (F.returnMap_iterate x0 w n hR k)
  have hd : Differentiable ℝ ((F.signedCM w).toFun^[k]) := by
    rw [← signedCM_iterWord_toFun]
    exact (F.signedCM (iterWord w k)).contDiff_toFun.differentiable (by norm_num)
  have hin : HasFDerivAt (fun z : R2 => x0 + R • z) (R • ContinuousLinearMap.id ℝ R2) z :=
    ((hasFDerivAt_id z).const_smul R).const_add x0
  have hc := (hd (x0 + R • z)).hasFDerivAt.comp z hin
  have hall : HasFDerivAt (fun z =>
      R⁻¹ • ((F.signedCM w).toFun^[k] (x0 + R • z) + lat (accLat (F.signedCM w) n k) - x0))
      (R⁻¹ • ((fderiv ℝ ((F.signedCM w).toFun^[k]) (x0 + R • z)).comp
        (R • ContinuousLinearMap.id ℝ R2))) z :=
    ((hc.add_const (lat (accLat (F.signedCM w) n k))).sub_const x0).const_smul R⁻¹
  rw [hfun, hall.fderiv]
  ext v i
  simp [smul_smul, inv_mul_cancel₀ hR]

/-- **`lem:iter` on the torus.** Let `Θ_r` be the `⌊s/t_r⌋`-fold repetition of `w_r`. Its torus
map sends the ball `B(x, R_r)` into `B(x, 4R_r)`, and its derivative converges to `exp(sA)`
uniformly on that ball. -/
theorem returns_iterate_torus (x0 : R2) (w : ℕ → List (Bool × Bool)) (n : ℕ → (Fin 2 → ℤ))
    (A : R2 →L[ℝ] R2) (hA : ‖A‖ ≤ 1) (t : ℕ → ℝ) (ht : ∀ r, 0 < t r)
    (ht0 : Filter.Tendsto t Filter.atTop (nhds 0)) (R : ℕ → ℝ) (hR : ∀ r, 0 < R r)
    (hG : ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : R2) 4,
      ‖F.returnMap x0 (w r) (n r) (R r) z - z - t r • A z‖ ≤ t r * ε ∧
      ‖fderiv ℝ (F.returnMap x0 (w r) (n r) (R r)) z - ContinuousLinearMap.id ℝ R2 - t r • A‖
        ≤ t r * ε)
    (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 1 / 4) :
    ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ y ∈ Metric.closedBall (tproj x0) (R r),
      (F.signedCM (iterWord (w r) ⌊s / t r⌋₊)).torusMap y ∈ Metric.closedBall (tproj x0) (4 * R r) ∧
      ‖(F.signedCM (iterWord (w r) ⌊s / t r⌋₊)).derT y - NormedSpace.exp (s • A)‖ ≤ ε := by
  have hGd : ∀ r, Differentiable ℝ (F.returnMap x0 (w r) (n r) (R r)) := by
    intro r
    have hH : Differentiable ℝ (F.signedCM (w r)).toFun :=
      (F.signedCM (w r)).contDiff_toFun.differentiable (by norm_num)
    have hin : Differentiable ℝ (fun z : R2 => x0 + R r • z) :=
      (differentiable_id.const_smul (R r)).const_add x0
    exact (((hH.comp hin).add_const (lat (n r))).sub_const x0).const_smul (R r)⁻¹
  have key := iterate_returns A hA (fun r => F.returnMap x0 (w r) (n r) (R r)) hGd t ht ht0 hG
    s hs0 hs
  intro ε hε
  filter_upwards [key ε hε] with r hr
  intro y hy
  have hRr : R r ≠ 0 := (hR r).ne'
  induction y using QuotientAddGroup.induction_on with
  | H x =>
  obtain ⟨m, hm⟩ := exists_rep_dist_eq x0 x
  have hx' : tproj (x + lat m) = tproj x := tproj_add_lat x m
  set z : R2 := (R r)⁻¹ • (x + lat m - x0) with hz
  have hxz : x0 + R r • z = x + lat m := by
    rw [hz, smul_smul, mul_inv_cancel₀ hRr, one_smul]; abel
  have hzball : z ∈ Metric.closedBall (0 : R2) 1 := by
    have hy' : dist (tproj x) (tproj x0) ≤ R r := hy
    rw [mem_closedBall_zero_iff, hz, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hR r),
      ← dist_eq_norm, dist_comm, hm, dist_comm, inv_mul_le_iff₀ (hR r)]
    linarith
  obtain ⟨hball, hder⟩ := hr z hzball
  have hx'' : (QuotientAddGroup.mk x : Torus) = tproj (x + lat m) := hx'.symm
  rw [hx'']
  constructor
  · rw [ConservativeMap.torusMap_tproj, signedCM_iterWord_toFun, ← hxz]
    have h4 := hball ⌊s / t r⌋₊ le_rfl
    set v := (F.returnMap x0 (w r) (n r) (R r))^[⌊s / t r⌋₊] z with hv
    have hv' := F.returnMap_iterate x0 (w r) (n r) hRr ⌊s / t r⌋₊ z
    rw [← hv] at hv'
    set c := accLat (F.signedCM (w r)) (n r) ⌊s / t r⌋₊
    set u := (F.signedCM (w r)).toFun^[⌊s / t r⌋₊] (x0 + R r • z)
    have hu : u + lat c = x0 + R r • v := by
      rw [hv', smul_smul, mul_inv_cancel₀ hRr, one_smul]; abel
    have hproj : tproj u = tproj (x0 + R r • v) := by rw [← hu, tproj_add_lat]
    rw [hproj, Metric.mem_closedBall, dist_eq_norm, ← QuotientAddGroup.mk_sub, add_sub_cancel_left]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hR r), mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 h4) (hR r).le
  · rw [ConservativeMap.derT_tproj, signedCM_iterWord_toFun, ← hxz,
      ← F.fderiv_returnMap_iterate x0 (w r) (n r) hRr]
    exact hder

end ConservativePair

end TorusEoA

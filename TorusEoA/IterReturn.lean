import TorusEoA.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Iterating rescaled returns (`lem:iter`)

This file proves `lem:iter` of `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`
(lines 1245–1283). It is pure analysis in the plane `R2 = Fin 2 → ℝ` with the sup norm.

If rescaled returns `G_r` satisfy `(G_r − id)/t_r → A` in `C¹` on the ball of radius `4`, then
`⌊s/t_r⌋` iterates keep the unit ball inside the radius-`4` ball and their derivatives converge
uniformly to `exp(sA)` there.

The comparison map used for the iteration is `L_r = id + t_r A` (rather than `exp(t_r A)` as in
the paper); the two differ by `o(t_r)`, which is all that the telescoping argument needs. The
exponential is `NormedSpace.exp` in the Banach algebra `R2 →L[ℝ] R2` (no field argument).
-/

open Filter Topology

namespace TorusEoA

/-- Telescoping estimate for perturbed products in a normed ring: if `P (j+1) = X j * P j`
with `‖X j‖ ≤ c`, `‖Y‖ ≤ c`, `‖X j - Y‖ ≤ η` and `c ≥ 1`, then
`‖P j - Y ^ j‖ ≤ j c^j η`. -/
lemma norm_prod_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    {P X : ℕ → 𝔸} {Y : 𝔸} {c η : ℝ} {N : ℕ}
    (hc : 1 ≤ c) (hη : 0 ≤ η) (hY : ‖Y‖ ≤ c) (hP0 : P 0 = 1)
    (hstep : ∀ j < N, P (j + 1) = X j * P j ∧ ‖X j‖ ≤ c ∧ ‖X j - Y‖ ≤ η) :
    ∀ j ≤ N, ‖P j - Y ^ j‖ ≤ j * c ^ j * η := by
  intro j
  induction j with
  | zero => intro _; simp [hP0]
  | succ j ih =>
    intro hj
    obtain ⟨hPj, hXc, hXY⟩ := hstep j (by omega)
    have ih' := ih (by omega)
    have hc0 : 0 ≤ c := by linarith
    have hYj : ‖Y ^ j‖ ≤ c ^ j :=
      (norm_pow_le Y j).trans (pow_le_pow_left₀ (norm_nonneg _) hY j)
    have hcj0 : 0 ≤ c ^ j := pow_nonneg hc0 j
    have key : P (j + 1) - Y ^ (j + 1) = X j * (P j - Y ^ j) + (X j - Y) * Y ^ j := by
      rw [hPj, pow_succ']; noncomm_ring
    rw [key]
    calc ‖X j * (P j - Y ^ j) + (X j - Y) * Y ^ j‖
        ≤ ‖X j‖ * ‖P j - Y ^ j‖ + ‖X j - Y‖ * ‖Y ^ j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c * (j * c ^ j * η) + η * c ^ j :=
          add_le_add (mul_le_mul hXc ih' (norm_nonneg _) hc0)
            (mul_le_mul hXY hYj (norm_nonneg _) hη)
      _ ≤ ((j + 1 : ℕ) : ℝ) * c ^ (j + 1) * η := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hη hcj0) (sub_nonneg.mpr hc)]

/-- `(1 + 2t)^l ≤ 3` when `l t ≤ 1/4`. -/
lemma one_add_two_mul_pow_le_three {t : ℝ} (ht : 0 ≤ t) {l : ℕ} (hl : (l : ℝ) * t ≤ 1 / 4) :
    (1 + 2 * t) ^ l ≤ 3 := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  calc (1 + 2 * t) ^ l ≤ Real.exp (2 * t) ^ l := pow_le_pow_left₀ (by linarith) h1 l
    _ = Real.exp (l * (2 * t)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- `⌊s/t⌋ t → s` as `t → 0⁺`. -/
lemma tendsto_floor_div_mul {t : ℕ → ℝ} (ht : ∀ r, 0 < t r)
    (ht0 : Tendsto t atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r => (⌊s / t r⌋₊ : ℝ) * t r) atTop (𝓝 s) := by
  have hup : ∀ r, (⌊s / t r⌋₊ : ℝ) * t r ≤ s := fun r => by
    have := Nat.floor_le (div_nonneg hs (ht r).le)
    calc (⌊s / t r⌋₊ : ℝ) * t r ≤ s / t r * t r := mul_le_mul_of_nonneg_right this (ht r).le
      _ = s := div_mul_cancel₀ s (ht r).ne'
  have hlo : ∀ r, s - t r ≤ (⌊s / t r⌋₊ : ℝ) * t r := fun r => by
    have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s / t r)) (ht r)
    rw [div_mul_cancel₀ s (ht r).ne'] at h1
    linarith
  have hlim : Tendsto (fun r => s - t r) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub ht0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlo hup

/-- `exp(tA) = id + tA + o(t)` along a sequence `t_r → 0⁺`, for `‖A‖ ≤ 1`. -/
lemma eventually_norm_exp_sub_le (A : R2 →L[ℝ] R2) (hA : ‖A‖ ≤ 1) {t : ℕ → ℝ}
    (ht : ∀ r, 0 < t r) (ht0 : Tendsto t atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ‖NormedSpace.exp (t r • A) - 1 - t r • A‖ ≤ δ * t r := by
  have h := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R2 →L[ℝ] R2)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h
  have h2 := h.def hδ
  have hT : Tendsto (fun r => t r • A) atTop (𝓝 0) := by
    simpa using ht0.smul_const A
  filter_upwards [hT.eventually h2] with r hr
  simp only [zero_add, NormedSpace.exp_zero, one_apply_eq_self] at hr
  calc _ ≤ δ * ‖t r • A‖ := hr
    _ ≤ δ * t r := by
      gcongr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht r)]
      exact mul_le_of_le_one_right (ht r).le hA


/-- **`lem:iter`.** If rescaled returns `G_r` satisfy `(G_r − id)/t_r → A` in `C¹` on the ball of
radius 4, then `⌊s/t_r⌋` iterates keep the unit ball inside the radius-4 ball and their
derivatives converge uniformly to `exp(sA)` there. -/
theorem iterate_returns (A : R2 →L[ℝ] R2) (hA : ‖A‖ ≤ 1) (G : ℕ → R2 → R2)
    (hGd : ∀ r, Differentiable ℝ (G r)) (t : ℕ → ℝ) (ht : ∀ r, 0 < t r)
    (ht0 : Filter.Tendsto t Filter.atTop (nhds 0))
    (hG : ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : R2) 4,
      ‖G r z - z - t r • A z‖ ≤ t r * ε ∧
      ‖fderiv ℝ (G r) z - ContinuousLinearMap.id ℝ R2 - t r • A‖ ≤ t r * ε)
    (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 1 / 4) :
    ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : R2) 1,
      (∀ j ≤ ⌊s / t r⌋₊, (G r)^[j] z ∈ Metric.closedBall (0 : R2) 4) ∧
      ‖fderiv ℝ ((G r)^[⌊s / t r⌋₊]) z - NormedSpace.exp (s • A)‖ ≤ ε := by
  let : NormedAlgebra ℚ (R2 →L[ℝ] R2) := NormedAlgebra.restrictScalars ℚ ℝ (R2 →L[ℝ] R2)
  intro ε hε
  set δ : ℝ := min 1 (ε / 3) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 3 := min_le_right _ _
  have hlim : Tendsto (fun r => NormedSpace.exp (((⌊s / t r⌋₊ : ℝ) * t r) • A)) atTop
      (𝓝 (NormedSpace.exp (s • A))) :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (s • A)).continuousAt).tendsto.comp
      ((tendsto_floor_div_mul ht ht0 hs0.le).smul_const A)
  have hlimev : ∀ᶠ r in atTop, ‖NormedSpace.exp (((⌊s / t r⌋₊ : ℝ) * t r) • A)
      - NormedSpace.exp (s • A)‖ ≤ δ := by
    filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ0] with r hr
    rw [← dist_eq_norm]; exact hr.le
  filter_upwards [hG δ hδ0, eventually_norm_exp_sub_le A hA ht ht0 hδ0, hlimev]
    with r hGr hexp hlr
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  set τ : ℝ := t r with hτ
  have hτ0 : 0 < τ := ht r
  set l : ℕ := ⌊s / τ⌋₊ with hl
  set g : R2 → R2 := G r with hg
  have hlτ : (l : ℝ) * τ ≤ s := by
    calc (l : ℝ) * τ ≤ s / τ * τ :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs0.le hτ0.le)) hτ0.le
      _ = s := div_mul_cancel₀ s hτ0.ne'
  set L : R2 →L[ℝ] R2 := ContinuousLinearMap.id ℝ R2 + τ • A with hL
  set c : ℝ := 1 + 2 * τ with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hLnorm : ‖L‖ ≤ 1 + τ := by
    calc ‖L‖ ≤ ‖ContinuousLinearMap.id ℝ R2‖ + ‖τ • A‖ := norm_add_le _ _
      _ ≤ 1 + τ := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
          exact mul_le_of_le_one_right hτ0.le hA
  have hLc : ‖L‖ ≤ c := by linarith
  have hjτ : ∀ j ≤ l, (j : ℝ) * τ ≤ 1 / 4 := fun j hj => by
    have : (j : ℝ) ≤ l := by exact_mod_cast hj
    nlinarith
  have hpowc : ∀ j ≤ l, c ^ j ≤ 3 := fun j hj =>
    one_add_two_mul_pow_le_three hτ0.le (hjτ j hj)
  -- Positions: the orbit stays in the radius-4 ball and shadows the linear orbit.
  have hpos : ∀ j ≤ l, g^[j] z ∈ Metric.closedBall (0 : R2) 4 ∧
      ‖g^[j] z - (L ^ j) z‖ ≤ j * c ^ j * (τ * δ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, by simp⟩
      rw [mem_closedBall_zero_iff]
      simp only [Function.iterate_zero, id_eq]
      linarith
    | succ j ih =>
      intro hj
      obtain ⟨hmem, herr⟩ := ih (by omega)
      have hcj0 : 0 ≤ c ^ j := pow_nonneg hc0 j
      have hstep : ‖g (g^[j] z) - L (g^[j] z)‖ ≤ τ * δ := by
        have h1 := (hGr _ hmem).1
        have e : g (g^[j] z) - L (g^[j] z) = G r (g^[j] z) - g^[j] z - t r • A (g^[j] z) := by
          simp only [hL, hg, hτ, add_apply, ContinuousLinearMap.id_apply,
            smul_apply]
          abel
        rw [e]; exact h1
      have herr' : ‖g^[j + 1] z - (L ^ (j + 1)) z‖ ≤ ((j + 1 : ℕ) : ℝ) * c ^ (j + 1) * (τ * δ) := by
        rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp]
        have e1 : g (g^[j] z) - L ((L ^ j) z)
            = (g (g^[j] z) - L (g^[j] z)) + L (g^[j] z - (L ^ j) z) := by
          rw [map_sub]; abel
        rw [e1]
        have h1 : 1 ≤ c ^ j * c := by rw [← pow_succ]; exact one_le_pow₀ hc1
        have hX : 0 ≤ τ * δ := (mul_pos hτ0 hδ0).le
        calc _ ≤ ‖g (g^[j] z) - L (g^[j] z)‖ + ‖L (g^[j] z - (L ^ j) z)‖ := norm_add_le _ _
          _ ≤ τ * δ + c * (j * c ^ j * (τ * δ)) := by
            gcongr
            exact (L.le_opNorm _).trans (mul_le_mul hLc herr (norm_nonneg _) hc0)
          _ ≤ _ := by
            push_cast
            rw [pow_succ]
            nlinarith [mul_nonneg hX (sub_nonneg.mpr h1)]
      refine ⟨?_, herr'⟩
      rw [mem_closedBall_zero_iff]
      have hLj : ‖(L ^ (j + 1)) z‖ ≤ c ^ (j + 1) := by
        calc ‖(L ^ (j + 1)) z‖ ≤ ‖L ^ (j + 1)‖ * ‖z‖ := (L ^ (j + 1)).le_opNorm z
          _ ≤ c ^ (j + 1) * 1 :=
            mul_le_mul ((norm_pow_le L _).trans (pow_le_pow_left₀ (norm_nonneg _) hLc _)) hz1
              (norm_nonneg _) (pow_nonneg hc0 _)
          _ = _ := mul_one _
      have hb1 := hpowc (j + 1) hj
      have hb2 := hjτ (j + 1) hj
      have hpc0 : 0 ≤ c ^ (j + 1) := pow_nonneg hc0 _
      calc ‖g^[j + 1] z‖ = ‖(L ^ (j + 1)) z + (g^[j + 1] z - (L ^ (j + 1)) z)‖ := by
            congr 1; abel
        _ ≤ ‖(L ^ (j + 1)) z‖ + ‖g^[j + 1] z - (L ^ (j + 1)) z‖ := norm_add_le _ _
        _ ≤ c ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * c ^ (j + 1) * (τ * δ) := add_le_add hLj herr'
        _ ≤ 4 := by
          have e : ((j + 1 : ℕ) : ℝ) * c ^ (j + 1) * (τ * δ)
              = (((j + 1 : ℕ) : ℝ) * τ) * c ^ (j + 1) * δ := by ring
          rw [e]
          have h3 : (((j + 1 : ℕ) : ℝ) * τ) * c ^ (j + 1) * δ ≤ (1 / 4) * 3 * 1 :=
            mul_le_mul (mul_le_mul hb2 hb1 hpc0 (by norm_num)) hδ1 hδ0.le (by norm_num)
          linarith
  refine ⟨fun j hj => (hpos j hj).1, ?_⟩
  -- Derivatives: telescoping the chain-rule product.
  have hD0 : fderiv ℝ (g^[0]) z = 1 := by
    rw [Function.iterate_zero, fderiv_id, ContinuousLinearMap.one_def]
  have hDstep : ∀ j, fderiv ℝ (g^[j + 1]) z = fderiv ℝ g (g^[j] z) * fderiv ℝ (g^[j]) z := by
    intro j
    rw [Function.iterate_succ', fderiv_comp z ((hGd r) _) ((hGd r).iterate j z)]
    rfl
  have hder := norm_prod_sub_pow_le (P := fun j => fderiv ℝ (g^[j]) z)
    (X := fun j => fderiv ℝ g (g^[j] z)) (Y := L) (c := c) (η := τ * δ) (N := l)
    hc1 (mul_pos hτ0 hδ0).le hLc hD0 (fun j hj => by
      have hmem := (hpos j hj.le).1
      have h2 := (hGr _ hmem).2
      have hXL : ‖fderiv ℝ g (g^[j] z) - L‖ ≤ τ * δ := by
        rw [hL, ← sub_sub]; exact h2
      refine ⟨hDstep j, ?_, hXL⟩
      calc ‖fderiv ℝ g (g^[j] z)‖ = ‖L + (fderiv ℝ g (g^[j] z) - L)‖ := by congr 1; abel
        _ ≤ ‖L‖ + ‖fderiv ℝ g (g^[j] z) - L‖ := norm_add_le _ _
        _ ≤ (1 + τ) + τ * δ := add_le_add hLnorm hXL
        _ ≤ c := by nlinarith [mul_le_mul_of_nonneg_left hδ1 hτ0.le]) l le_rfl
  have hexpL : ‖NormedSpace.exp (τ • A) - L‖ ≤ δ * τ := by
    rw [hL, ← ContinuousLinearMap.one_def, ← sub_sub]; exact hexp
  have hpw := norm_prod_sub_pow_le (P := fun j => L ^ j) (X := fun _ => L)
    (Y := NormedSpace.exp (τ • A)) (c := c) (η := δ * τ) (N := l)
    hc1 (mul_pos hδ0 hτ0).le (by
      calc ‖NormedSpace.exp (τ • A)‖ = ‖L + (NormedSpace.exp (τ • A) - L)‖ := by
            congr 1; abel
        _ ≤ ‖L‖ + ‖NormedSpace.exp (τ • A) - L‖ := norm_add_le _ _
        _ ≤ (1 + τ) + δ * τ := add_le_add hLnorm hexpL
        _ ≤ c := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hτ0.le])
    (pow_zero L) (fun j _ => ⟨pow_succ' L j, hLc, by rw [norm_sub_rev]; exact hexpL⟩) l le_rfl
  beta_reduce at hder hpw
  have hexpl : NormedSpace.exp (τ • A) ^ l = NormedSpace.exp (((l : ℝ) * τ) • A) := by
    rw [← NormedSpace.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  have hl3 := hpowc l le_rfl
  have hlτ' := hjτ l le_rfl
  calc ‖fderiv ℝ (g^[l]) z - NormedSpace.exp (s • A)‖
      = ‖(fderiv ℝ (g^[l]) z - L ^ l) + (L ^ l - NormedSpace.exp (τ • A) ^ l)
          + (NormedSpace.exp (((l : ℝ) * τ) • A) - NormedSpace.exp (s • A))‖ := by
        rw [hexpl]; congr 1; abel
    _ ≤ ‖fderiv ℝ (g^[l]) z - L ^ l‖ + ‖L ^ l - NormedSpace.exp (τ • A) ^ l‖
          + ‖NormedSpace.exp (((l : ℝ) * τ) • A) - NormedSpace.exp (s • A)‖ := norm_add₃_le
    _ ≤ l * c ^ l * (τ * δ) + l * c ^ l * (δ * τ) + δ := add_le_add (add_le_add hder hpw) hlr
    _ ≤ ε := by
        have e : (l : ℝ) * c ^ l * (τ * δ) = ((l : ℝ) * τ) * c ^ l * δ := by ring
        have e' : (l : ℝ) * c ^ l * (δ * τ) = ((l : ℝ) * τ) * c ^ l * δ := by ring
        rw [e, e']
        have h3 : ((l : ℝ) * τ) * c ^ l * δ ≤ (1 / 4) * 3 * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hlτ' hl3 (pow_nonneg hc0 _) (by norm_num)) hδ0.le
        linarith

end TorusEoA

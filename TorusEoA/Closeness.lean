import TorusEoA.FactorHypInst

/-!
# `C²` closeness of the perturbed maps to the base map

`T6_DESIGN.md`, §3 ("Closeness holds for every ω"). The perturbed generator is
`P ∘ h₀ = fwdLimCM … h₀`, where `P` is the infinite forward composition of the colour maps.
`C2Close` (`Basic.lean`) consists of three strict pointwise bounds.

## Main results

* `ConservativeMap.exists_C2_bound`: `sup ‖Dh₀‖` and `sup ‖D²h₀‖` are finite
  (from `LiftMap.exists_bound` and `ConservativeMap.exists_bound_fderiv_fderiv`).
* `c2Close_fwdLimCM`: **abstract closeness.** For `NearIdSeq k c ℓ` (with the hypotheses of
  `fwdLimCM`), if `∑' c ≤ σ`, `∑' ℓ ≤ σ`, `σ ≤ 1` and `σ (1 + 3M)² < δ`, where `M` bounds `‖Dh₀‖` and
  `‖D²h₀‖`, then `C2Close δ h₀ (fwdLimCM … h₀)`.
* `perturbCM U hS ω g h₀`: the concrete perturbed map, built from the colour maps of the factors
  `factorCM U ε κ i (ω i)` of generator `g`.
* `tsum_facC01_eq`, `tsum_facC2_eq`: the two sums are `ε · T₀₁(κ)` and `ε · T₂(κ)`.
* `exists_eps_c2Close`: **closeness for the concrete family.** For every `h₀`, `δ > 0` and
  `κ > 2` there is `ε₀ > 0` such that every `ε ∈ (0, ε₀]` satisfies `FactorSmallC U ε κ`, and
  `C2Close δ h₀ (perturbCM U hS ω g h₀)` holds for all `ω` and `g`.
-/

open Set Filter Topology

namespace TorusEoA

/-! ### Sup bounds for a conservative map -/

/-- `sup ‖Dh₀‖` and `sup ‖D²h₀‖` are finite. -/
theorem ConservativeMap.exists_C2_bound (h₀ : ConservativeMap) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ h₀.toFun x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ h₀.toFun) x‖ ≤ M := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₀.toLift.exists_bound
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₀.exists_bound_fderiv_fderiv
  exact ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun x =>
    ⟨(hC₁ x).trans (le_max_left _ _), (hC₂ x).trans (le_max_right _ _)⟩⟩

/-! ### Abstract closeness -/

section Abstract

open InfiniteComp

variable {k g : ℕ → R2 → R2} {c ℓ : ℕ → ℝ}

/-- **Abstract `C²` closeness** of `P ∘ h₀` to `h₀`. -/
theorem c2Close_fwdLimCM (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c)
    (hk : ∀ n, ContDiff ℝ 2 (k n)) (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1)
    (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (h₀ : ConservativeMap) {δ M σ : ℝ}
    (hM : 0 ≤ M)
    (hb : ∀ x, ‖fderiv ℝ h₀.toFun x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ h₀.toFun) x‖ ≤ M)
    (hc : ∑' n, c n ≤ σ) (hℓ : ∑' n, ℓ n ≤ σ) (hσ1 : σ ≤ 1) (hσδ : σ * (1 + 3 * M) ^ 2 < δ) :
    C2Close δ h₀ (h.fwdLimCM hI hk hdet hlat h₀) := by
  set S := ∑' n, c n with hS
  set L := ∑' n, ℓ n with hL
  have hS0 : 0 ≤ S := tsum_nonneg h.c_nonneg
  have hL0 : 0 ≤ L := tsum_nonneg h.ℓ_nonneg
  have hσ0 : 0 ≤ σ := hS0.trans hc
  have he : Real.exp S ≤ 3 :=
    (Real.exp_le_exp.2 (hc.trans hσ1)).trans Real.exp_one_lt_three.le
  have he0 : 0 ≤ Real.exp S := (Real.exp_pos S).le
  have hsq : 1 + 6 * M + 9 * M ^ 2 = (1 + 3 * M) ^ 2 := by ring
  have hσM : 0 ≤ σ * M := mul_nonneg hσ0 hM
  have hσM2 : 0 ≤ σ * M ^ 2 := mul_nonneg hσ0 (sq_nonneg M)
  refine ⟨fun x => ⟨⟨0, ?_⟩, ?_⟩, fun x => ?_⟩
  · -- values
    rw [lat_zero, sub_zero, norm_sub_rev]
    calc ‖(h.fwdLimCM hI hk hdet hlat h₀).toFun x - h₀.toFun x‖
        = ‖fwdLim k (h₀.toFun x) - h₀.toFun x‖ := rfl
      _ ≤ S := h.norm_fwdLim_sub_le _
      _ < δ := by nlinarith
  · -- first derivatives
    rw [norm_sub_rev]
    have h1 := h.norm_fderiv_fwdLim_comp_sub_le
      (h₀.contDiff_toFun.differentiable (by norm_num) x)
    calc ‖fderiv ℝ (h.fwdLimCM hI hk hdet hlat h₀).toFun x - fderiv ℝ h₀.toFun x‖
        = ‖fderiv ℝ (fwdLim k ∘ h₀.toFun) x - fderiv ℝ h₀.toFun x‖ := rfl
      _ ≤ Real.exp S * S * ‖fderiv ℝ h₀.toFun x‖ := h1
      _ ≤ 3 * σ * M := by
          gcongr
          · exact (hb x).1
      _ < δ := by nlinarith
  · -- second derivatives
    have h2 := h.norm_fderiv_fderiv_fwdLim_comp_sub_le hk h₀.contDiff_toFun x
    have hD1 := (hb x).1
    have hD2 := (hb x).2
    calc ‖fderiv ℝ (fderiv ℝ h₀.toFun) x -
          fderiv ℝ (fderiv ℝ (h.fwdLimCM hI hk hdet hlat h₀).toFun) x‖
        = ‖fderiv ℝ (fderiv ℝ (fwdLim k ∘ h₀.toFun)) x - fderiv ℝ (fderiv ℝ h₀.toFun) x‖ :=
          norm_sub_rev (E := R2 →L[ℝ] R2 →L[ℝ] R2) (fderiv ℝ (fderiv ℝ h₀.toFun) x)
            (fderiv ℝ (fderiv ℝ (fwdLim k ∘ h₀.toFun)) x)
      _ ≤ Real.exp S ^ 2 * L * ‖fderiv ℝ h₀.toFun x‖ ^ 2 +
          Real.exp S * S * ‖fderiv ℝ (fderiv ℝ h₀.toFun) x‖ := h2
      _ ≤ 3 ^ 2 * σ * M ^ 2 + 3 * σ * M := by
          gcongr
      _ < δ := by nlinarith

end Abstract

/-! ### The concrete perturbed map -/

variable (U : UnitFamily) {ε κ : ℝ}

/-- The perturbed map `P ∘ h₀`, where `P` is the infinite composition of the colour maps of the
factors `factorCM U ε κ i (ω i)` of generator `g`. -/
noncomputable def perturbCM (hS : FactorSmallC U ε κ) (ω : ParamSpace) (g : Bool)
    (h₀ : ConservativeMap) : ConservativeMap :=
  (nearIdSeq_factorCM U hS ω g).fwdLimCM (nearIdInv_factorCM U hS ω g)
    (fun n => (factorHyp_factorCM U hS ω).contDiff_colourMap g n)
    (fun n x => (factorHyp_factorCM U hS ω).abs_det_fderiv_colourMap g n x)
    (fun n x m => (factorHyp_factorCM U hS ω).colourMap_add_lat g n x m) h₀

theorem facC01_eq (ε κ : ℝ) (l : ℕ) :
    facC0 U ε κ l + facC1 U ε κ l = ε * (facC0 U 1 κ l + facC1 U 1 κ l) := by
  simp only [facC0, facC1, ampA, ampD]; ring

theorem facC2_eq_mul (ε κ : ℝ) (l : ℕ) : facC2 U ε κ l = ε * facC2 U 1 κ l := by
  simp only [facC2, ampD, ampA]; ring

theorem tsum_facC01_eq (ε κ : ℝ) :
    ∑' n, (facC0 U ε κ (Colours.slotLevel n) + facC1 U ε κ (Colours.slotLevel n)) =
      ε * ∑' n, (facC0 U 1 κ (Colours.slotLevel n) + facC1 U 1 κ (Colours.slotLevel n)) := by
  simp only [facC01_eq U ε κ]
  exact tsum_mul_left

theorem tsum_facC2_eq (ε κ : ℝ) :
    ∑' n, facC2 U ε κ (Colours.slotLevel n) = ε * ∑' n, facC2 U 1 κ (Colours.slotLevel n) := by
  simp only [facC2_eq_mul U ε κ]
  exact tsum_mul_left

/-- **`C²` closeness for the concrete family.** For every base map `h₀`, every `δ > 0` and every
`κ > 2`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` the smallness assumption `FactorSmallC U ε κ`
holds and every perturbed map `perturbCM U hS ω g h₀` is `δ`-close to `h₀` in `C²`. -/
theorem exists_eps_c2Close (h₀ : ConservativeMap) {δ : ℝ} (hδ : 0 < δ) (hκ : 2 < κ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → FactorSmallC U ε κ ∧
      ∀ (hS : FactorSmallC U ε κ) (ω : ParamSpace) (g : Bool),
        C2Close δ h₀ (perturbCM U hS ω g h₀) := by
  obtain ⟨M, hM0, hM⟩ := h₀.exists_C2_bound
  set T₀ := ∑' n, (facC0 U 1 κ (Colours.slotLevel n) + facC1 U 1 κ (Colours.slotLevel n))
  set T₂ := ∑' n, facC2 U 1 κ (Colours.slotLevel n)
  have hT₀ : 0 ≤ T₀ := tsum_nonneg fun n =>
    add_nonneg (facC0_nonneg zero_le_one _) (facC1_nonneg zero_le_one _)
  have hT₂ : 0 ≤ T₂ := tsum_nonneg fun n => facC2_nonneg zero_le_one _
  have hP : 0 < (1 + 3 * M) ^ 2 := by positivity
  set σ := min 1 (δ / (2 * (1 + 3 * M) ^ 2)) with hσ
  have hσ0 : 0 < σ := lt_min one_pos (div_pos hδ (by positivity))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσδ : σ * (1 + 3 * M) ^ 2 < δ := by
    have : σ ≤ δ / (2 * (1 + 3 * M) ^ 2) := min_le_right _ _
    calc σ * (1 + 3 * M) ^ 2 ≤ δ / (2 * (1 + 3 * M) ^ 2) * (1 + 3 * M) ^ 2 :=
          mul_le_mul_of_nonneg_right this hP.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hF : 0 < 4 * (factorC U + 1) := by linarith [(factorC_nonneg U)]
  refine ⟨min (1 / (4 * (factorC U + 1))) (σ / (T₀ + T₂ + 1)),
    lt_min (by positivity) (div_pos hσ0 (by linarith)), fun ε hε hε₀ => ?_⟩
  have hε1 : ε ≤ 1 / (4 * (factorC U + 1)) := hε₀.trans (min_le_left _ _)
  have hε2 : ε ≤ σ / (T₀ + T₂ + 1) := hε₀.trans (min_le_right _ _)
  have hεT : ε * (T₀ + T₂ + 1) ≤ σ := by rwa [le_div_iff₀ (by linarith)] at hε2
  have hsmall : FactorSmallC U ε κ := by
    refine ⟨hε, hκ, ?_⟩
    rw [le_div_iff₀ hF] at hε1
    nlinarith [(factorC_nonneg U)]
  refine ⟨hsmall, fun hS ω g => ?_⟩
  refine c2Close_fwdLimCM _ _ _ _ _ h₀ hM0 hM ?_ ?_ hσ1 hσδ
  · rw [tsum_facC01_eq]; nlinarith
  · rw [tsum_facC2_eq]; nlinarith

end TorusEoA

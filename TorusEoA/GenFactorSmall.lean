import TorusEoA.GenFactorDef

/-!
# Generating-function factors, part 3: smallness by compactness, and saturated parameters

## Main results

* `exists_eps`: there is `ε > 0` such that for `|d'| ≤ ε` and `‖θ'‖ ≤ 2`, `δ ≥ 1/2`, the
  perturbations `gPhi`, `gPsi` are `1/5`-small and their derivatives `1/2`-small. The proof is by
  compactness (`IsCompact.eventually_forall_of_forall_eventually`); all functions vanish at
  `d' = 0` and outside the sup-ball of radius `3.9`.
* `dG = ε/2` (the amplitude scale `d₀`) and the saturated parameter
  `satP (d, θ) = (dG sat(d/dG), sat ∘ θ)`, with `|satP.1| ≤ ε` and `‖satP.2‖ ≤ 2`.
* `nearId_Φ`, `nearId_Ψ`: the saturated families `gΦ = gPhi ∘ satP`, `gΨ = gPsi ∘ satP` are
  near-identity families (`NearId`).
-/

open Set Filter Topology
open scoped ContDiff NNReal

set_option linter.unusedSectionVars false

namespace TorusEoA

namespace GenFactor

theorem exists_small {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {F : ℝ × T → ℝ} (hF : Continuous F) (h0 : ∀ t ∈ K, F (0, t) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ d : ℝ, |d| ≤ ε → ∀ t ∈ K, |F (d, t)| < η := by
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t ∈ K, |F (d, t)| < η :=
    hK.eventually_forall_of_forall_eventually fun t ht =>
      (((hF.abs).continuousAt (x := (0, t))).eventually_lt continuousAt_const
        (by simpa [h0 t ht] using hη)).mono fun z hz => hz
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun d hd t ht => hball ?_ t ht⟩
  rw [Real.dist_eq, sub_zero]
  linarith

theorem exists_small' {F : (ℝ × FactorParam) × R2 → ℝ} (hF : Continuous F)
    (h0 : ∀ θ v, F ((0, θ), v) = 0) :
    ∃ ε > 0, ∀ p : ℝ × FactorParam, |p.1| ≤ ε → ‖p.2‖ ≤ 2 → ∀ v : R2, ‖v‖ ≤ 4 →
      |F (p, v)| < 1 / 5 := by
  obtain ⟨ε, hε, H⟩ := exists_small (T := FactorParam × R2)
    (K := Metric.closedBall (0 : FactorParam) 2 ×ˢ Metric.closedBall (0 : R2) 4)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (F := fun z => F ((z.1, z.2.1), z.2.2))
    (hF.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
    (fun t _ => h0 t.1 t.2) (by norm_num : (0 : ℝ) < 1 / 5)
  refine ⟨ε, hε, fun p hp hθ v hv => H p.1 hp (p.2, v) ⟨?_, ?_⟩⟩
  · simpa using hθ
  · simpa using hv

theorem gPhi_eq_zero_of {p : ℝ × FactorParam} {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    gPhi p v = 0 ∧ fderiv ℝ (gPhi p) v = 0 := by
  have h := gPhi_eventually_zero p hv
  refine ⟨h.self_of_nhds, ?_⟩
  rw [h.fderiv_eq]
  simp

theorem gPsi_eq_zero_of {p : ℝ × FactorParam} {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    gPsi p v = 0 ∧ fderiv ℝ (gPsi p) v = 0 := by
  have h := gPsi_eventually_zero p hv
  refine ⟨h.self_of_nhds, ?_⟩
  rw [h.fderiv_eq]
  simp

theorem continuous_param_fderiv_gPhi :
    Continuous fun z : (ℝ × FactorParam) × R2 => fderiv ℝ (gPhi z.1) z.2 :=
  (contDiff_param_fderiv contDiff_gPhi).continuous

theorem continuous_param_fderiv_gPsi :
    Continuous fun z : (ℝ × FactorParam) × R2 => fderiv ℝ (gPsi z.1) z.2 :=
  (contDiff_param_fderiv contDiff_gPsi).continuous

/-- **Smallness by compactness.** -/
theorem exists_eps : ∃ ε > 0, ∀ p : ℝ × FactorParam, |p.1| ≤ ε → ‖p.2‖ ≤ 2 →
    1 / 2 ≤ δc p ∧ ∀ v, ‖gPhi p v‖ ≤ 1 / 5 ∧ ‖gPsi p v‖ ≤ 1 / 5 ∧
      ‖fderiv ℝ (gPhi p) v‖ ≤ 1 / 2 ∧ ‖fderiv ℝ (gPsi p) v‖ ≤ 1 / 2 := by
  obtain ⟨ε1, h1, H1⟩ := exists_small' (F := fun z => δc z.1 - 1)
    (((contDiff_entry e1 1).continuous.comp continuous_fst).sub continuous_const)
    (fun θ v => by simp [δc, expOp_zero])
  obtain ⟨ε2, h2, H2⟩ := exists_small' (F := fun z => ‖gPhi z.1 z.2‖)
    contDiff_gPhi.continuous.norm (fun θ v => by simp [gPhi_zero])
  obtain ⟨ε3, h3, H3⟩ := exists_small' (F := fun z => ‖gPsi z.1 z.2‖)
    contDiff_gPsi.continuous.norm (fun θ v => by simp [gPsi_zero])
  obtain ⟨ε4, h4, H4⟩ := exists_small' (F := fun z => ‖fderiv ℝ (gPhi z.1) z.2‖)
    continuous_param_fderiv_gPhi.norm (fun θ v => by simp [fderiv_gPhi_zero])
  obtain ⟨ε5, h5, H5⟩ := exists_small' (F := fun z => ‖fderiv ℝ (gPsi z.1) z.2‖)
    continuous_param_fderiv_gPsi.norm (fun θ v => by simp [fderiv_gPsi_zero])
  refine ⟨min ε1 (min ε2 (min ε3 (min ε4 ε5))), by positivity, fun p hp hθ => ⟨?_, fun v => ?_⟩⟩
  · have := H1 p (hp.trans (min_le_left _ _)) hθ 0 (by simp)
    have := (abs_lt.1 this).1
    simp only at this
    linarith
  · have hp2 : |p.1| ≤ ε2 := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hp3 : |p.1| ≤ ε3 :=
      hp.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : |p.1| ≤ ε4 := hp.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hp5 : |p.1| ≤ ε5 := hp.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rcases le_or_gt ‖v‖ 4 with hv | hv
    · have a2 := H2 p hp2 hθ v hv
      have a3 := H3 p hp3 hθ v hv
      have a4 := H4 p hp4 hθ v hv
      have a5 := H5 p hp5 hθ v hv
      simp only [abs_norm] at a2 a3 a4 a5
      refine ⟨a2.le, a3.le, by linarith, by linarith⟩
    · have hv' : 39 / 10 ≤ ‖v‖ := by linarith
      obtain ⟨b1, b2⟩ := gPhi_eq_zero_of (p := p) hv'
      obtain ⟨b3, b4⟩ := gPsi_eq_zero_of (p := p) hv'
      simp [b1, b2, b3, b4]

/-- The constant `ε` of `exists_eps`. -/
noncomputable def epsG : ℝ := Classical.choose exists_eps

theorem epsG_pos : 0 < epsG := (Classical.choose_spec exists_eps).1

theorem epsG_spec {p : ℝ × FactorParam} (hp : |p.1| ≤ epsG) (hθ : ‖p.2‖ ≤ 2) :
    1 / 2 ≤ δc p ∧ ∀ v, ‖gPhi p v‖ ≤ 1 / 5 ∧ ‖gPsi p v‖ ≤ 1 / 5 ∧
      ‖fderiv ℝ (gPhi p) v‖ ≤ 1 / 2 ∧ ‖fderiv ℝ (gPsi p) v‖ ≤ 1 / 2 :=
  (Classical.choose_spec exists_eps).2 p hp hθ

/-- The amplitude scale `d₀`. -/
noncomputable def dG : ℝ := epsG / 2

theorem dG_pos : 0 < dG := half_pos epsG_pos

/-- The saturated parameter. -/
noncomputable def satP (p : ℝ × FactorParam) : ℝ × FactorParam :=
  (dG * sat (p.1 / dG), fun k => sat (p.2 k))

theorem contDiff_satP : ContDiff ℝ ∞ satP := by
  refine ContDiff.prodMk (contDiff_const.mul (contDiff_sat.comp (contDiff_fst.div_const _)))
    (contDiff_pi.2 fun k => contDiff_sat.comp ?_)
  exact (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 5 => ℝ) k).comp contDiff_snd

theorem abs_satP_fst (p : ℝ × FactorParam) : |(satP p).1| ≤ epsG := by
  simp only [satP, abs_mul, abs_of_pos dG_pos]
  have := abs_sat_le (p.1 / dG)
  have : dG * |sat (p.1 / dG)| ≤ dG * 2 := mul_le_mul_of_nonneg_left this dG_pos.le
  unfold dG at *
  linarith

theorem norm_satP_snd (p : ℝ × FactorParam) : ‖(satP p).2‖ ≤ 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => by
    simpa [satP, Real.norm_eq_abs] using abs_sat_le (p.2 k)

theorem satP_of_small {d : ℝ} {θ : FactorParam} (hd : |d| ≤ dG)
    (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) : satP (d, θ) = (d, θ) := by
  have h1 : |d / dG| ≤ 1 := by
    rw [abs_div, abs_of_pos dG_pos, div_le_one dG_pos]; exact hd
  simp only [satP, sat_of_abs_le h1, Prod.mk.injEq]
  refine ⟨by field_simp [dG_pos.ne'], funext fun k => sat_of_abs_le (abs_le.2 (hθ k))⟩

theorem satP_snd_zero (d : ℝ) : (satP (d, 0)).2 = 0 := by
  funext k; simp [satP, sat_zero]

theorem satP_fst_zero (θ : FactorParam) : (satP (0, θ)).1 = 0 := by
  simp [satP, sat_zero]

/-- The saturated perturbations. -/
noncomputable def gΦ (p : ℝ × FactorParam) (v : R2) : R2 := gPhi (satP p) v
noncomputable def gΨ (p : ℝ × FactorParam) (v : R2) : R2 := gPsi (satP p) v

theorem satP_spec (p : ℝ × FactorParam) :
    1 / 2 ≤ δc (satP p) ∧ ∀ v, ‖gPhi (satP p) v‖ ≤ 1 / 5 ∧ ‖gPsi (satP p) v‖ ≤ 1 / 5 ∧
      ‖fderiv ℝ (gPhi (satP p)) v‖ ≤ 1 / 2 ∧ ‖fderiv ℝ (gPsi (satP p)) v‖ ≤ 1 / 2 :=
  epsG_spec (abs_satP_fst p) (norm_satP_snd p)

theorem gΦ_eq (p : ℝ × FactorParam) : gΦ p = gPhi (satP p) := rfl
theorem gΨ_eq (p : ℝ × FactorParam) : gΨ p = gPsi (satP p) := rfl

theorem contDiff_gΦ : ContDiff ℝ ∞ fun q : (ℝ × FactorParam) × R2 => gΦ q.1 q.2 := by
  have h := contDiff_gPhi.comp ((contDiff_satP.comp contDiff_fst).prodMk contDiff_snd)
  simp only [gΦ_eq]
  exact h

theorem contDiff_gΨ : ContDiff ℝ ∞ fun q : (ℝ × FactorParam) × R2 => gΨ q.1 q.2 := by
  have h := contDiff_gPsi.comp ((contDiff_satP.comp contDiff_fst).prodMk contDiff_snd)
  simp only [gΨ_eq]
  exact h

theorem nearId_Φ : NearId gΦ :=
  ⟨contDiff_gΦ, fun p v => by rw [gΦ_eq]; exact ((satP_spec p).2 v).2.2.1⟩

theorem nearId_Ψ : NearId gΨ :=
  ⟨contDiff_gΨ, fun p v => by rw [gΨ_eq]; exact ((satP_spec p).2 v).2.2.2⟩

end GenFactor

end TorusEoA

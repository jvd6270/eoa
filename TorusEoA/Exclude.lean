import TorusEoA.ReturnsIterate
import TorusEoA.ExcludeAverage
import TorusEoA.ExcludeFinal
import TorusEoA.Disks
import TorusEoA.Criterion

/-!
# `prop:exclude`: a common lift rules out local returns

`ConservativePair.ae_not_returnsAt` (torus paper L1180–1311). If `ρ` is a probability on the
direction bundle invariant under both lifted generators, then for `ρ.fst`-almost every source
`q` the conclusion `ReturnsAt` of `prop:returns` fails at every lift of `q`.

The proof follows the paper:
* `lem:disks` (`ae_exists_doubling_radius`) gives radii with bounded growth;
* `lem:iter` (`returns_iterate_torus`) iterates the returns;
* (eq:equiv) (`condKernel_map_bundleMap`) holds for every signed word, since a common lift is
  invariant under all of them (`map_signedCM_of_commonLift`);
* the averaging step (`integral_comp_clmDir_eq`), with differentiation for all continuous tests
  (`ae_tendsto_mean_osc_all`), shows that `η_q` is invariant under `exp(s Aᵢ)`;
* this contradicts `false_of_integral_invariant_exp`.

`lem:iter` needs `‖A‖ ≤ 1`, so each `Aᵢ` is rescaled by `cᵢ = 1/max(1, ‖Aᵢ‖)` and each step
`t` by `1/cᵢ`.
-/

open MeasureTheory Filter Topology ProbabilityTheory

namespace TorusEoA

lemma ConservativeMap.abs_det_derT' (h : ConservativeMap) (q : Torus) :
    |(h.derT q).det| = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact h.abs_det x

namespace ConservativePair

variable (F : ConservativePair)

/-- **`prop:exclude`** (L1180). For a common lift `ρ`, the conclusion of `prop:returns` fails at
`ρ.fst`-almost every source. -/
theorem ae_not_returnsAt (ρ : Measure Bundle) [IsProbabilityMeasure ρ]
    (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ) :
    ∀ᵐ q ∂ρ.fst, ∀ x0 : R2, tproj x0 = q → ¬ F.ReturnsAt x0 := by
  classical
  set ν : Measure Torus := ρ.fst with hν
  set η := ρ.condKernel with hη
  have hρw : ∀ w, ρ.map (F.signedCM w).bundleMap = ρ := F.map_signedCM_of_commonLift ρ hρ
  filter_upwards [ae_exists_doubling_radius ν, ae_tendsto_mean_osc_all ν η] with q hq1 hq2
  intro x0 hx0 hret
  obtain ⟨T, A, h, n, t, hT, hAind, htr, ht, ht0, hconv⟩ := hret
  -- radii with bounded growth, eventually in the windows
  set P : ℕ → ℝ → Prop := fun r R =>
    R ∈ Set.Icc (Real.exp (-(7 / 2) * T r)) (Real.exp (-(5 / 2) * T r)) ∧
      (0 < ν (Metric.closedBall q (32 * R)) ∧
        ν (Metric.closedBall q (32 * R)) ≤ 32 ^ 12 * ν (Metric.closedBall q R)) with hP
  have hevP : ∀ᶠ r in atTop, ∃ R, P r R := by
    filter_upwards [hq1 T hT] with r hr
    obtain ⟨R, hR1, hR2⟩ := hr
    exact ⟨R, hR1, hR2⟩
  let R : ℕ → ℝ := fun r => if hr : ∃ R, P r R then hr.choose else 1
  have hRpos : ∀ r, 0 < R r := by
    intro r
    by_cases hr : ∃ R, P r R
    · simp only [R, hr, ↓reduceDIte]
      exact lt_of_lt_of_le (Real.exp_pos _) hr.choose_spec.1.1
    · simp only [R, hr, ↓reduceDIte]
      exact one_pos
  have hRP : ∀ᶠ r in atTop, P r (R r) := by
    filter_upwards [hevP] with r hr
    simp only [R, hr, ↓reduceDIte]
    exact hr.choose_spec
  have hRwin : ∀ᶠ r in atTop,
      R r ∈ Set.Icc (Real.exp (-(7 / 2) * T r)) (Real.exp (-(5 / 2) * T r)) :=
    hRP.mono fun r hr => hr.1
  obtain ⟨r0, hr0⟩ := eventually_atTop.mp hRP
  -- shifted radii, with the growth bound at every index
  let R' : ℕ → ℝ := fun r => R (r + r0)
  have hR'pos : ∀ r, 0 < R' r := fun r => hRpos _
  have hgrow : ∀ r, 0 < ν (Metric.closedBall q (32 * R' r)) ∧
      ν (Metric.closedBall q (32 * R' r)) ≤ 32 ^ 12 * ν (Metric.closedBall q (R' r)) :=
    fun r => (hr0 (r + r0) (Nat.le_add_left _ _)).2
  have hshift : Tendsto (fun r : ℕ => r + r0) atTop atTop := tendsto_add_atTop_nat r0
  have hR'0 : Tendsto R' atTop (𝓝 0) := by
    have hup : Tendsto (fun r => Real.exp (-(5 / 2) * T r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (by norm_num))
    have hR0 : Tendsto R atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun r => (hRpos r).le) (hRwin.mono fun r hr => hr.2)
    exact hR0.comp hshift
  have hdiff := hq2 R' hR'pos hR'0 hgrow
  -- rescaled basis
  set c : Fin 3 → ℝ := fun i => (max 1 ‖A i‖)⁻¹ with hc
  have hcpos : ∀ i, 0 < c i := fun i => inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  set A' : Fin 3 → (R2 →L[ℝ] R2) := fun i => c i • A i with hA'
  have hA'norm : ∀ i, ‖A' i‖ ≤ 1 := by
    intro i
    rw [hA', norm_smul, Real.norm_eq_abs, abs_of_pos (hcpos i), hc, inv_mul_le_iff₀
      (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
    exact le_max_right _ _
  -- invariance of `η_q` under each `exp(s A'ᵢ)`
  have hinv : ∀ i (s : ℝ), 0 < s → s ≤ 1 / 4 → ∀ φ : Dir → ℝ, Continuous φ →
      ∫ d, φ d ∂(η q) = ∫ d, φ (clmDir (NormedSpace.exp (s • A' i)) d) ∂(η q) := by
    intro i s hs0 hs φ hφ
    set w : ℕ → List (Bool × Bool) := fun r => h i (r + r0)
    set nn : ℕ → (Fin 2 → ℤ) := fun r => n i (r + r0)
    set t' : ℕ → ℝ := fun r => t i (r + r0) / c i
    have ht' : ∀ r, 0 < t' r := fun r => div_pos (ht _ _) (hcpos i)
    have ht'0 : Tendsto t' atTop (𝓝 0) := by
      have := ((ht0 i).comp hshift).div_const (c i)
      simpa [t'] using this
    have hG : ∀ ε > 0, ∀ᶠ r in atTop, ∀ z ∈ Metric.closedBall (0 : R2) 4,
        ‖F.returnMap x0 (w r) (nn r) (R' r) z - z - t' r • A' i z‖ ≤ t' r * ε ∧
        ‖fderiv ℝ (F.returnMap x0 (w r) (nn r) (R' r)) z - ContinuousLinearMap.id ℝ R2 -
          t' r • A' i‖ ≤ t' r * ε := by
      intro ε hε
      have hwin' : ∀ᶠ r in atTop, R r ∈ Set.Icc (Real.exp (-(7 / 2) * T r))
          (Real.exp (-(5 / 2) * T r)) := hRwin
      have := hshift.eventually (hconv R hwin' i (c i * ε) (mul_pos (hcpos i) hε))
      filter_upwards [this] with r hr z hz
      have hcne : c i ≠ 0 := (hcpos i).ne'
      have heq : t' r • A' i = t i (r + r0) • A i := by
        simp only [t', hA', smul_smul]
        congr 1
        field_simp
      have heqz : t' r • A' i z = t i (r + r0) • A i z := by
        have := congrArg (fun L : R2 →L[ℝ] R2 => L z) heq
        simpa using this
      have hte : t i (r + r0) * (c i * ε) = t' r * ε * (c i * c i) := by
        simp only [t']; field_simp
      obtain ⟨h1, h2⟩ := hr z hz
      refine ⟨?_, ?_⟩
      · rw [heqz]
        calc _ ≤ t i (r + r0) * (c i * ε) := h1
          _ ≤ t' r * ε := by
            simp only [t']
            rw [show t i (r + r0) * (c i * ε) = t i (r + r0) / c i * ε * (c i * c i) by
              field_simp]
            have hcc : c i * c i ≤ 1 := by
              have : c i ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
              nlinarith [hcpos i]
            have : 0 ≤ t i (r + r0) / c i * ε := (mul_pos (ht' r) hε).le
            nlinarith
      · rw [heq]
        calc _ ≤ t i (r + r0) * (c i * ε) := h2
          _ ≤ t' r * ε := by
            simp only [t']
            rw [show t i (r + r0) * (c i * ε) = t i (r + r0) / c i * ε * (c i * c i) by
              field_simp]
            have hcc : c i * c i ≤ 1 := by
              have : c i ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
              nlinarith [hcpos i]
            have : 0 ≤ t i (r + r0) / c i * ε := (mul_pos (ht' r) hε).le
            nlinarith
    have hiter := F.returns_iterate_torus x0 w nn (A' i) (hA'norm i) t' ht' ht'0 R' hR'pos hG
      s hs0 hs
    rw [hx0] at hiter
    set Θ : ℕ → ConservativeMap := fun r => F.signedCM (iterWord (w r) ⌊s / t' r⌋₊)
    have hΘin : ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall q (R' r),
        (Θ r).torusMap y ∈ Metric.closedBall q (4 * R' r) := by
      filter_upwards [hiter 1 one_pos] with r hr y hy
      exact (hr y hy).1
    have hΘd : ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall q (R' r),
        ‖(Θ r).derT y - NormedSpace.exp (s • A' i)‖ ≤ ε := by
      intro ε hε
      filter_upwards [hiter ε hε] with r hr y hy
      exact (hr y hy).2
    have hM : |(NormedSpace.exp (s • A' i)).det| = 1 := by
      have hlim : Tendsto (fun r => (Θ r).derT q) atTop (𝓝 (NormedSpace.exp (s • A' i))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hΘd (ε / 2) (half_pos hε))
        refine ⟨N, fun r hr => ?_⟩
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (hN r hr q (Metric.mem_closedBall_self (hR'pos r).le))
          (half_lt_self hε)
      have hdet := ((continuous_abs.comp ContinuousLinearMap.continuous_det).tendsto _).comp
        hlim
      have hconst : (fun r => |((Θ r).derT q).det|) = fun _ => (1 : ℝ) :=
        funext fun r => (Θ r).abs_det_derT' q
      have : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
          (𝓝 |(NormedSpace.exp (s • A' i)).det|) := by
        rw [← hconst]; exact hdet
      exact (tendsto_nhds_unique tendsto_const_nhds this).symm
    have hΘν : ∀ r, ν.map (Θ r).torusMap = ν := fun r =>
      ConservativeMap.map_torusMap_fst (Θ r) (hρw _)
    have hequiv : ∀ r, ∀ᵐ y ∂ν, η ((Θ r).torusMap y) = (η y).map ((Θ r).dirMap y) :=
      fun r => ConservativeMap.condKernel_map_bundleMap (Θ r) ρ (hρw _)
    exact integral_comp_clmDir_eq ν η q _ hM R' hR'pos hgrow Θ hΘν hΘin hΘd hequiv hdiff φ hφ
  -- the rescaled basis is still a basis of trace-zero maps
  have htr' : ∀ i, LinearMap.trace ℝ R2 (A' i : R2 →ₗ[ℝ] R2) = 0 := by
    intro i
    simp only [hA', ContinuousLinearMap.toLinearMap_smul, map_smul, htr i, smul_zero]
  have hA'ind : LinearIndependent ℝ A' := by
    have heq : A' = fun i => (Units.mk0 (c i) (hcpos i).ne') • A i := by
      funext i; simp [hA', Units.smul_def]
    rw [heq]
    exact hAind.units_smul _
  exact false_of_integral_invariant_exp (η q) A' htr' hA'ind hinv

/-- **No common lift from local returns.** If, for every common lift, the conclusion of
`prop:returns` holds at almost every source, then there is no common lift. This is how `b(F) > 0`
is obtained for the sampled pairs (L1176–1180). -/
theorem noCommonLift_of_returns
    (hret : ∀ ρ : Measure Bundle, IsProbabilityMeasure ρ →
      IsCommonLift F.1.bundleMap F.2.bundleMap ρ →
        ∀ᵐ q ∂ρ.fst, ∃ x0 : R2, tproj x0 = q ∧ F.ReturnsAt x0) :
    F.NoCommonLift := by
  intro ρ hρp hc
  have hfalse : ∀ᵐ q ∂ρ.fst, False := by
    filter_upwards [F.ae_not_returnsAt ρ hc, hret ρ hρp hc] with q h1 h2
    obtain ⟨x0, hx0, hr⟩ := h2
    exact h1 x0 hx0 hr
  rw [ae_iff] at hfalse
  have h1 : ρ.fst {q | ¬False} = 1 := by simp
  rw [h1] at hfalse
  exact one_ne_zero hfalse

end ConservativePair

end TorusEoA

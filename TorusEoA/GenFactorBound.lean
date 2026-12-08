import TorusEoA.GenFactorFamily

/-!
# Generating-function factors, part 5: `C^k` bounds linear in the amplitude

No quantitative inverse estimates: the map `(d, θ, v) ↦ K_{d,θ}(v) − v` is jointly `C^∞`
(`NearId.contDiff_inv`), vanishes at `d = 0` and near `‖v‖ ≥ 3.9`. So each `v`-derivative
`D^j_v (K − id)` is jointly `C^∞`, vanishes at `d = 0`, and the mean value theorem in `d`, with
the `d`-derivative bounded on a compact set, gives `‖D^j_v (K − id)‖ ≤ A_j |d|`.

## Main results

* `contDiff_param_iteratedFDeriv`: parametric iterated derivatives of a jointly `C^∞` map are
  jointly `C^∞`.
* `bound_of_joint`: the abstract linear bound.
* `genK_bound`: the bound for `genK` and `genKinv`, uniformly in `j ≤ k`.
-/

open Set Filter Topology
open scoped ContDiff NNReal

set_option linter.unusedSectionVars false

namespace TorusEoA

namespace GenFactor

namespace NearId

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {g : P → R2 → R2} (h : NearId g)
include h

theorem contDiff_fwd_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → P}
    {b : X → R2} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => nearFwd g (a x) (b x) :=
  (contDiff_snd.add h.smooth).comp (ha.prodMk hb)

theorem contDiff_inv_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → P}
    {b : X → R2} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => nearInv g (a x) (b x) :=
  h.contDiff_inv.comp (ha.prodMk hb)

end NearId

/-- Parametric iterated derivatives of a jointly `C^∞` map are jointly `C^∞`. -/
theorem contDiff_param_iteratedFDeriv {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q → R2 → R2} (hf : ContDiff ℝ ∞ fun z : Q × R2 => f z.1 z.2) (j : ℕ) :
    ContDiff ℝ ∞ fun z : Q × R2 => iteratedFDeriv ℝ j (f z.1) z.2 := by
  induction j with
  | zero =>
    have : (fun z : Q × R2 => iteratedFDeriv ℝ 0 (f z.1) z.2) =
        fun z => (continuousMultilinearCurryFin0 ℝ R2 R2).symm (f z.1 z.2) := by
      funext z
      rw [iteratedFDeriv_zero_eq_comp]
      rfl
    rw [this]
    exact (continuousMultilinearCurryFin0 ℝ R2 R2).symm.contDiff.comp hf
  | succ j ih =>
    have : (fun z : Q × R2 => iteratedFDeriv ℝ (j + 1) (f z.1) z.2) =
        fun z => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => R2) R2).symm
          (fderiv ℝ (iteratedFDeriv ℝ j (f z.1)) z.2) := by
      funext z
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    rw [this]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => R2) R2).symm.contDiff.comp
      (contDiff_param_fderiv (f := fun p v => iteratedFDeriv ℝ j (f p) v) ih)

/-- **The abstract linear bound.** -/
theorem bound_of_joint {f : ℝ × FactorParam → R2 → R2}
    (hf : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => f z.1 z.2)
    (h0 : ∀ θ v, f (0, θ) v = 0) (hsupp : ∀ p v, 39 / 10 < ‖v‖ → f p =ᶠ[𝓝 v] 0)
    (j : ℕ) (d₀ : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ d θ, (∀ i, θ i ∈ Icc (-1 : ℝ) 1) → |d| ≤ d₀ → ∀ x,
      ‖iteratedFDeriv ℝ j (f (d, θ)) x‖ ≤ A * |d| := by
  set I : (ℝ × FactorParam) × R2 → _ := fun z => iteratedFDeriv ℝ j (f z.1) z.2
  have hI : ContDiff ℝ ∞ I := contDiff_param_iteratedFDeriv hf j
  have hDI : Continuous (fderiv ℝ I) := hI.continuous_fderiv (by simp)
  set S : Set ((ℝ × FactorParam) × R2) :=
    (Icc (-d₀) d₀ ×ˢ Metric.closedBall (0 : FactorParam) 1) ×ˢ Metric.closedBall (0 : R2) 4
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fderiv ℝ I) hDI.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun d θ hθ hd x => ?_⟩
  rcases le_or_gt ‖x‖ 4 with hx | hx
  · have hθn : θ ∈ Metric.closedBall (0 : FactorParam) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
        rw [Real.norm_eq_abs]; exact abs_le.2 (hθ i)
    have hxn : x ∈ Metric.closedBall (0 : R2) 4 := by rwa [mem_closedBall_zero_iff]
    set φ : ℝ → _ := fun t => I ((t, θ), x)
    have hφ0 : φ 0 = 0 := by
      have : f (0, θ) = fun _ => 0 := funext (h0 θ)
      simp only [φ, I, this]
      simp
    have hderiv : ∀ t, HasDerivAt φ (fderiv ℝ I ((t, θ), x) (((1 : ℝ), (0 : FactorParam)),
        (0 : R2))) t := fun t => by
      have hc : HasDerivAt (fun t : ℝ => ((t, θ), x)) (((1 : ℝ), (0 : FactorParam)), (0 : R2)) t :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ)).prodMk (hasDerivAt_const t x)
      exact ((hI.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hc
    have hd0 : 0 ≤ d₀ := (abs_nonneg d).trans hd
    have hmvt := (convex_Icc (-d₀) d₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (fun t _ => (hderiv t).hasDerivWithinAt)
      (C := max B 0) (fun t ht => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hz : ((t, θ), x) ∈ S := ⟨⟨ht, hθn⟩, hxn⟩
        have hn : ‖(((1 : ℝ), (0 : FactorParam)), (0 : R2))‖ = 1 := by simp
        rw [hn, mul_one]
        exact (hB _ hz).trans (le_max_left _ _))
      (⟨by linarith, hd0⟩ : (0 : ℝ) ∈ Icc (-d₀) d₀) (abs_le.1 hd)
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt
  · have hev := hsupp (d, θ) x (by linarith)
    have hz : iteratedFDeriv ℝ j (f (d, θ)) x = iteratedFDeriv ℝ j (fun _ : R2 => (0 : R2)) x := by
      rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
      exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa using hev)
        (hev.self_of_nhds) j
    rw [hz]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) (abs_nonneg _)

/-! ### The bound for `genK` -/

theorem contDiff_genK_joint :
    ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => genK z.1.1 z.1.2 z.2 - z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => nearInv gΦ z.1 z.2 :=
    nearId_Φ.contDiff_inv_comp contDiff_fst contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 =>
      nearFwd gΨ z.1 (nearInv gΦ z.1 z.2) :=
    nearId_Ψ.contDiff_fwd_comp contDiff_fst h1
  exact h2.sub contDiff_snd

theorem contDiff_genKinv_joint :
    ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => genKinv z.1.1 z.1.2 z.2 - z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 => nearInv gΨ z.1 z.2 :=
    nearId_Ψ.contDiff_inv_comp contDiff_fst contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × FactorParam) × R2 =>
      nearFwd gΦ z.1 (nearInv gΨ z.1 z.2) :=
    nearId_Φ.contDiff_fwd_comp contDiff_fst h1
  exact h2.sub contDiff_snd

theorem satP_zero_eq (θ : FactorParam) : satP (0, θ) = (0, (satP (0, θ)).2) :=
  Prod.ext (satP_fst_zero θ) rfl

theorem genK_zero_amp (θ : FactorParam) (v : R2) : genK 0 θ v = v := by
  have hΦ : ∀ w, gΦ (0, θ) w = 0 := fun w => by rw [gΦ_eq, satP_zero_eq]; exact gPhi_zero _ w
  have hΨ : ∀ w, gΨ (0, θ) w = 0 := fun w => by rw [gΨ_eq, satP_zero_eq]; exact gPsi_zero _ w
  have h1 : nearInv gΦ (0, θ) v = v := (nearId_Φ.inv_eq_iff _ _ _).2 (by simp [nearFwd, hΦ])
  rw [genK, h1]
  simp [nearFwd, hΨ]

theorem genKinv_zero_amp (θ : FactorParam) (v : R2) : genKinv 0 θ v = v := by
  have := genKinv_genK 0 θ v
  rwa [genK_zero_amp] at this

theorem genK_eventually_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 < ‖v‖) :
    (fun y => genK d θ y - y) =ᶠ[𝓝 v] 0 := by
  have ho : IsOpen {u : R2 | 39 / 10 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds hv] with u hu
  simp [genK_eq_self d θ (le_of_lt hu)]

theorem genKinv_eventually_self (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 < ‖v‖) :
    (fun y => genKinv d θ y - y) =ᶠ[𝓝 v] 0 := by
  have ho : IsOpen {u : R2 | 39 / 10 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds hv] with u hu
  simp [genKinv_eq_self d θ (le_of_lt hu)]

theorem genK_bound_one (j : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ d θ, (∀ i, θ i ∈ Icc (-1 : ℝ) 1) → |d| ≤ dG → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => genK d θ y - y) x‖ ≤ A * |d| ∧
      ‖iteratedFDeriv ℝ j (fun y => genKinv d θ y - y) x‖ ≤ A * |d| := by
  obtain ⟨A1, hA1, H1⟩ := bound_of_joint (f := fun p y => genK p.1 p.2 y - y)
    contDiff_genK_joint (fun θ v => by simp [genK_zero_amp])
    (fun p v hv => genK_eventually_self p.1 p.2 hv) j dG
  obtain ⟨A2, hA2, H2⟩ := bound_of_joint (f := fun p y => genKinv p.1 p.2 y - y)
    contDiff_genKinv_joint (fun θ v => by simp [genKinv_zero_amp])
    (fun p v hv => genKinv_eventually_self p.1 p.2 hv) j dG
  refine ⟨max A1 A2, le_max_of_le_left hA1, fun d θ hθ hd x => ⟨?_, ?_⟩⟩
  · exact (H1 d θ hθ hd x).trans (by gcongr; exact le_max_left _ _)
  · exact (H2 d θ hθ hd x).trans (by gcongr; exact le_max_right _ _)

/-- **`C^k` bounds linear in the amplitude**, for the factor and its inverse. -/
theorem genK_bound (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ d θ, (∀ i, θ i ∈ Icc (-1 : ℝ) 1) → |d| ≤ dG → ∀ j, j ≤ k → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => genK d θ y - y) x‖ ≤ A * |d| ∧
      ‖iteratedFDeriv ℝ j (fun y => genKinv d θ y - y) x‖ ≤ A * |d| := by
  induction k with
  | zero =>
    obtain ⟨A, hA, H⟩ := genK_bound_one 0
    refine ⟨A, hA, fun d θ hθ hd j hj x => ?_⟩
    rw [Nat.le_zero.1 hj]
    exact H d θ hθ hd x
  | succ k ih =>
    obtain ⟨A, hA, H⟩ := ih
    obtain ⟨A', hA', H'⟩ := genK_bound_one (k + 1)
    refine ⟨max A A', le_max_of_le_left hA, fun d θ hθ hd j hj x => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj | hj
    · obtain ⟨a, b⟩ := H d θ hθ hd j (Nat.lt_succ_iff.1 hj) x
      exact ⟨a.trans (by gcongr; exact le_max_left _ _), b.trans (by gcongr; exact le_max_left _ _)⟩
    · subst hj
      obtain ⟨a, b⟩ := H' d θ hθ hd x
      exact ⟨a.trans (by gcongr; exact le_max_right _ _),
        b.trans (by gcongr; exact le_max_right _ _)⟩

end GenFactor

end TorusEoA

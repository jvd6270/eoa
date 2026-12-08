import TorusEoA.SchemeInstance
import TorusEoA.MotionBound

/-!
# Finite truncations of the random pair (`CR_DESIGN.md`, route step 2)

The random pair `D.pair ω` is the infinite product of colour maps composed after the base pair.
Its **truncations** keep only the first `N` colour maps:

* `Data.truncCM D μ g h₀ N : ConservativeMap`, with lift `fwd (D.colours μ g) N ∘ h₀` and inverse
  `h₀⁻¹ ∘ bwd (D.colourInvs μ g) N` (finite-stage lemmas `fwd_bwd`, `bwd_fwd`,
  `abs_det_fderiv_fwd`, `fwd_add_lat`, `contDiff_fwd`);
* `Data.truncPair D ω N : ConservativePair`, with the masks of `Data.pair`;
* `Data.contDiff_truncCM`: the truncation is of class `C^n` as soon as every factor (and its
  inverse) and `h₀` (and its inverse) are. This is a finite composition, so no limit is involved.

Main results:

* `Truncation.eventually_c1Close`, `Data.eventually_c1Close_truncPair`: **`C¹` convergence.** For
  every `δ > 0`, eventually in `N`, `C1Close δ (D.pair ω).1 (D.truncPair ω N).1` and the same for
  `.2`, by the uniform convergence of `fwd` and `D fwd` and a sup bound on `‖D h₀‖`.
* `Data.eventually_expanding_truncPair`, `Data.exists_expanding_truncPair`: if `D.pair ω` is
  expanding on average, so are the truncations for all large `N` (`openness`).
* `motionHyp_facData_of_smallC`: the `motion` and `partial_bound` hypotheses for the concrete
  construction at **every** `κ` with `FactorSmallC U ε κ` (`Final.lean` has `κ = 3`), and the
  scheme `facSchemeOf U hS hκ F₀ : FactorScheme` for every `κ ≥ 3`.
* `truncPair_expanding_ae`, `exists_eps_truncPair_expanding_ae`: assuming Kingman (E2), for every
  unit-scale family `U`, every `κ ≥ 3`, every base pair and every small `ε > 0`, `paramLaw`-a.e. `ω` has an
  expanding truncation `(facData U hS F₀).truncPair ω N`.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace TorusEoA

namespace Truncation

open InfiniteComp

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite forward products of `C^n` maps are `C^n`. -/
lemma contDiff_fwd_of {n : WithTop ℕ∞} {k : ℕ → E → E} (hk : ∀ m, ContDiff ℝ n (k m)) (N : ℕ) :
    ContDiff ℝ n (fwd k N) := by
  induction N with
  | zero => exact contDiff_id
  | succ N ih => exact (hk N).comp ih

/-- Finite backward products of `C^n` maps are `C^n`. -/
lemma contDiff_bwd {n : WithTop ℕ∞} {G : ℕ → E → E} (hG : ∀ m, ContDiff ℝ n (G m)) (N : ℕ) :
    ContDiff ℝ n (bwd G N) := by
  induction N with
  | zero => exact contDiff_id
  | succ N ih => exact ih.comp (hG N)

end Generic

/-- Lattice equivariance of a finite backward product, from that of the forward product. -/
lemma bwd_add_lat {k G : ℕ → R2 → R2} (hgk : ∀ n x, G n (k n x) = x)
    (hkg : ∀ n y, k n (G n y) = y) (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (N : ℕ)
    (y : R2) (m : Fin 2 → ℤ) : bwd G N (y + lat m) = bwd G N y + lat m := by
  conv_lhs => rw [← fwd_bwd hkg N y, ← NearIdSeq.fwd_add_lat hlat]
  exact bwd_fwd hgk N _

/-- **`C¹` convergence of truncations.** If `P = fwdLim k ∘ h₀` and `Q N = fwd k N ∘ h₀`, then for
every `δ > 0`, eventually `C1Close δ P (Q N)`. -/
theorem eventually_c1Close {k : ℕ → R2 → R2} {c ℓ : ℕ → ℝ} (h : NearIdSeq k c ℓ)
    (h₀ P : ConservativeMap) (Q : ℕ → ConservativeMap) (hP : P.toFun = fwdLim k ∘ h₀.toFun)
    (hQ : ∀ N, (Q N).toFun = fwd k N ∘ h₀.toFun) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, C1Close δ P (Q N) := by
  obtain ⟨M, hM0, hM⟩ := h₀.exists_C2_bound
  have hM1 : 0 < M + 1 := by linarith
  have hδ' : 0 < δ / (M + 1) := div_pos hδ hM1
  filter_upwards [Metric.tendstoUniformly_iff.1 h.tendstoUniformly_fwd δ hδ,
    Metric.tendstoUniformly_iff.1 h.tendstoUniformly_fderiv_fwd _ hδ'] with N hN1 hN2 x
  have hd : DifferentiableAt ℝ h₀.toFun x := h₀.contDiff_toFun.differentiable (by norm_num) x
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [hP, hQ, lat_zero, sub_zero, ← dist_eq_norm]
    exact hN1 _
  · rw [hP, hQ, fderiv_comp x (h.differentiable_fwdLim _) hd,
      fderiv_comp x (h.differentiable_fwd N _) hd, ← ContinuousLinearMap.sub_comp,
      h.fderiv_fwdLim]
    have h2 : ‖fwdLimDeriv k (h₀.toFun x) - fderiv ℝ (fwd k N) (h₀.toFun x)‖ < δ / (M + 1) := by
      rw [← dist_eq_norm]
      exact hN2 _
    calc _ ≤ ‖fwdLimDeriv k (h₀.toFun x) - fderiv ℝ (fwd k N) (h₀.toFun x)‖ *
          ‖fderiv ℝ h₀.toFun x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ / (M + 1) * M := mul_le_mul h2.le (hM x).1 (norm_nonneg _) hδ'.le
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]
          nlinarith

end Truncation

namespace Construction

namespace Data

open InfiniteComp Colours

variable (D : Data)

/-- The inverse colour maps of generator `g` at `μ`. -/
def colourInvs (μ : ParamSpace) (g : Bool) : ℕ → R2 → R2 :=
  colourInv (fun i => (D.fac i (μ i)).invFun) g

lemma colourInvs_colours (μ : ParamSpace) (g : Bool) (n : ℕ) (x : R2) :
    D.colourInvs μ g n (D.colours μ g n x) = x :=
  (D.hF μ).colourInv_colourMap g n x

lemma colours_colourInvs (μ : ParamSpace) (g : Bool) (n : ℕ) (y : R2) :
    D.colours μ g n (D.colourInvs μ g n y) = y :=
  (D.hF μ).colourMap_colourInv g n y

lemma colours_add_lat (μ : ParamSpace) (g : Bool) (n : ℕ) (x : R2) (m : Fin 2 → ℤ) :
    D.colours μ g n (x + lat m) = D.colours μ g n x + lat m :=
  (D.hF μ).colourMap_add_lat g n x m

lemma contDiff_colours {n : WithTop ℕ∞} (μ : ParamSpace) (g : Bool)
    (hfac : ∀ i, ContDiff ℝ n (D.fac i (μ i)).toFun) (m : ℕ) :
    ContDiff ℝ n (D.colours μ g m) :=
  contDiff_compList (D.K μ) _ fun i _ => hfac i

lemma contDiff_colourInvs {n : WithTop ℕ∞} (μ : ParamSpace) (g : Bool)
    (hfac : ∀ i, ContDiff ℝ n (D.fac i (μ i)).invFun) (m : ℕ) :
    ContDiff ℝ n (D.colourInvs μ g m) :=
  contDiff_compList (fun i => (D.fac i (μ i)).invFun) _ fun i _ => hfac i

/-- **The truncation** `P_N ∘ h₀`: the first `N` colour maps of generator `g` at `μ`, composed
after `h₀`, with inverse `h₀⁻¹ ∘ P_N⁻¹`. -/
def truncCM (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap) (N : ℕ) : ConservativeMap where
  toFun := fwd (D.colours μ g) N ∘ h₀.toFun
  invFun := h₀.invFun ∘ bwd (D.colourInvs μ g) N
  contDiff_toFun :=
    (NearIdSeq.contDiff_fwd ((D.hF μ).contDiff_colourMap g) N).comp h₀.contDiff_toFun
  contDiff_invFun := h₀.contDiff_invFun.comp
    (Truncation.contDiff_bwd (D.contDiff_colourInvs μ g fun i => (D.fac i (μ i)).contDiff_invFun) N)
  left_inv x := by
    simp only [Function.comp_apply, bwd_fwd (D.colourInvs_colours μ g), h₀.left_inv]
  right_inv y := by
    simp only [Function.comp_apply, h₀.right_inv, fwd_bwd (D.colours_colourInvs μ g)]
  A := h₀.A
  B := h₀.B
  toFun_add_lat x n := by
    simp only [Function.comp_apply, h₀.toFun_add_lat, NearIdSeq.fwd_add_lat (D.colours_add_lat μ g)]
  invFun_add_lat y n := by
    simp only [Function.comp_apply, Truncation.bwd_add_lat (D.colourInvs_colours μ g)
      (D.colours_colourInvs μ g) (D.colours_add_lat μ g), h₀.invFun_add_lat]
  abs_det x := by
    have hP : DifferentiableAt ℝ (fwd (D.colours μ g) N) (h₀.toFun x) :=
      (D.nearIdSeq μ g).differentiable_fwd N _
    have hf : DifferentiableAt ℝ h₀.toFun x := (h₀.contDiff_toFun.differentiable (by norm_num)) _
    rw [fderiv_comp x hP hf]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have h1 := (D.nearIdSeq μ g).abs_det_fderiv_fwd ((D.hF μ).abs_det_fderiv_colourMap g) N
      (h₀.toFun x)
    have h2 := h₀.abs_det x
    simp only [ContinuousLinearMap.det] at h1 h2
    rw [h1, h2, one_mul]

@[simp] lemma truncCM_toFun (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap) (N : ℕ) :
    (D.truncCM μ g h₀ N).toFun = fwd (D.colours μ g) N ∘ h₀.toFun := rfl

@[simp] lemma truncCM_invFun (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap) (N : ℕ) :
    (D.truncCM μ g h₀ N).invFun = h₀.invFun ∘ bwd (D.colourInvs μ g) N := rfl

/-- **The truncated pair**, with the masks of `Data.pair`. -/
def truncPair (ω : ParamSpace) (N : ℕ) : ConservativePair :=
  (D.truncCM (genMask true ω) true D.F₀.1 N, D.truncCM (genMask false ω) false D.F₀.2 N)

/-- **Regularity of the truncations**: if every factor and its inverse are `C^n`, and so are `h₀`
and its inverse, then so are the truncation and its inverse (a finite composition). -/
theorem contDiff_truncCM {n : WithTop ℕ∞} (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap)
    (N : ℕ) (hfac : ∀ i θ, ContDiff ℝ n (D.fac i θ).toFun ∧ ContDiff ℝ n (D.fac i θ).invFun)
    (hh₀ : ContDiff ℝ n h₀.toFun ∧ ContDiff ℝ n h₀.invFun) :
    ContDiff ℝ n (D.truncCM μ g h₀ N).toFun ∧ ContDiff ℝ n (D.truncCM μ g h₀ N).invFun :=
  ⟨(Truncation.contDiff_fwd_of (D.contDiff_colours μ g fun i => (hfac i (μ i)).1) N).comp hh₀.1,
    hh₀.2.comp (Truncation.contDiff_bwd (D.contDiff_colourInvs μ g fun i => (hfac i (μ i)).2) N)⟩

/-! ### `C¹` convergence and expanding truncations -/

/-- The truncations of `D.prod μ g h₀` converge to it in `C¹`. -/
theorem eventually_c1Close_truncCM (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ N in atTop, C1Close δ (D.prod μ g h₀) (D.truncCM μ g h₀ N) :=
  Truncation.eventually_c1Close (D.nearIdSeq μ g) h₀ _ _ rfl (fun _ => rfl) hδ

/-- **`C¹` convergence of the truncated pairs.** -/
theorem eventually_c1Close_truncPair (ω : ParamSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, C1Close δ (D.pair ω).1 (D.truncPair ω N).1 ∧
      C1Close δ (D.pair ω).2 (D.truncPair ω N).2 :=
  (D.eventually_c1Close_truncCM _ _ _ hδ).and (D.eventually_c1Close_truncCM _ _ _ hδ)

/-- **Expanding truncations**: if the pair is expanding on average, so are all its truncations
of large order (`openness`). -/
theorem eventually_expanding_truncPair (ω : ParamSpace) (hω : ExpandingOnAverage (D.pair ω)) :
    ∀ᶠ N in atTop, ExpandingOnAverage (D.truncPair ω N) := by
  obtain ⟨δ, hδ, h⟩ := openness _ hω
  filter_upwards [D.eventually_c1Close_truncPair ω hδ] with N hN
  exact h _ hN.1 hN.2

theorem exists_expanding_truncPair (ω : ParamSpace) (hω : ExpandingOnAverage (D.pair ω)) :
    ∃ N, ExpandingOnAverage (D.truncPair ω N) :=
  (D.eventually_expanding_truncPair ω hω).exists

end Data

end Construction

/-! ### The motion hypotheses and the scheme at every `κ` -/

open Construction

/-- The `motion` and `partial_bound` fields hold for the concrete construction at every `κ` with
`FactorSmallC U ε κ` (which gives `2 < κ`; `MotionBound.motion` only needs `1 ≤ κ`). -/
theorem motionHyp_facData_of_smallC (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ)
    (F₀ : ConservativePair) : MotionHyp (facData U hS F₀) ε κ :=
  ⟨⟨512 * factorC U, fun g S hS' ω x k hk =>
      (facData U hS F₀).motion hS.ε_pos.le (by linarith [hS.two_lt_κ]) (factorC_nonneg U)
        (fun _ => le_rfl) le_rfl g S hS' ω x k hk⟩,
    ⟨(facData U hS F₀).schemeL, fun g S hS' ω k hk q u =>
      (facData U hS F₀).partial_bound g S hS' ω k hk q u⟩⟩

/-- **The `FactorScheme` at any `κ ≥ 3`**, on the concrete construction with base pair `F₀`. -/
def facSchemeOf (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ) (hκ : 3 ≤ κ)
    (F₀ : ConservativePair) : FactorScheme :=
  facScheme U hS hκ F₀ (motionHyp_facData_of_smallC U hS F₀)

lemma facSchemeOf_pair (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ) (hκ : 3 ≤ κ)
    (F₀ : ConservativePair) : (facSchemeOf U hS hκ F₀).pair = (facData U hS F₀).pair := rfl

/-- **Almost every random pair has an expanding truncation**, for every `κ ≥ 3` and every
`FactorSmallC U ε κ`, assuming Kingman (E2). -/
theorem truncPair_expanding_ae (hK : KingmanStatement) (U : UnitFamily) {ε κ : ℝ}
    (hS : FactorSmallC U ε κ) (hκ : 3 ≤ κ) (F₀ : ConservativePair) :
    ∀ᵐ ω ∂paramLaw, ∃ N, ExpandingOnAverage ((facData U hS F₀).truncPair ω N) := by
  filter_upwards [(facSchemeOf U hS hκ F₀).expanding_ae hK] with ω hω
  exact (facData U hS F₀).exists_expanding_truncPair ω hω

/-- `FactorSmallC U ε κ` holds for every `κ > 2` and every small `ε > 0`. -/
theorem exists_eps_factorSmallC (U : UnitFamily) {κ : ℝ} (hκ : 2 < κ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → FactorSmallC U ε κ := by
  have hC := (factorC_nonneg U)
  refine ⟨1 / (4 * (factorC U + 1)), by positivity, fun ε hε hε₀ => ⟨hε, hκ, ?_⟩⟩
  have h1 : factorC U * ε ≤ factorC U * (1 / (4 * (factorC U + 1))) :=
    mul_le_mul_of_nonneg_left hε₀ hC
  have h2 : factorC U * (1 / (4 * (factorC U + 1))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **Expanding truncations for small `ε`**: for every `κ ≥ 3` and every base pair `F₀`, every
small `ε > 0` satisfies `FactorSmallC U ε κ`, and `paramLaw`-a.e. `ω` has an expanding truncation,
assuming Kingman (E2). -/
theorem exists_eps_truncPair_expanding_ae (hK : KingmanStatement) (U : UnitFamily) {κ : ℝ}
    (hκ : 3 ≤ κ) (F₀ : ConservativePair) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → FactorSmallC U ε κ ∧ ∀ hS : FactorSmallC U ε κ,
      ∀ᵐ ω ∂paramLaw, ∃ N, ExpandingOnAverage ((facData U hS F₀).truncPair ω N) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_eps_factorSmallC U (by linarith : (2 : ℝ) < κ)
  exact ⟨ε₀, hε₀, fun ε hε hle =>
    ⟨h ε hε hle, fun hS => truncPair_expanding_ae hK U hS hκ F₀⟩⟩

end TorusEoA

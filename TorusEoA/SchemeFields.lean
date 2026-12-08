import TorusEoA.Construction
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Fields of `FactorScheme` for the construction: countability, measurability, uniform bounds

`T6_DESIGN.md`, §1.2 (rows `L`, `hL`, `bound`, `deriv_lip`, `measurable_*`). For the abstract
construction `D : Construction.Data` (`Construction.lean`) and its pair `D.pair`:

* `instance : Countable FactorIndex` (injection into `Bool × ℕ × ℕ × ℕ`), so that the product
  σ-algebra on `ParamSpace = FactorIndex → FactorParam` is the Borel σ-algebra of the product
  topology (`Pi.borelSpace`).
* **Measurability** (`Data.measurable_toFun`, `Data.measurable_derT`, `Data.measurable_inv_toFun`,
  `Data.measurable_inv_derT`), under the single extra hypothesis that every factor is jointly
  continuous in `(θ, x)` (`FacContinuous`, the shape of `continuous_factorCM`). The generators
  are jointly continuous in `(ω, x)` (`continuous_sel_toFun`, `continuous_sel_invFun`, from
  `continuous_fwdLim_param` and `continuous_bwdLim_param`); the derivatives are then measurable
  by `measurable_fderiv_with_param`. The continuity of the inverse factors is not assumed.
* **Uniform bounds** (`Data.schemeL`, `Data.two_le_schemeL`, `Data.bound`, `Data.deriv_lip`),
  with no extra hypothesis: with `A = exp (∑' c)`, `Λ = ∑' ℓ` (sums over slots, independent of
  `ω` and `g`) and `M` a `C²` bound of the base maps,
  `‖D (P ∘ h₀)‖ ≤ A M`, `‖D (P ∘ h₀)⁻¹‖ ≤ 2 A M` (adjugate bound) and `D (P ∘ h₀)` is
  `(A² Λ M² + A M)`-Lipschitz (Lipschitz chain rule), for the lift distance and hence for the
  torus distance (`ConservativeMap.lip_derT_of_lift`).
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace TorusEoA

/-! ### Countability of the factor indices -/

/-- The coordinates of a factor index. -/
def FactorIndex.coordTuple (i : FactorIndex) : Bool × ℕ × ℕ × ℕ :=
  (i.gen, i.l, (i.c.1 : ℕ), (i.c.2 : ℕ))

lemma FactorIndex.coordTuple_injective : Function.Injective FactorIndex.coordTuple := by
  intro i j h
  simp only [FactorIndex.coordTuple, Prod.mk.injEq] at h
  exact Colours.FactorIndex.ext_coords h.1 h.2.1 h.2.2.1 h.2.2.2

instance : Countable FactorIndex := FactorIndex.coordTuple_injective.countable

/-- The σ-algebra on `ParamSpace` (the product σ-algebra, used by `paramLaw` and by the
measurability fields of `FactorScheme`) is the Borel σ-algebra of the product topology. -/
example : BorelSpace ParamSpace := inferInstance

/-! ### Torus bounds from lift bounds, for a conservative map -/

namespace ConservativeMap

variable (h : ConservativeMap)

lemma norm_derT_le_of_bound {A : ℝ} (hA : ∀ x, ‖fderiv ℝ h.toFun x‖ ≤ A) (q : Torus) :
    ‖h.derT q‖ ≤ A := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact hA x

/-- Adjugate bound: `‖D h⁻¹‖ ≤ 2 sup ‖D h‖`. -/
lemma norm_inv_derT_le_of_bound {A : ℝ} (hA : ∀ x, ‖fderiv ℝ h.toFun x‖ ≤ A) (q : Torus) :
    ‖h.inv.derT q‖ ≤ 2 * A := by
  induction q using QuotientAddGroup.induction_on with
  | H y =>
    show ‖fderiv ℝ h.invFun y‖ ≤ 2 * A
    have hh : Differentiable ℝ h.toFun := h.contDiff_toFun.differentiable (by norm_num)
    have hg : Differentiable ℝ h.invFun := h.contDiff_invFun.differentiable (by norm_num)
    exact (norm_fderiv_inv_le_two_mul hh hg h.right_inv h.abs_det y).trans (by linarith [hA (h.invFun y)])

/-- A Lipschitz bound on the derivative of the lift, for the lift distance, is a Lipschitz bound
on `derT` for the torus distance (periodicity of `D h` and a representative at minimal
distance, `exists_rep_dist_eq`). -/
lemma lip_derT_of_lift {K : ℝ}
    (hK : ∀ x y : R2, ‖fderiv ℝ h.toFun x - fderiv ℝ h.toFun y‖ ≤ K * dist x y) (q q' : Torus) :
    ‖h.derT q - h.derT q'‖ ≤ K * dist q q' := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
  induction q' using QuotientAddGroup.induction_on with
  | H x' =>
    obtain ⟨n, hn⟩ := exists_rep_dist_eq x x'
    show ‖fderiv ℝ h.toFun x - fderiv ℝ h.toFun x'‖ ≤ K * dist (tproj x) (tproj x')
    have hp : fderiv ℝ h.toFun (x' + lat n) = fderiv ℝ h.toFun x' := h.toLift.fderiv_add_lat x' n
    rw [← hn, ← hp]
    exact hK x (x' + lat n)

end ConservativeMap

namespace Construction

open InfiniteComp Colours

/-- **Joint continuity of the factors** in `(θ, x)` (the shape of `continuous_factorCM`,
`FactorBounds.lean`). The only extra hypothesis of this file. -/
def Data.FacContinuous (D : Data) : Prop :=
  ∀ i, Continuous fun q : FactorParam × R2 => (D.fac i q.1).toFun q.2

/-- The masks are continuous in the parameters. -/
lemma continuous_mask (keep : FactorIndex → Prop) [DecidablePred keep] :
    Continuous (mask keep) := by
  refine continuous_pi fun i => ?_
  by_cases hi : keep i
  · simp only [mask, hi, ite_true]
    exact continuous_apply i
  · simp only [mask, hi, ite_false]
    exact continuous_const

lemma continuous_genMask (g : Bool) : Continuous (genMask g) :=
  continuous_mask _

namespace Data

variable (D : Data)

/-! ### Joint continuity of the generators in `(ω, x)` -/

lemma continuous_K_param (hc : D.FacContinuous) (i : FactorIndex) :
    Continuous fun p : ParamSpace × R2 => D.K p.1 i p.2 := by
  have h := (hc i).comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd :
    Continuous fun p : ParamSpace × R2 => (p.1 i, p.2))
  simp only [Function.comp_def] at h
  exact h

lemma continuous_compList_param (hc : D.FacContinuous) (l : List FactorIndex) :
    Continuous fun p : ParamSpace × R2 => compList (l.map (D.K p.1)) p.2 := by
  induction l with
  | nil => exact continuous_snd
  | cons i l ih =>
    simp only [List.map_cons, compList_cons, Function.comp_apply]
    exact ih.comp (continuous_fst.prodMk (D.continuous_K_param hc i))

lemma continuous_colours_param (hc : D.FacContinuous) (g : Bool) (n : ℕ) :
    Continuous fun p : ParamSpace × R2 => D.colours p.1 g n p.2 :=
  D.continuous_compList_param hc (slotList g n)

lemma prod_invFun (ω : ParamSpace) (g : Bool) (h₀ : ConservativeMap) :
    (D.prod ω g h₀).invFun =
      h₀.invFun ∘ bwdLim (colourInv (fun i => (D.fac i (ω i)).invFun) g) := rfl

/-- The generator `g` is jointly continuous in `(ω, x)`. -/
theorem continuous_sel_toFun (hc : D.FacContinuous) (g : Bool) :
    Continuous fun p : ParamSpace × R2 => ((D.pair p.1).sel g).toFun p.2 := by
  simp only [pair_sel, prod_toFun, Function.comp_apply]
  have h1 : Continuous fun p : ParamSpace × R2 => fwdLim (D.colours p.1 g) p.2 :=
    NearIdSeq.continuous_fwdLim_param (fun ω => D.nearIdSeq ω g) (D.continuous_colours_param hc g)
  have h2 : Continuous fun p : ParamSpace × R2 => (genMask g p.1, (D.F₀.sel g).toFun p.2) :=
    ((continuous_genMask g).comp continuous_fst).prodMk
      ((D.F₀.sel g).contDiff_toFun.continuous.comp continuous_snd)
  -- `exact h1.comp h2` times out (the unifier unfolds `fwdLim` before `Function.comp`).
  have h3 := h1.comp h2
  simp only [Function.comp_def] at h3
  exact h3

/-- The inverse of generator `g` is jointly continuous in `(ω, y)`. -/
theorem continuous_sel_invFun (hc : D.FacContinuous) (g : Bool) :
    Continuous fun p : ParamSpace × R2 => ((D.pair p.1).sel g).invFun p.2 := by
  simp only [pair_sel, prod_invFun, Function.comp_apply]
  have h1 : Continuous fun p : ParamSpace × R2 =>
      bwdLim (colourInv (fun i => (D.fac i (p.1 i)).invFun) g) p.2 :=
    NearIdSeq.continuous_bwdLim_param (K := fun ω => D.colours ω g) (fun ω => D.nearIdSeq ω g)
      (fun ω => (D.hF ω).nearIdInv_colourMap D.hsmall g) (D.continuous_colours_param hc g)
  have h2 : Continuous fun p : ParamSpace × R2 => (genMask g p.1, p.2) :=
    ((continuous_genMask g).comp continuous_fst).prodMk continuous_snd
  have h3 := (D.F₀.sel g).contDiff_invFun.continuous.comp (h1.comp h2)
  simp only [Function.comp_def] at h3
  exact h3

/-! ### Measurability in the parameters -/

/-- **`measurable_toFun`.** -/
theorem measurable_toFun (hc : D.FacContinuous) (g : Bool) (x : R2) :
    Measurable fun ω => ((D.pair ω).sel g).toFun x :=
  ((D.continuous_sel_toFun hc g).comp (continuous_id.prodMk continuous_const)).measurable

/-- **`measurable_inv_toFun`.** -/
theorem measurable_inv_toFun (hc : D.FacContinuous) (g : Bool) (x : R2) :
    Measurable fun ω => ((D.pair ω).sel g).inv.toFun x :=
  ((D.continuous_sel_invFun hc g).comp (continuous_id.prodMk continuous_const)).measurable

/-- **`measurable_derT`.** -/
theorem measurable_derT (hc : D.FacContinuous) (g : Bool) (x : R2) :
    Measurable fun ω => ((D.pair ω).sel g).derT (tproj x) := by
  simp only [ConservativeMap.derT_tproj]
  have hf : Continuous (Function.uncurry fun ω => ((D.pair ω).sel g).toFun) :=
    D.continuous_sel_toFun hc g
  have h := (measurable_fderiv_with_param ℝ hf).comp (measurable_prodMk_right (y := x))
  simp only [Function.comp_def] at h
  exact h

/-- **`measurable_inv_derT`.** -/
theorem measurable_inv_derT (hc : D.FacContinuous) (g : Bool) (x : R2) :
    Measurable fun ω => ((D.pair ω).sel g).inv.derT (tproj x) := by
  simp only [ConservativeMap.derT_tproj]
  have hf : Continuous (Function.uncurry fun ω => ((D.pair ω).sel g).inv.toFun) :=
    D.continuous_sel_invFun hc g
  have h := (measurable_fderiv_with_param ℝ hf).comp (measurable_prodMk_right (y := x))
  simp only [Function.comp_def] at h
  exact h

/-! ### Uniform bounds -/

/-- `∑' c` over the slots (independent of `ω` and `g`). -/
def colSumC : ℝ := ∑' n, (D.C₀ (slotLevel n) + D.C₁ (slotLevel n))

/-- `∑' ℓ` over the slots (independent of `ω` and `g`). -/
def colSumL : ℝ := ∑' n, D.C₂ (slotLevel n)

lemma colSumL_nonneg : 0 ≤ D.colSumL := tsum_nonneg fun _ => D.hC₂ _

/-- A common `C²` bound for the two base maps. -/
lemma exists_base_bound : ∃ M, 0 ≤ M ∧ ∀ g x, ‖fderiv ℝ (D.F₀.sel g).toFun x‖ ≤ M ∧
    ‖fderiv ℝ (fderiv ℝ (D.F₀.sel g).toFun) x‖ ≤ M := by
  have key : ∀ h : ConservativeMap, ∃ M, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ h.toFun x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ h.toFun) x‖ ≤ M := fun h => by
    obtain ⟨C₁, hC₁0, hC₁⟩ := h.toLift.exists_bound
    obtain ⟨C₂, hC₂0, hC₂⟩ := h.exists_bound_fderiv_fderiv
    exact ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun x =>
      ⟨(hC₁ x).trans (le_max_left _ _), (hC₂ x).trans (le_max_right _ _)⟩⟩
  obtain ⟨M₁, hM₁0, hM₁⟩ := key D.F₀.1
  obtain ⟨M₂, hM₂0, hM₂⟩ := key D.F₀.2
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁0, fun g x => ?_⟩
  cases g
  · exact ⟨(hM₂ x).1.trans (le_max_right _ _), (hM₂ x).2.trans (le_max_right _ _)⟩
  · exact ⟨(hM₁ x).1.trans (le_max_left _ _), (hM₁ x).2.trans (le_max_left _ _)⟩

/-- The `C²` bound of the base maps. -/
def baseM : ℝ := Classical.choose D.exists_base_bound

lemma baseM_nonneg : 0 ≤ D.baseM := (Classical.choose_spec D.exists_base_bound).1

lemma baseM_spec (g : Bool) (x : R2) : ‖fderiv ℝ (D.F₀.sel g).toFun x‖ ≤ D.baseM ∧
    ‖fderiv ℝ (fderiv ℝ (D.F₀.sel g).toFun) x‖ ≤ D.baseM :=
  (Classical.choose_spec D.exists_base_bound).2 g x

lemma sel_toFun (ω : ParamSpace) (g : Bool) :
    ((D.pair ω).sel g).toFun = fwdLim (D.colours (genMask g ω) g) ∘ (D.F₀.sel g).toFun := by
  rw [pair_sel, prod_toFun]

/-- `‖D (P ∘ h₀)‖ ≤ exp (∑' c) · M`. -/
theorem norm_fderiv_sel_le (ω : ParamSpace) (g : Bool) (x : R2) :
    ‖fderiv ℝ ((D.pair ω).sel g).toFun x‖ ≤ Real.exp D.colSumC * D.baseM := by
  have hN := D.nearIdSeq (genMask g ω) g
  have hv : Differentiable ℝ (D.F₀.sel g).toFun :=
    (D.F₀.sel g).contDiff_toFun.differentiable (by norm_num)
  rw [D.sel_toFun, fderiv_comp x (hN.differentiable_fwdLim _) (hv x)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hN.norm_fderiv_fwdLim_le _)
    (D.baseM_spec g x).1 (norm_nonneg _) (Real.exp_pos _).le)

/-- `D (P ∘ h₀)` is `(exp (∑' c)² (∑' ℓ) M² + exp (∑' c) M)`-Lipschitz (lift distance). -/
theorem norm_sub_fderiv_sel_le (ω : ParamSpace) (g : Bool) (x y : R2) :
    ‖fderiv ℝ ((D.pair ω).sel g).toFun x - fderiv ℝ ((D.pair ω).sel g).toFun y‖ ≤
      (Real.exp D.colSumC ^ 2 * D.colSumL * D.baseM ^ 2 + Real.exp D.colSumC * D.baseM) *
        dist x y := by
  have hN := D.nearIdSeq (genMask g ω) g
  rw [D.sel_toFun]
  exact norm_sub_fderiv_comp_le hN.differentiable_fwdLim
    ((D.F₀.sel g).contDiff_toFun.differentiable (by norm_num))
    (mul_nonneg (sq_nonneg _) D.colSumL_nonneg) hN.norm_fderiv_fwdLim_le
    (fun z => (D.baseM_spec g z).1) hN.norm_sub_fderiv_fwdLim_le
    (lip_fderiv_of_norm_fderiv_fderiv_le (D.F₀.sel g).contDiff_toFun
      (fun z => (D.baseM_spec g z).2)) x y

/-- **The constant `L`** of `FactorScheme`. -/
def schemeL : ℝ :=
  max 2 (max (2 * (Real.exp D.colSumC * D.baseM))
    (Real.exp D.colSumC ^ 2 * D.colSumL * D.baseM ^ 2 + Real.exp D.colSumC * D.baseM))

/-- **`hL`.** -/
theorem two_le_schemeL : 2 ≤ D.schemeL := le_max_left _ _

/-- **`bound`.** -/
theorem bound (ω : ParamSpace) (g : Bool) (q : Torus) :
    ‖((D.pair ω).sel g).derT q‖ ≤ D.schemeL ∧ ‖((D.pair ω).sel g).inv.derT q‖ ≤ D.schemeL := by
  have h0 : 0 ≤ Real.exp D.colSumC * D.baseM := mul_nonneg (Real.exp_pos _).le D.baseM_nonneg
  have hL : 2 * (Real.exp D.colSumC * D.baseM) ≤ D.schemeL :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · exact (((D.pair ω).sel g).norm_derT_le_of_bound (D.norm_fderiv_sel_le ω g) q).trans
      (by linarith)
  · exact (((D.pair ω).sel g).norm_inv_derT_le_of_bound (D.norm_fderiv_sel_le ω g) q).trans hL

/-- **`deriv_lip`.** -/
theorem deriv_lip (ω : ParamSpace) (g : Bool) (x y : Torus) :
    ‖((D.pair ω).sel g).derT x - ((D.pair ω).sel g).derT y‖ ≤ D.schemeL * dist x y := by
  refine (((D.pair ω).sel g).lip_derT_of_lift (D.norm_sub_fderiv_sel_le ω g) x y).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg

end Data

end Construction

end TorusEoA

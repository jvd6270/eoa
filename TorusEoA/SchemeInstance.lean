import TorusEoA.TargetFromScheme
import TorusEoA.DecompProof
import TorusEoA.SchemeFields
import TorusEoA.Closeness

/-!
# The `FactorScheme` instance, `exists_scheme` and the target theorem (T6, R4)

`T6_DESIGN.md`, §1 and §3. From the concrete factor family `factorCM U ε κ`
(`FactorTorus.lean`) and a base pair `F₀`:

* `facData U hS F₀`: the `Construction.Data` (`Construction.lean`), with the level constants
  `facC0`, `facC1`, `facC2` and the instance `factorHyp_factorCM` (`FactorHypInst.lean`).
* `MotionField D ε κ C`, `PartialField D L`: the types of the `FactorScheme` fields `motion`
  (with `motionC := C`) and `partial_bound` (with `L := L`), at `factor := D.fac`,
  `piece := D.piece`, `order := Construction.order`, `pair := D.pair`. `MotionHyp D ε κ`: both
  hold for some constants. These are the only inputs not proved here (`MotionBound.lean`).
* `facScheme U hS hκ F₀ hM`: the `FactorScheme`, with `motionC := max C U.A2` (so that
  `factor_disp` follows from `factorCM_disp`) and `L := max D.schemeL L'`.
* `exists_scheme`: every pair has schemes all of whose random pairs are `δ`-close in `C²`.
* `target`: the target theorem from Kingman (E2), a unit-scale family `U : UnitFamily` and the
  motion hypotheses.
-/

open Set MeasureTheory

noncomputable section

namespace TorusEoA

open Construction

/-! ### The data -/

/-- **The concrete `Construction.Data`**: the factors `factorCM U ε κ` and the base pair `F₀`. -/
def facData (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ) (F₀ : ConservativePair) :
    Construction.Data where
  fac := factorCM U ε κ
  C₀ := facC0 U ε κ
  C₁ := facC1 U ε κ
  C₂ := facC2 U ε κ
  hF := factorHyp_factorCM U hS
  hC₀ := facC0_nonneg hS.ε_pos.le
  hC₁ := facC1_nonneg hS.ε_pos.le
  hC₂ := facC2_nonneg hS.ε_pos.le
  hs₀ := summable_facC0 hS.ε_pos.le hS.two_lt_κ
  hs₁ := summable_facC1 hS.ε_pos.le hS.two_lt_κ
  hs₂ := summable_facC2 hS.two_lt_κ
  hsmall := fun l _ => facC_small hS l
  fac_zero := fun i x => by rw [factorCM_zero]; rfl
  fac_low := fun i θ hl x => by rw [factorCM_toFun_of_lt U ε κ i θ (by omega)]; rfl
  F₀ := F₀

/-! ### The motion hypotheses -/

/-- The type of the `FactorScheme` field `motion` for the construction `D`, with constant `C`. -/
def MotionField (D : Construction.Data) (ε κ C : ℝ) : Prop :=
  ∀ g S, (∀ i ∈ S, i.gen = g) → ∀ ω x k (hk : k < (order g S).length),
    dist (tproj ((composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).toFun x))
      (((D.pair ω).sel g).torusMap (tproj x)) ≤ C * ampA ε κ ((order g S).get ⟨k, hk⟩).size

/-- The type of the `FactorScheme` field `partial_bound` for the construction `D`, with
constant `L`. -/
def PartialField (D : Construction.Data) (L : ℝ) : Prop :=
  ∀ g S, (∀ i ∈ S, i.gen = g) → ∀ ω k (hk : k < (order g S).length) q u,
    ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).derT q‖ ≤ L ∧
    ‖u‖ ≤ L * ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).derT q u‖

/-- **The remaining inputs** (`motion` and `partial_bound`), for some constants. -/
def MotionHyp (D : Construction.Data) (ε κ : ℝ) : Prop :=
  (∃ C, MotionField D ε κ C) ∧ ∃ L, PartialField D L

/-! ### The scheme -/

theorem c_mul_ampD_le_tenth {U : UnitFamily} {ε κ : ℝ} (hS : FactorSmallC U ε κ)
    (i : FactorIndex) : U.c * |ampD ε κ i.size| ≤ 1 / 10 := by
  have hd0 := ampD_nonneg hS.ε_pos.le κ (factorSize_pos i)
  have hκ1 : (1 : ℝ) ≤ κ := by linarith [hS.two_lt_κ]
  have hd : ampD ε κ i.size ≤ ε :=
    ampD_le hS.ε_pos.le hκ1 (factorSize_pos i) (factorSize_le_one i)
  have h1 := hS.factorC_mul_le
  have hc := U.c_nonneg
  have hA := U.A2_nonneg
  have hD : 0 ≤ 1 / U.d2 := by have := U.d2_pos; positivity
  have he := hS.ε_pos
  rw [abs_of_nonneg hd0]
  unfold factorC at h1
  nlinarith [mul_le_mul_of_nonneg_left hd hc, mul_nonneg hA he.le, mul_nonneg hD he.le]

/-- **The `FactorScheme`** built on the concrete factors and the base pair `F₀`. -/
def facScheme (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ) (hκ : 3 ≤ κ)
    (F₀ : ConservativePair) (hM : MotionHyp (facData U hS F₀) ε κ) : FactorScheme where
  ε := ε
  κ := κ
  hε := hS.ε_pos
  hκ := hκ
  factor := factorCM U ε κ
  factor_eq_self := factorCM_eq_self U ε κ
  factor_affine := fun i θ hl hθ x hx =>
    congrArg tproj (factorCM_affine U ε κ i θ hl hθ (c_mul_ampD_le_tenth hS i) x hx)
  pair := (facData U hS F₀).pair
  sel_frozen := (facData U hS F₀).sel_frozen
  order := Construction.order
  piece := (facData U hS F₀).piece
  order_perm := Construction.order_perm
  piece_frozen := (facData U hS F₀).piece_frozen
  piece_gen := (facData U hS F₀).piece_gen
  decomp := (facData U hS F₀).decomp
  motionC := max (Classical.choose hM.1) U.A2
  motion := fun g S hS' ω x k hk =>
    ((Classical.choose_spec hM.1) g S hS' ω x k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ampA_pos_of hS.ε_pos κ _).le)
  factor_disp := fun i θ x =>
    (factorCM_disp U κ hS.ε_pos i θ (hS.toFactorSmall.abs_ampD_le i) x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (ampA_pos_of hS.ε_pos κ _).le)
  L := max (facData U hS F₀).schemeL (Classical.choose hM.2)
  hL := (facData U hS F₀).two_le_schemeL.trans (le_max_left _ _)
  bound := fun ω g q =>
    ⟨((facData U hS F₀).bound ω g q).1.trans (le_max_left _ _),
      ((facData U hS F₀).bound ω g q).2.trans (le_max_left _ _)⟩
  deriv_lip := fun ω g x y =>
    ((facData U hS F₀).deriv_lip ω g x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  partial_bound := fun g S hS' ω k hk q u =>
    ⟨((Classical.choose_spec hM.2) g S hS' ω k hk q u).1.trans (le_max_right _ _),
      ((Classical.choose_spec hM.2) g S hS' ω k hk q u).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  measurable_toFun := (facData U hS F₀).measurable_toFun (continuous_factorCM U ε κ)
  measurable_derT := (facData U hS F₀).measurable_derT (continuous_factorCM U ε κ)
  measurable_inv_toFun := (facData U hS F₀).measurable_inv_toFun (continuous_factorCM U ε κ)
  measurable_inv_derT := (facData U hS F₀).measurable_inv_derT (continuous_factorCM U ε κ)

/-- The generators of the construction are the perturbed maps of `Closeness.lean`. -/
theorem facData_pair_sel (U : UnitFamily) {ε κ : ℝ} (hS : FactorSmallC U ε κ)
    (F₀ : ConservativePair) (ω : ParamSpace) (g : Bool) :
    ((facData U hS F₀).pair ω).sel g = perturbCM U hS (genMask g ω) g (F₀.sel g) := by
  rw [Data.pair_sel]
  rfl

/-! ### Existence of close schemes and the target theorem -/

/-- **`exists_scheme`** (T6): every pair has `FactorScheme`s all of whose random pairs are
`δ`-close in `C²`, given the motion hypotheses for the construction at `κ = 3`. -/
theorem exists_scheme (U : UnitFamily)
    (hmotion : ∀ ε (hS : FactorSmallC U ε 3) (F₀ : ConservativePair),
      MotionHyp (facData U hS F₀) ε 3) :
    ∀ F : ConservativePair, ∀ δ > 0, ∃ Sc : FactorScheme,
      ∀ ω, C2Close δ F.1 (Sc.pair ω).1 ∧ C2Close δ F.2 (Sc.pair ω).2 := by
  intro F δ hδ
  have hκ : (2 : ℝ) < 3 := by norm_num
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_eps_c2Close U F.1 hδ hκ
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_eps_c2Close U F.2 hδ hκ
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨hS, hc₁⟩ := h₁ (min ε₁ ε₂) hε (min_le_left _ _)
  have hc₂ := (h₂ (min ε₁ ε₂) hε (min_le_right _ _)).2
  refine ⟨facScheme U hS (le_refl 3) F (hmotion _ hS F), fun ω => ⟨?_, ?_⟩⟩
  · have h := facData_pair_sel U hS F ω true
    change C2Close δ F.1 (((facData U hS F).pair ω).sel true)
    rw [h]
    exact hc₁ hS _ true
  · have h := facData_pair_sel U hS F ω false
    change C2Close δ F.2 (((facData U hS F).pair ω).sel false)
    rw [h]
    exact hc₂ hS _ false

/-- **The target theorem**, from Kingman (E2), a unit-scale family `U` and the motion
hypotheses (`motion`, `partial_bound`) of the construction at `κ = 3`. -/
theorem target (hK : KingmanStatement) (U : UnitFamily)
    (hmotion : ∀ ε (hS : FactorSmallC U ε 3) (F₀ : ConservativePair),
      MotionHyp (facData U hS F₀) ε 3) :
    TargetStatement :=
  target_of_kingman_of_schemes hK (exists_scheme U hmotion)

end TorusEoA

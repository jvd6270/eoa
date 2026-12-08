import TorusEoA.Truncation
import TorusEoA.ColourCk
import TorusEoA.CkCompose
import TorusEoA.FactorTorusSmooth

/-!
# The target theorem in every class `C^r`, `2 ≤ r ≤ ∞` (`CR_DESIGN.md`, route step 4)

`TargetStatementAllClasses` (`Regularity.lean`): for every `n : ℕ∞` with `2 ≤ n`, expansion on
average is relatively `C¹`-open in the class `C^n` and dense in it, in `C^k` for every finite
`k ≤ n`.

* `SmoothFactorFacts U`: what the assembly uses about the concrete factors
  `factorCM U ε κ i θ` (levels `l ≥ 5`): the lift and its inverse are `C^∞`, and for every `K`
  there are `C ≥ 0` and `ε₁ > 0` with `‖D^j (factorCM - id)‖ ≤ C ε s^{κ - j}` (`s = 2^{-l}`) for
  `j ≤ K`, `0 < ε ≤ ε₁`, `κ ≥ 3`.
* `densityIn_of`, `target_all_classes_of`: the theorem from Kingman (E2), a unit-scale family
  `U : UnitFamily` and `SmoothFactorFacts U`. For `F` of class `C^n`, finite `k ≤ n` and `δ > 0`: take `K = max k 2`,
  `κ = K + 2` and `ε` small. Almost every random pair has an expanding truncation
  (`exists_eps_truncPair_expanding_ae`); pick one. It is of class `C^n` (`isOfClass_truncCM`: a
  finite composition of `C^∞` colour maps after `F`), and `C^K`-close to `F`
  (`ckClose_truncCM`: `CkCompose.ckClose_fwd_comp` with the colour bounds of `ColourCk.lean`,
  `c m = C ε 4^{-slotLevel m}`, since `s^{κ - j} ≤ s²` for `j ≤ K`). `C^K`-closeness gives
  `C^k`-closeness (`CkClose.mono`).
* `smoothFactorFacts_of`: `SmoothFactorFacts U` for every `U : UnitFamily`, by
  `contDiff_infty_factorCM_toFun`, `contDiff_infty_factorCM_invFun` and
  `norm_iteratedFDeriv_factorCM_sub_le` (`FactorTorusSmooth.lean`), with `C = U.Ak K` and
  `ε₁ = U.dk K`.
* `target_all_classes`: **the target theorem in every class**, assuming Kingman (E2) and a
  unit-scale family `U`.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff Nat

noncomputable section

namespace TorusEoA

open Construction Colours InfiniteComp

/-- **What the final assembly uses about the concrete factors.** For levels `l ≥ 5`, the lift of
`factorCM U ε κ i θ` and the lift of its inverse are `C^∞`; and for every order `K` there are
`C ≥ 0` and `ε₁ > 0` (independent of `ε`, `κ`, `i`, `θ`, `x`) such that
`‖D^j (factorCM - id) x‖ ≤ C ε s^{κ - j}` (`s = i.size = 2^{-l}`, real power) for every
`0 ≤ j ≤ K`, `0 < ε ≤ ε₁` and `κ ≥ 3`. -/
structure SmoothFactorFacts (U : UnitFamily) : Prop where
  contDiff_toFun : ∀ (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam), 5 ≤ i.l →
    ContDiff ℝ ∞ (factorCM U ε κ i θ).toFun
  contDiff_invFun : ∀ (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam), 5 ≤ i.l →
    ContDiff ℝ ∞ (factorCM U ε κ i θ).invFun
  bound : ∀ K : ℕ, ∃ C ε₁ : ℝ, 0 ≤ C ∧ 0 < ε₁ ∧ ∀ ε κ : ℝ, 0 < ε → ε ≤ ε₁ → 3 ≤ κ →
    ∀ (i : FactorIndex) (θ : FactorParam), 5 ≤ i.l → ∀ j, j ≤ K → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => (factorCM U ε κ i θ).toFun y - y) x‖ ≤
        C * ε * i.size ^ (κ - j)

/-- `C^K`-closeness implies `C^k`-closeness for `k ≤ K`. -/
lemma CkClose.mono {k K : ℕ} (hkK : k ≤ K) {δ : ℝ} {f g : ConservativeMap}
    (h : CkClose K δ f g) : CkClose k δ f g := fun x =>
  ⟨(h x).1, fun j hj1 hjk => (h x).2 j hj1 (hjk.trans hkK)⟩

/-- The level sum `∑ₘ 4^{-slotLevel m}`. -/
def levelSum : ℝ := ∑' m, ((2 : ℝ)⁻¹ ^ 2) ^ slotLevel m

lemma summable_levelSum : Summable fun m => ((2 : ℝ)⁻¹ ^ 2) ^ slotLevel m :=
  summable_comp_slotLevel (fun l => by positivity)
    (summable_geometric_of_lt_one (by positivity) (by norm_num))

lemma levelSum_nonneg : 0 ≤ levelSum := tsum_nonneg fun m => by positivity

section Facts

variable {U : UnitFamily} (hSm : SmoothFactorFacts U) {ε κ : ℝ} (hS : FactorSmallC U ε κ)
  (F₀ : ConservativePair)

include hSm

lemma contDiff_colours_facData (μ : ParamSpace) (g : Bool) (m : ℕ) :
    ContDiff ℝ ∞ ((facData U hS F₀).colours μ g m) :=
  contDiff_compList _ _ fun i hi => hSm.contDiff_toFun ε κ i (μ i) (FactorHyp.five_le hi)

lemma contDiff_colourInvs_facData (μ : ParamSpace) (g : Bool) (m : ℕ) :
    ContDiff ℝ ∞ ((facData U hS F₀).colourInvs μ g m) :=
  contDiff_compList _ _ fun i hi =>
    hSm.contDiff_invFun ε κ i (μ i) (FactorHyp.five_le (List.mem_reverse.1 hi))

/-- **The truncations are of class `C^n`** when the base map is: a finite composition of `C^∞`
colour maps after the base map. -/
theorem isOfClass_truncCM {n : ℕ∞} (μ : ParamSpace) (g : Bool) (h₀ : ConservativeMap)
    (hh₀ : h₀.IsOfClass n) (N : ℕ) : ((facData U hS F₀).truncCM μ g h₀ N).IsOfClass n := by
  have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  exact ⟨(Truncation.contDiff_fwd_of (fun m =>
      (contDiff_colours_facData hSm hS F₀ μ g m).of_le hle) N).comp hh₀.1,
    hh₀.2.comp (Truncation.contDiff_bwd (fun m =>
      (contDiff_colourInvs_facData hSm hS F₀ μ g m).of_le hle) N)⟩

/-- **`C^K`-closeness of the truncations** to the base map, uniformly in `N`, given the factor
bounds at order `K` with `κ = K + 2`, the sup bound `M` on `D^i h₀` (`1 ≤ i ≤ K`), and smallness
of `σ = C ε ∑ₘ 4^{-slotLevel m}`. -/
theorem ckClose_truncCM {K : ℕ} {C ε₁ : ℝ} (hC0 : 0 ≤ C)
    (hb : ∀ ε κ : ℝ, 0 < ε → ε ≤ ε₁ → 3 ≤ κ →
      ∀ (i : FactorIndex) (θ : FactorParam), 5 ≤ i.l → ∀ j, j ≤ K → ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => (factorCM U ε κ i θ).toFun y - y) x‖ ≤
          C * ε * i.size ^ (κ - j))
    (hκ : κ = K + 2) (hκ3 : 3 ≤ κ) (hεε₁ : ε ≤ ε₁) (μ : ParamSpace) (g : Bool)
    (h₀ : ConservativeMap) (hh₀ : ContDiff ℝ K h₀.toFun) {M δ : ℝ}
    (hM : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i h₀.toFun x‖ ≤ M)
    (hσK : (K ! * 2 ^ K : ℝ) * (C * ε * levelSum) ≤ 1)
    (hδ : K ! * (K ! * 2 ^ K * (C * ε * levelSum)) * max 1 M ^ K < δ)
    (hσδ : K ! * 2 ^ K * (C * ε * levelSum) < δ) (N : ℕ) :
    CkClose K δ h₀ ((facData U hS F₀).truncCM μ g h₀ N) := by
  have hε := hS.ε_pos
  set c : ℕ → ℝ := fun l => C * ε * ((2 : ℝ)⁻¹ ^ 2) ^ l with hc
  have hc0 : ∀ l, 0 ≤ c l := fun l => by positivity
  have hFk : FactorCkHyp (fun i => (factorCM U ε κ i (μ i)).toFun) ∞ K c := by
    refine FactorHyp.toCk ((facData U hS F₀).hF μ)
      (fun i hi => hSm.contDiff_toFun ε κ i (μ i) hi) fun i hi j hj x => ?_
    refine (hb ε κ hε hεε₁ hκ3 i (μ i) hi j hj x).trans ?_
    have hj' : (2 : ℝ) ≤ κ - j := by
      rw [hκ]; have : (j : ℝ) ≤ K := by exact_mod_cast hj
      linarith
    have h1 : i.size ^ (κ - j) ≤ i.size ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (factorSize_pos i) (factorSize_le_one i) hj'
    rw [Real.rpow_two] at h1
    have e : i.size ^ 2 = ((2 : ℝ)⁻¹ ^ 2) ^ i.l := by
      rw [FactorIndex.size, ← pow_mul, ← pow_mul, mul_comm]
    rw [e] at h1
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 hε.le)
  have hsum : Summable fun m => c (slotLevel m) := summable_levelSum.mul_left (C * ε)
  have htsum : ∑' m, c (slotLevel m) = C * ε * levelSum := tsum_mul_left
  have hKle : ((K : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  exact CkCompose.ckClose_fwd_comp (k := (facData U hS F₀).colours μ g)
    (c := fun m => c (slotLevel m))
    (fun m => (hFk.contDiff_colourMap g m).of_le hKle)
    (fun m j hj x => hFk.norm_iteratedFDeriv_colourMap_sub_id_le hc0 g m hj x)
    (CkCompose.sum_range_le_of_tsum_le (fun m => hc0 _) hsum htsum.le) hσK N rfl hh₀ hM hδ hσδ

end Facts

/-! ### Density and the target theorem -/

/-- **Density in the class `C^n`**, from Kingman (E2), `U` and `SmoothFactorFacts U`. -/
theorem densityIn_of (hK : KingmanStatement) (U : UnitFamily) (hSm : SmoothFactorFacts U) (n : ℕ∞)
    (hn : 2 ≤ n) : DensityIn n := by
  intro F hF k hk δ hδ
  set K := max k 2 with hKdef
  have hKn : (K : ℕ∞) ≤ n := by
    rcases le_total k 2 with h | h
    · rw [hKdef, max_eq_right h]; exact_mod_cast hn
    · rw [hKdef, max_eq_left h]; exact hk
  have hkK : k ≤ K := le_max_left _ _
  set κ : ℝ := (K : ℝ) + 2 with hκdef
  have hκ3 : (3 : ℝ) ≤ κ := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast (le_max_right k 2 : 2 ≤ K)
    linarith
  -- sup bounds on the base maps
  obtain ⟨M₁, -, hM₁⟩ := hF.1.exists_Ck_bound hKn
  obtain ⟨M₂, -, hM₂⟩ := hF.2.exists_Ck_bound hKn
  set M := max M₁ M₂
  have hM₁' : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i F.1.toFun x‖ ≤ M :=
    fun i h1 h2 x => (hM₁ i h1 h2 x).trans (le_max_left _ _)
  have hM₂' : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i F.2.toFun x‖ ≤ M :=
    fun i h1 h2 x => (hM₂ i h1 h2 x).trans (le_max_right _ _)
  -- factor bounds at order `K`
  obtain ⟨C, ε₁, hC0, hε₁, hb⟩ := hSm.bound K
  -- choice of `ε`
  set P : ℝ := K ! * 2 ^ K * (C * levelSum) with hPdef
  set Q : ℝ := K ! * max 1 M ^ K with hQdef
  have hP0 : 0 ≤ P := by have := levelSum_nonneg; positivity
  have hQ0 : 0 ≤ Q := by positivity
  set R : ℝ := P * (Q + 1) + 1 with hRdef
  have hR : 0 < R := by positivity
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨ε₀, hε₀, hε₀'⟩ := exists_eps_truncPair_expanding_ae hK U hκ3 F
  set ε := min (min ε₀ ε₁) (min δ 1 / (2 * R)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by positivity)
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεR : ε ≤ min δ 1 / (2 * R) := min_le_right _ _
  set X : ℝ := ε * P with hXdef
  have hX0 : 0 ≤ X := mul_nonneg hε.le hP0
  have hX : X * (Q + 1) < min δ 1 := by
    have h1 : X * (Q + 1) ≤ min δ 1 / (2 * R) * (P * (Q + 1)) := by
      rw [hXdef, mul_assoc]
      exact mul_le_mul_of_nonneg_right hεR (by positivity)
    have h2 : min δ 1 / (2 * R) * (P * (Q + 1)) ≤ min δ 1 / (2 * R) * R :=
      mul_le_mul_of_nonneg_left (by rw [hRdef]; linarith) (by positivity)
    have h3 : min δ 1 / (2 * R) * R = min δ 1 / 2 := by field_simp
    linarith
  have hXQ : X ≤ X * (Q + 1) := le_mul_of_one_le_right hX0 (by linarith)
  have hQX : Q * X ≤ X * (Q + 1) := by nlinarith
  have eX : (K ! * 2 ^ K : ℝ) * (C * ε * levelSum) = X := by rw [hXdef, hPdef]; ring
  have hσK : (K ! * 2 ^ K : ℝ) * (C * ε * levelSum) ≤ 1 := by
    rw [eX]; linarith [min_le_right δ 1]
  have hσδ : (K ! * 2 ^ K : ℝ) * (C * ε * levelSum) < δ := by
    rw [eX]; linarith [min_le_left δ 1]
  have hδ' : K ! * (K ! * 2 ^ K * (C * ε * levelSum)) * max 1 M ^ K < δ := by
    have : K ! * (K ! * 2 ^ K * (C * ε * levelSum)) * max 1 M ^ K = Q * X := by
      rw [eX, hQdef]; ring
    rw [this]; linarith [min_le_left δ 1]
  -- an expanding truncation
  obtain ⟨hS, hae⟩ := hε₀' ε hε hεε₀
  obtain ⟨p, N, hN⟩ := (hae hS).exists
  refine ⟨(facData U hS F).truncPair p N,
    ⟨isOfClass_truncCM hSm hS F _ _ _ hF.1 N, isOfClass_truncCM hSm hS F _ _ _ hF.2 N⟩,
    ?_, ?_, hN⟩
  · exact (ckClose_truncCM hSm hS F hC0 hb hκdef hκ3 hεε₁ _ _ _ (hF.1.contDiff_toFun hKn) hM₁'
      hσK hδ' hσδ N).mono hkK
  · exact (ckClose_truncCM hSm hS F hC0 hb hκdef hκ3 hεε₁ _ _ _ (hF.2.contDiff_toFun hKn) hM₂'
      hσK hδ' hσδ N).mono hkK

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`**, from Kingman (E2), a unit-scale
family `U` and `SmoothFactorFacts U`. -/
theorem target_all_classes_of (hK : KingmanStatement) (U : UnitFamily)
    (hSm : SmoothFactorFacts U) : TargetStatementAllClasses :=
  fun n hn => ⟨opennessIn n, densityIn_of hK U hSm n hn⟩

/-! ### Discharging `SmoothFactorFacts` from the unit-scale family -/

/-- `SmoothFactorFacts` holds for the factors built on any unit-scale family `U`, with
`C = U.Ak K` and `ε₁ = U.dk K`. -/
theorem smoothFactorFacts_of (U : UnitFamily) : SmoothFactorFacts U where
  contDiff_toFun ε κ i θ _ := contDiff_infty_factorCM_toFun U ε κ i θ
  contDiff_invFun ε κ i θ _ := contDiff_infty_factorCM_invFun U ε κ i θ
  bound K := by
    refine ⟨U.Ak K, U.dk K, U.Ak_nonneg K, U.dk_pos K,
      fun ε κ hε hεε₁ hκ i θ _ j hj x => ?_⟩
    have hd : ampD ε κ i.size ≤ U.dk K :=
      (ampD_le hε.le (by linarith) (factorSize_pos i) (factorSize_le_one i)).trans hεε₁
    exact norm_iteratedFDeriv_factorCM_sub_le U κ hε i θ hd hj x

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`**, assuming only Kingman (E2) and a
unit-scale family `U`. -/
theorem target_all_classes (hK : KingmanStatement) (U : UnitFamily) :
    TargetStatementAllClasses :=
  target_all_classes_of hK U (smoothFactorFacts_of U)

end TorusEoA

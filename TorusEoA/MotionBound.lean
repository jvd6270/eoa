import TorusEoA.DecompProof
import TorusEoA.SchemeFields

/-!
# The fields `motion`, `factor_disp` and `partial_bound` for the construction (T6)

`T6_DESIGN.md`, §1 rows `motion`, `factor_disp`, `partial_bound`. For the abstract construction
`D : Construction.Data` (with `factor := D.fac`, `piece := D.piece`, `order := order`,
`pair := D.pair`).

## `motion` and `factor_disp`

By `prefixList_eq_scheme` and `sel_toFun_eq_above_comp_prefix`, the generator is
`fwdLim (colours μ g) ∘ prefix` with `μ = aboveMask g S (2k+1) ω`, which keeps only factors of
rank `≥ rank o[k]`, hence of level `≥ l₀ = o[k].l` (`l_le_of_rank_le`). So the motion is the
displacement of `fwdLim (colours μ g)`, at most the sum of the displacements of the colour maps
(`InfiniteComp.norm_fwdLim_sub_le_tsum`: only the `C⁰` bounds `C₀` are used, no `C¹` bound;
the `C¹` constants `C₁` are of order `d_s = a_s / s`, and their tail sum is not `O(a_{s₀})`). The
colour maps of the slots of level `< l₀` are the identity at `μ` (`colours_eq_id_of_lt`), so the
displacement is at most `256 ∑_{l ≥ l₀} C₀ l` (`tsum_comp_slotLevel`, `256` slots per level).

**Added hypotheses** (theorem hypotheses, no new structure): amplitude parameters `ε ≥ 0`,
`κ ≥ 1` and a constant `A ≥ 0` with `C₀ l ≤ A · ampA ε κ (2^{-l})` for every level `l`
(`hC₀`). Then `∑_{l ≥ l₀} ampA ε κ (2^{-l}) ≤ 2 ampA ε κ (2^{-l₀})` (geometric series with
ratio `2^{-κ} ≤ 1/2`, `tsum_ampA_tail_le`), and the motion is at most
`512 A · ampA ε κ (o[k].size)`. The single-factor displacement is at most
`C₀ l ≤ A · ampA ε κ (2^{-l})` (`FactorHyp.disp`; the identity for `l < 5`). Both fields are
stated for any constant `M ≥ 512 A`, so one `motionC := M` serves both.

For the concrete factors (`FactorHypInst.lean`), `facC0 ε κ l = factorC · ampA ε κ (2^{-l})`, so
`hC₀` holds with `A = factorC` (by `le_refl`), and `motionC = 512 · factorC` works.

## `partial_bound`

By `derT_prefixList`, the prefix has the derivative of `D.prod (belowMask …) g (F₀.sel g)`.
`norm_fderiv_prod_le` is `norm_fderiv_sel_le` (`SchemeFields.lean`) at an arbitrary
(masked) parameter: `‖D (P_μ ∘ F₀)‖ ≤ exp (∑' c) · M`, with `∑' c = colSumC` independent of
`μ`. The adjugate bound gives `‖D (P_μ ∘ F₀)⁻¹‖ ≤ 2 exp (∑' c) M ≤ schemeL`, and
`u = D h⁻¹ (D h u)` gives the lower bound `‖u‖ ≤ schemeL ‖D h u‖`. Same `L := D.schemeL` as the
field `bound`; no extra hypothesis.
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace InfiniteComp

section DispOnly

variable {E : Type*} [NormedAddCommGroup E]

/-- Displacement of a finite forward product: at most the sum of the displacements. -/
lemma norm_fwd_sub_le_sum (k : ℕ → E → E) (d : ℕ → ℝ) (hd : ∀ n x, ‖k n x - x‖ ≤ d n)
    (N : ℕ) (x : E) : ‖fwd k N x - x‖ ≤ ∑ n ∈ Finset.range N, d n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, fwd_succ, Function.comp_apply]
    calc ‖k N (fwd k N x) - x‖ = ‖(k N (fwd k N x) - fwd k N x) + (fwd k N x - x)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖k N (fwd k N x) - fwd k N x‖ + ‖fwd k N x - x‖ := norm_add_le _ _
      _ ≤ d N + ∑ n ∈ Finset.range N, d n := add_le_add (hd N _) ih
      _ = _ := add_comm _ _

/-- **Displacement-only bound for the limit**: `‖fwdLim k x - x‖ ≤ ∑' d` for any summable
nonnegative bound `d` on the displacements (no `C¹` bound used). -/
lemma norm_fwdLim_sub_le_tsum [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ → E → E}
    {c ℓ : ℕ → ℝ} (h : NearIdSeq k c ℓ) (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hds : Summable d)
    (hd : ∀ n x, ‖k n x - x‖ ≤ d n) (x : E) : ‖fwdLim k x - x‖ ≤ ∑' n, d n := by
  have ht := ((h.tendsto_fwd x).sub_const x).norm
  refine le_of_tendsto' ht fun N => (norm_fwd_sub_le_sum k d hd N x).trans ?_
  exact hds.sum_le_tsum _ fun n _ => hd0 n

end DispOnly

end InfiniteComp

namespace Colours

/-- **Sum over slots**: each level `l ≥ 5` carries `256` slots,
`∑' n, a (slotLevel n) = 256 ∑' m, a (m + 5)`. -/
theorem tsum_comp_slotLevel {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (hs : Summable a) :
    ∑' n, a (slotLevel n) = 256 * ∑' m, a (m + 5) := by
  have hb : Summable fun k => a (k + 5) := (summable_nat_add_iff 5).2 hs
  have e : (fun n => a (slotLevel n)) =
      (fun p : ℕ × Fin 256 => a (p.1 + 5)) ∘ Nat.divModEquiv 256 := by
    funext n
    simp only [slotLevel, Function.comp_apply, Nat.divModEquiv, Equiv.coe_fn_mk]
    rw [Nat.add_comm]
  have hp : Summable fun p : ℕ × Fin 256 => a (p.1 + 5) := by
    rw [summable_prod_of_nonneg (fun p => ha (p.1 + 5))]
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hb.mul_left _
  rw [e]
  rw [show ∑' n, ((fun p : ℕ × Fin 256 => a (p.1 + 5)) ∘ Nat.divModEquiv 256) n =
      ∑' n, (fun p : ℕ × Fin 256 => a (p.1 + 5)) (Nat.divModEquiv 256 n) from rfl,
    (Nat.divModEquiv 256).tsum_eq (fun p : ℕ × Fin 256 => a (p.1 + 5)),
    hp.tsum_prod' fun _ => Summable.of_finite]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact tsum_mul_left

end Colours

/-! ### The geometric tail of the amplitudes -/

/-- `ampA ε κ (2^{-l}) = ε (2^{-κ})^l`. -/
lemma ampA_two_inv_pow (ε κ : ℝ) (l : ℕ) :
    ampA ε κ ((2 : ℝ)⁻¹ ^ l) = ε * ((2 : ℝ)⁻¹ ^ κ) ^ l := by
  rw [ampA, Real.rpow_pow_comm (by norm_num) κ l]

lemma ampA_nonneg_of {ε κ s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) : 0 ≤ ampA ε κ s :=
  mul_nonneg hε (Real.rpow_nonneg hs κ)

/-- **Geometric tail**: for `κ ≥ 1`, `∑_{l ≥ l₀} ampA ε κ (2^{-l}) ≤ 2 ampA ε κ (2^{-l₀})`
(ratio `2^{-κ} ≤ 1/2`). -/
lemma tsum_ampA_tail_le {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (l₀ : ℕ) :
    ∑' l, (if l₀ ≤ l then ampA ε κ ((2 : ℝ)⁻¹ ^ l) else 0) ≤ 2 * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀) := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ κ with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) κ
  have hr1 : r ≤ 1 / 2 := by
    have : (2 : ℝ)⁻¹ ^ κ ≤ (2 : ℝ)⁻¹ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hκ
    rw [Real.rpow_one] at this
    rw [hr]
    linarith
  have hgeo : Summable fun l : ℕ => r ^ l :=
    summable_geometric_of_lt_one hr0 (by linarith)
  set f : ℕ → ℝ := fun l => if l₀ ≤ l then ampA ε κ ((2 : ℝ)⁻¹ ^ l) else 0 with hf
  have hf0 : ∀ l, 0 ≤ f l := fun l => by
    simp only [hf]
    split_ifs
    · exact ampA_nonneg_of hε (pow_nonneg (by norm_num) l)
    · exact le_rfl
  have hfs : Summable f := by
    refine (hgeo.mul_left ε).of_nonneg_of_le hf0 fun l => ?_
    simp only [hf]
    split_ifs
    · rw [ampA_two_inv_pow]
    · exact mul_nonneg hε (pow_nonneg hr0 l)
  rw [← hfs.sum_add_tsum_nat_add l₀]
  have h1 : ∑ i ∈ Finset.range l₀, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [hf]
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Finset.mem_range.1 hi) (not_lt.2 h)
  have h2 : (fun i => f (i + l₀)) = fun i => ε * r ^ l₀ * r ^ i := by
    funext i
    simp only [hf, le_add_iff_nonneg_left, zero_le, ite_true, ampA_two_inv_pow, pow_add]
    ring
  rw [h1, zero_add, h2, tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith),
    ampA_two_inv_pow]
  have hεr : 0 ≤ ε * r ^ l₀ := mul_nonneg hε (pow_nonneg hr0 _)
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ε * r ^ l₀ * (1 - r)⁻¹ ≤ ε * r ^ l₀ * 2 := mul_le_mul_of_nonneg_left hinv hεr
    _ = 2 * (ε * r ^ l₀) := by ring

namespace Construction

open InfiniteComp Colours

namespace Data

variable (D : Data)

/-! ### Displacement of the masked infinite product -/

/-- At a parameter where every factor of `g` of level `< l₀` is off, the colour maps of the
slots of level `< l₀` are the identity. -/
lemma colours_eq_id_of_lt {μ : ParamSpace} {g : Bool} {l₀ : ℕ}
    (hμ : ∀ i : FactorIndex, i.gen = g → i.l < l₀ → μ i = 0) {n : ℕ} (hn : slotLevel n < l₀)
    (x : R2) : D.colours μ g n x = x := by
  simp only [Data.colours, colourMap]
  rw [compList_map_eq_id]
  · rfl
  · intro i hi
    funext y
    have hm := mem_slotList.1 hi
    simp only [Data.K, hμ i hm.1 (by rw [slotList_level hi]; exact hn), D.fac_zero]
    rfl

/-- **Displacement of the masked infinite product.** If every factor of `g` of level `< l₀` is
off at `μ`, and `C₀ l ≤ A · ampA ε κ (2^{-l})`, then `fwdLim (colours μ g)` moves points by at
most `512 A · ampA ε κ (2^{-l₀})`. -/
theorem norm_fwdLim_colours_sub_le {μ : ParamSpace} {g : Bool} {l₀ : ℕ}
    (hμ : ∀ i : FactorIndex, i.gen = g → i.l < l₀ → μ i = 0)
    {ε κ A : ℝ} (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hA : 0 ≤ A)
    (hC₀ : ∀ l, D.C₀ l ≤ A * ampA ε κ ((2 : ℝ)⁻¹ ^ l)) (y : R2) :
    ‖fwdLim (D.colours μ g) y - y‖ ≤ 512 * A * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀) := by
  set a : ℕ → ℝ := fun l => if l₀ ≤ l then D.C₀ l else 0 with ha
  have ha0 : ∀ l, 0 ≤ a l := fun l => by
    simp only [ha]
    split_ifs
    · exact D.hC₀ l
    · exact le_rfl
  have has : Summable a :=
    D.hs₀.of_nonneg_of_le ha0 fun l => by
      simp only [ha]
      split_ifs
      · exact le_rfl
      · exact D.hC₀ l
  have hdisp : ∀ n x, ‖D.colours μ g n x - x‖ ≤ a (slotLevel n) := fun n x => by
    simp only [ha]
    split_ifs with hn
    · exact (D.hF μ).norm_colourMap_sub_le D.hC₀ g n x
    · rw [D.colours_eq_id_of_lt hμ (not_le.1 hn) x, sub_self, norm_zero]
  have h1 := norm_fwdLim_sub_le_tsum (D.nearIdSeq μ g) (fun n => a (slotLevel n))
    (fun n => ha0 _) (summable_comp_slotLevel ha0 has) hdisp y
  rw [tsum_comp_slotLevel ha0 has] at h1
  -- `∑' m, a (m + 5) ≤ ∑' a`
  have h2 : ∑' m, a (m + 5) ≤ ∑' l, a l := by
    rw [← has.sum_add_tsum_nat_add 5]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ha0 i)
  -- `∑' a ≤ A ∑_{l ≥ l₀} ampA ≤ 2 A ampA (2^{-l₀})`
  set b : ℕ → ℝ := fun l => if l₀ ≤ l then ampA ε κ ((2 : ℝ)⁻¹ ^ l) else 0 with hb
  have hb0 : ∀ l, 0 ≤ b l := fun l => by
    simp only [hb]
    split_ifs
    · exact ampA_nonneg_of hε (pow_nonneg (by norm_num) l)
    · exact le_rfl
  have hab : ∀ l, a l ≤ A * b l := fun l => by
    simp only [ha, hb]
    split_ifs
    · exact hC₀ l
    · rw [mul_zero]
  have hbs : Summable b := by
    have hr0 : 0 ≤ (2 : ℝ)⁻¹ ^ κ := Real.rpow_nonneg (by norm_num) κ
    have hr1 : (2 : ℝ)⁻¹ ^ κ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left ε).of_nonneg_of_le hb0 fun l => ?_
    simp only [hb]
    split_ifs
    · rw [ampA_two_inv_pow]
    · exact mul_nonneg hε (pow_nonneg hr0 l)
  have h3 : ∑' l, a l ≤ A * ∑' l, b l := by
    rw [← tsum_mul_left]
    exact has.tsum_le_tsum hab (hbs.mul_left A)
  have h4 : ∑' l, b l ≤ 2 * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀) := tsum_ampA_tail_le hε hκ l₀
  have h5 : A * ∑' l, b l ≤ A * (2 * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀)) :=
    mul_le_mul_of_nonneg_left h4 hA
  calc ‖fwdLim (D.colours μ g) y - y‖ ≤ 256 * ∑' m, a (m + 5) := h1
    _ ≤ 256 * (A * (2 * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀))) := by
        have := h2.trans (h3.trans h5)
        linarith
    _ = 512 * A * ampA ε κ ((2 : ℝ)⁻¹ ^ l₀) := by ring

/-- The rest mask `aboveMask g S (2k+1) ω` switches off every factor of `g` of level
`< o[k].l`. -/
lemma aboveMask_eq_zero_of_l_lt {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    {k : ℕ} (hk : k < (order g S).length) (ω : ParamSpace) (i : FactorIndex)
    (hl : i.l < ((order g S).get ⟨k, hk⟩).l) : aboveMask g S (2 * k + 1) ω i = 0 := by
  rw [aboveMask_eq_rank hS hk ω]
  exact mask_apply_of_not fun h => absurd (rank_lt_of_l_lt hl) (not_lt.2 h.2)

lemma dist_tproj_le_norm_sub (a b : R2) : dist (tproj a) (tproj b) ≤ ‖a - b‖ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- **`motion`** (the `FactorScheme` field, with `factor := D.fac`, `piece := D.piece`,
`order := order`, `pair := D.pair`, `motionC := M`), for any `M ≥ 512 A`. -/
theorem motion {ε κ A M : ℝ} (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hA : 0 ≤ A)
    (hC₀ : ∀ l, D.C₀ l ≤ A * ampA ε κ ((2 : ℝ)⁻¹ ^ l)) (hM : 512 * A ≤ M)
    (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g) (ω : ParamSpace) (x : R2)
    (k : ℕ) (hk : k < (order g S).length) :
    dist (tproj ((composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).toFun x))
      (((D.pair ω).sel g).torusMap (tproj x)) ≤ M * ampA ε κ ((order g S).get ⟨k, hk⟩).size := by
  rw [D.prefixList_eq_scheme g S ω k hk, ConservativeMap.torusMap_tproj,
    D.sel_toFun_eq_above_comp_prefix hS ω k, Function.comp_apply, prod_toFun,
    Function.comp_apply]
  set y := (composeList (D.prefixList g S ω k)).toFun x
  have hμ : ∀ i : FactorIndex, i.gen = g → i.l < ((order g S).get ⟨k, hk⟩).l →
      aboveMask g S (2 * k + 1) ω i = 0 := fun i _ hl => aboveMask_eq_zero_of_l_lt hS hk ω i hl
  have h1 := D.norm_fwdLim_colours_sub_le hμ hε hκ hA hC₀ y
  have hamp : 0 ≤ ampA ε κ ((order g S).get ⟨k, hk⟩).size :=
    ampA_nonneg_of hε (pow_nonneg (by norm_num) _)
  rw [dist_comm]
  refine (dist_tproj_le_norm_sub _ _).trans ?_
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right hM hamp

/-- **`factor_disp`** (the `FactorScheme` field, `motionC := M`), for any `M ≥ 512 A`. -/
theorem factor_disp {ε κ A M : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hC₀ : ∀ l, D.C₀ l ≤ A * ampA ε κ ((2 : ℝ)⁻¹ ^ l)) (hM : 512 * A ≤ M)
    (i : FactorIndex) (θ : FactorParam) (x : R2) :
    dist (tproj ((D.fac i θ).toFun x)) (tproj x) ≤ M * ampA ε κ i.size := by
  have hamp : 0 ≤ ampA ε κ i.size := ampA_nonneg_of hε (pow_nonneg (by norm_num) _)
  have hM0 : 0 ≤ M := by linarith
  refine (dist_tproj_le_norm_sub _ _).trans ?_
  by_cases hl : 5 ≤ i.l
  · have h1 : ‖(D.fac i θ).toFun x - x‖ ≤ D.C₀ i.l := (D.hF fun _ => θ).disp i hl x
    refine h1.trans ((hC₀ i.l).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hamp
  · rw [D.fac_low i θ (not_le.1 hl) x, sub_self, norm_zero]
    exact mul_nonneg hM0 hamp

/-! ### `partial_bound` -/

/-- `‖D (P_μ ∘ F₀)‖ ≤ exp (∑' c) · M` at every parameter `μ` (masked ones included). -/
theorem norm_fderiv_prod_le (μ : ParamSpace) (g : Bool) (x : R2) :
    ‖fderiv ℝ (D.prod μ g (D.F₀.sel g)).toFun x‖ ≤ Real.exp D.colSumC * D.baseM := by
  have hN := D.nearIdSeq μ g
  have hv : Differentiable ℝ (D.F₀.sel g).toFun :=
    (D.F₀.sel g).contDiff_toFun.differentiable (by norm_num)
  rw [prod_toFun, fderiv_comp x (hN.differentiable_fwdLim _) (hv x)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hN.norm_fderiv_fwdLim_le _)
    (D.baseM_spec g x).1 (norm_nonneg _) (Real.exp_pos _).le)

/-- Upper and lower derivative bounds for `P_μ ∘ F₀`, with `L = schemeL`, at every `μ`. -/
theorem prod_bound (μ : ParamSpace) (g : Bool) (q : Torus) (u : R2) :
    ‖(D.prod μ g (D.F₀.sel g)).derT q‖ ≤ D.schemeL ∧
      ‖u‖ ≤ D.schemeL * ‖(D.prod μ g (D.F₀.sel g)).derT q u‖ := by
  set h := D.prod μ g (D.F₀.sel g)
  have h0 : 0 ≤ Real.exp D.colSumC * D.baseM := mul_nonneg (Real.exp_pos _).le D.baseM_nonneg
  have hL : 2 * (Real.exp D.colSumC * D.baseM) ≤ D.schemeL :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨(h.norm_derT_le_of_bound (D.norm_fderiv_prod_le μ g) q).trans (by linarith), ?_⟩
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show ‖u‖ ≤ D.schemeL * ‖fderiv ℝ h.toFun x u‖
    have hinv : ‖fderiv ℝ h.invFun (h.toFun x)‖ ≤ D.schemeL :=
      (h.norm_inv_derT_le_of_bound (D.norm_fderiv_prod_le μ g) (tproj (h.toFun x))).trans hL
    have hu : fderiv ℝ h.invFun (h.toFun x) (fderiv ℝ h.toFun x u) = u := by
      have := congrArg (fun T : R2 →L[ℝ] R2 => T u) (h.fderiv_inv_comp x)
      simpa using this
    calc ‖u‖ = ‖fderiv ℝ h.invFun (h.toFun x) (fderiv ℝ h.toFun x u)‖ := by rw [hu]
      _ ≤ ‖fderiv ℝ h.invFun (h.toFun x)‖ * ‖fderiv ℝ h.toFun x u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ D.schemeL * ‖fderiv ℝ h.toFun x u‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- **`partial_bound`** (the `FactorScheme` field, with `L := D.schemeL`). -/
theorem partial_bound (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (k : ℕ) (hk : k < (order g S).length) (q : Torus) (u : R2) :
    ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).derT q‖ ≤ D.schemeL ∧
    ‖u‖ ≤ D.schemeL * ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω])).derT q u‖ := by
  rw [D.prefixList_eq_scheme g S ω k hk, D.derT_prefixList hS]
  exact D.prod_bound _ g q u

end Data

end Construction

end TorusEoA

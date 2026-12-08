import TorusEoA.Colours

/-!
# The construction: masks, the pair, the order, the pieces (T6, R3 helper C)

`T6_DESIGN.md`, §1 (rows `pair`, `sel_frozen`, `order`, `order_perm`, `piece`, `piece_frozen`,
`piece_gen`) and §4. Abstract in the factor family: `Construction.Data` packages the factors
`fac i θ : ConservativeMap`, the hypotheses `FactorHyp` at every parameter point (`Colours.lean`),
the summability and smallness of the bounds, `fac i 0 = id` (the masking trick), `fac i θ = id`
for `l < 5`, and the base pair `F₀`.

* `mask keep ω`: the parameters of the factors outside `keep` set to `0` (identity factors).
* `Data.prod ω g h₀`: the infinite product of the colour maps of generator `g` at `ω`, composed with
  `h₀` (`NearIdSeq.fwdLimCM`).
* `Data.pair ω = (prod (genMask true ω) true F₀.1, prod (genMask false ω) false F₀.2)`.
* `order g S`: the factors of `S` of generator `g`, sorted by `FactorIndex.rank`.
* `band g S i = 2 · #{chosen factors of smaller rank} + [i ∈ S]`: piece `k` keeps exactly the
  factors of generator `g` with band `2k` (the open rank interval between the `(k-1)`-th and the
  `k`-th chosen factor, outside `S`); the chosen factor `o[k]` has band `2k + 1`.
* `Data.piece g S k ω = prod (pieceMask g S k ω) g (F₀.sel g if k = 0, else id)`.
* Fields: `Data.sel_frozen`, `order_perm`, `Data.piece_frozen`, `Data.piece_gen` (all by the
  masking trick: everything reads `ω` only through a masked copy).
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace Construction

open InfiniteComp Colours

/-! ### Masks -/

/-- The parameter point with every factor outside `keep` switched off (parameter `0`). -/
def mask (keep : FactorIndex → Prop) [DecidablePred keep] (ω : ParamSpace) : ParamSpace :=
  fun i => if keep i then ω i else 0

lemma mask_congr {keep : FactorIndex → Prop} [DecidablePred keep] {ω ω' : ParamSpace}
    (h : ∀ i, keep i → ω i = ω' i) : mask keep ω = mask keep ω' := by
  funext i
  simp only [mask]
  split_ifs with hi
  · exact h i hi
  · rfl

lemma mask_apply_of {keep : FactorIndex → Prop} [DecidablePred keep] {ω : ParamSpace}
    {i : FactorIndex} (hi : keep i) : mask keep ω i = ω i := ite_eq_left_iff.2 fun h => absurd hi h

lemma mask_apply_of_not {keep : FactorIndex → Prop} [DecidablePred keep] {ω : ParamSpace}
    {i : FactorIndex} (hi : ¬keep i) : mask keep ω i = 0 := ite_eq_right_iff.2 fun h => absurd h hi

/-- The parameters of generator `g`. -/
def genMask (g : Bool) (ω : ParamSpace) : ParamSpace := mask (fun i => i.gen = g) ω

/-! ### Order and bands -/

/-- The chosen factors of generator `g`, sorted by rank. -/
def order (g : Bool) (S : Finset FactorIndex) : List FactorIndex :=
  (S.toList.filter fun i => i.gen = g).mergeSort fun i j => decide (i.rank ≤ j.rank)

theorem order_perm (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g) :
    (order g S).Nodup ∧ (order g S).toFinset = S := by
  have hp := List.mergeSort_perm (S.toList.filter fun i => i.gen = g)
    (fun i j => decide (i.rank ≤ j.rank))
  refine ⟨hp.nodup_iff.2 (S.nodup_toList.filter _), ?_⟩
  ext i
  simp only [order, List.mem_toFinset, hp.mem_iff, List.mem_filter, Finset.mem_toList,
    decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, hS i h⟩⟩

lemma mem_order {g : Bool} {S : Finset FactorIndex} {i : FactorIndex} :
    i ∈ order g S ↔ i ∈ S ∧ i.gen = g := by
  have hp := List.mergeSort_perm (S.toList.filter fun i => i.gen = g)
    (fun i j => decide (i.rank ≤ j.rank))
  simp only [order, hp.mem_iff, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]

/-- The order is strictly increasing in rank. -/
theorem pairwise_rank_order (g : Bool) (S : Finset FactorIndex) :
    (order g S).Pairwise fun i j => i.rank < j.rank := by
  have hs : (order g S).Pairwise fun i j => decide (i.rank ≤ j.rank) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hnd := (List.mergeSort_perm (S.toList.filter fun i => i.gen = g)
    (fun i j => decide (i.rank ≤ j.rank))).nodup_iff.2 (S.nodup_toList.filter _)
  refine (hs.and hnd).imp_of_mem fun {a b} ha hb h => ?_
  simp only [decide_eq_true_eq] at h
  rcases h.1.lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (rank_injective ((mem_order.1 ha).2.trans (mem_order.1 hb).2.symm) heq) h.2

/-- The number of chosen factors of smaller rank. -/
def before (g : Bool) (S : Finset FactorIndex) (i : FactorIndex) : ℕ :=
  (order g S).countP fun j => j.rank < i.rank

/-- The band of a factor: `2k` in the `k`-th gap between chosen factors, `2k + 1` for the `k`-th
chosen factor. -/
def band (g : Bool) (S : Finset FactorIndex) (i : FactorIndex) : ℕ :=
  2 * before g S i + if i ∈ S then 1 else 0

/-- The parameters of piece `k`: generator `g`, band `2k` (in particular outside `S`). -/
def pieceMask (g : Bool) (S : Finset FactorIndex) (k : ℕ) (ω : ParamSpace) : ParamSpace :=
  mask (fun i => i.gen = g ∧ band g S i = 2 * k) ω

lemma not_mem_of_band_even {g : Bool} {S : Finset FactorIndex} {i : FactorIndex} {k : ℕ}
    (h : band g S i = 2 * k) : i ∉ S := by
  intro hi
  simp only [band, hi, ite_true] at h
  omega

/-! ### The data and the construction -/

/-- **Abstract input of the construction**: the factor family with its hypotheses, and the base
pair. `FactorBounds.lean` supplies the concrete family. -/
structure Data where
  fac : FactorIndex → FactorParam → ConservativeMap
  C₀ : ℕ → ℝ
  C₁ : ℕ → ℝ
  C₂ : ℕ → ℝ
  hF : ∀ ω : ParamSpace,
    FactorHyp (fun i => (fac i (ω i)).toFun) (fun i => (fac i (ω i)).invFun) C₀ C₁ C₂
  hC₀ : ∀ l, 0 ≤ C₀ l
  hC₁ : ∀ l, 0 ≤ C₁ l
  hC₂ : ∀ l, 0 ≤ C₂ l
  hs₀ : Summable C₀
  hs₁ : Summable C₁
  hs₂ : Summable C₂
  hsmall : ∀ l, 5 ≤ l → C₀ l + C₁ l ≤ 1 / 2
  /-- The masking trick: parameter `0` gives the identity. -/
  fac_zero : ∀ i x, (fac i 0).toFun x = x
  /-- Factors of size exponent `< 5` are the identity. -/
  fac_low : ∀ i θ, i.l < 5 → ∀ x, (fac i θ).toFun x = x
  F₀ : ConservativePair

namespace Data

variable (D : Data)

/-- The lift of factor `i` at the parameter point `ω`. -/
def K (ω : ParamSpace) (i : FactorIndex) : R2 → R2 := (D.fac i (ω i)).toFun

/-- The colour maps of generator `g` at `ω`. -/
def colours (ω : ParamSpace) (g : Bool) : ℕ → R2 → R2 := colourMap (D.K ω) g

lemma nearIdSeq (ω : ParamSpace) (g : Bool) :
    NearIdSeq (D.colours ω g) (fun n => D.C₀ (slotLevel n) + D.C₁ (slotLevel n))
      (fun n => D.C₂ (slotLevel n)) :=
  (D.hF ω).nearIdSeq_colourMap D.hC₀ D.hC₁ D.hC₂ D.hs₀ D.hs₁ D.hs₂ g

/-- The infinite product of the colour maps of generator `g` at `ω` (finer levels last), composed
with `h₀`. -/
def prod (ω : ParamSpace) (g : Bool) (h₀ : ConservativeMap) : ConservativeMap :=
  (D.nearIdSeq ω g).fwdLimCM ((D.hF ω).nearIdInv_colourMap D.hsmall g)
    ((D.hF ω).contDiff_colourMap g) ((D.hF ω).abs_det_fderiv_colourMap g)
    ((D.hF ω).colourMap_add_lat g) h₀

lemma prod_toFun (ω : ParamSpace) (g : Bool) (h₀ : ConservativeMap) :
    (D.prod ω g h₀).toFun = fwdLim (D.colours ω g) ∘ h₀.toFun := rfl

/-- **The pair** `(P f₀, Q g₀)`. -/
def pair (ω : ParamSpace) : ConservativePair :=
  (D.prod (genMask true ω) true D.F₀.1, D.prod (genMask false ω) false D.F₀.2)

lemma pair_sel (ω : ParamSpace) (g : Bool) :
    (D.pair ω).sel g = D.prod (genMask g ω) g (D.F₀.sel g) := by
  cases g <;> rfl

/-- **`sel_frozen`**: generator `g` reads `ω` only through `genMask g ω`. -/
theorem sel_frozen (g : Bool) (ω ω' : ParamSpace) (h : ∀ i : FactorIndex, i.gen = g → ω i = ω' i) :
    tproj ∘ ((D.pair ω).sel g).toFun = tproj ∘ ((D.pair ω').sel g).toFun := by
  rw [pair_sel, pair_sel, genMask, genMask, mask_congr h]

/-- **Piece `k`** of generator `g` around `S`: the product over band `2k`, composed with the base
map for `k = 0`. -/
def piece (g : Bool) (S : Finset FactorIndex) (k : ℕ) (ω : ParamSpace) : ConservativeMap :=
  D.prod (pieceMask g S k ω) g (if k = 0 then D.F₀.sel g else ConservativeMap.id)

/-- **`piece_frozen`**: pieces do not read the parameters of `S`. -/
theorem piece_frozen (g : Bool) (S : Finset FactorIndex) (k : ℕ) (ω ω' : ParamSpace)
    (h : AgreeOff (↑S : Set FactorIndex) ω ω') : D.piece g S k ω = D.piece g S k ω' := by
  simp only [piece, pieceMask]
  rw [mask_congr fun i hi => h i (Finset.mem_coe.not.2 (not_mem_of_band_even hi.2))]

/-- **`piece_gen`**: pieces of `g` read only the parameters of `g`. -/
theorem piece_gen (g : Bool) (S : Finset FactorIndex) (k : ℕ) (ω ω' : ParamSpace)
    (h : ∀ i : FactorIndex, i.gen = g → ω i = ω' i) : D.piece g S k ω = D.piece g S k ω' := by
  simp only [piece, pieceMask]
  rw [mask_congr fun i hi => h i hi.1]

end Data

end Construction

end TorusEoA

import TorusEoA.Decomp

/-!
# The decomposition field `decomp` (T6): proof, and the prefix version

`T6_DESIGN.md`, §1 rows `decomp`, `motion`, `partial_bound`. Plan: end of `Decomp.lean`.

For a finite set `S` of factors of generator `g`, sorted by rank as `o = order g S` (`m` its
length), the factors of `g` are split by `band g S` into the bands `0, 1, …, 2m`: band `2k` is
piece `k`, band `2k + 1` is the chosen factor `o[k]`.

* `belowMask g S t ω`, `aboveMask g S t ω`: the parameters of the factors of `g` in the bands
  `< t`, resp. `≥ t`.
* `Data.chosenFac g S ω j`: the chosen factor `o[j]` at its parameter (the identity for `j ≥ m`).
* `Data.prefixList g S ω k`: the list `[piece 0, o[0], piece 1, …, o[k-1], piece k]`.
* `Data.prefixList_toFun`: the prefix is the generator truncated to the bands `< 2k + 1`,
  i.e. `D.prod (belowMask g S (2k+1) ω) g (F₀.sel g)` (for `k < m`: the factors of rank
  `< rank o[k]`, `belowMask_eq_rank`); hence the same `derT` and `torusMap`
  (`Data.derT_prefixList`, `Data.torusMap_prefixList`).
* `Data.sel_toFun_eq_above_comp_below`, `Data.sel_toFun_eq_above_comp_prefix`: the generator is
  the product over the bands `≥ t` (a `D.prod` with base `id`) after the product over the bands
  `< t`; for `t = 2k + 1`, `k < m`, the first keeps the factors of rank `≥ rank o[k]`
  (`aboveMask_eq_rank`), all of size exponent `≥ o[k].l` (`l_le_of_rank_le`).
* `Data.decomp`: the `FactorScheme` field (with `factor := D.fac`, `piece := D.piece`).
* `Data.prefixList_eq_scheme`: the lists in the fields `motion` and `partial_bound` are
  `prefixList`.

No commutation of factors is used: at a finite truncation `N` the forward product is the
rank-sorted composition of the factors (`fwd_colourMap_eq`), which is cut along the monotone
`band`; then `N → ∞` (`tendsto_compList_seq`).
-/

open Filter Topology Set

noncomputable section

namespace TorusEoA

namespace Construction

open InfiniteComp Colours

/-- **Band split below a threshold**: the composition of the factors of band `< B` is the
composition, over the bands `b < B` in increasing order, of the factors of band `b`. -/
lemma compList_band_split_lt {E ι : Type*} (band : ι → ℕ) (f : ι → E → E) (l : List ι)
    (hl : l.Pairwise fun i j => band i ≤ band j) (B : ℕ) :
    compList (l.map fun i => if band i < B then f i else id) =
      compList ((List.range B).map fun b =>
        compList (l.map fun i => if band i = b then f i else id)) := by
  induction B with
  | zero => exact compList_map_eq_id _ _ fun i _ => ite_eq_right (Nat.not_lt_zero _)
  | succ B ih =>
    rw [compList_cut band _ l hl B, List.range_succ, List.map_append, compList_append, ← ih]
    congr 1
    · simp only [List.map_cons, List.map_nil, compList_cons, compList_nil, Function.id_comp]
      refine compList_map_congr fun i _ => ?_
      by_cases h1 : band i = B
      · simp [h1]
      · by_cases h2 : B ≤ band i
        · simp only [h2, ite_true, h1, ite_false]
          rw [ite_eq_right (by omega)]
        · simp only [h2, ite_false, h1]
    · refine compList_map_congr fun i _ => ?_
      by_cases h : band i < B
      · simp only [h, ite_true, show band i < B + 1 by omega]
      · simp only [h, ite_false]

/-! ### Masks below and above a band threshold -/

/-- The parameters of the factors of generator `g` of band `< t`. -/
def belowMask (g : Bool) (S : Finset FactorIndex) (t : ℕ) (ω : ParamSpace) : ParamSpace :=
  mask (fun i => i.gen = g ∧ band g S i < t) ω

/-- The parameters of the factors of generator `g` of band `≥ t`. -/
def aboveMask (g : Bool) (S : Finset FactorIndex) (t : ℕ) (ω : ParamSpace) : ParamSpace :=
  mask (fun i => i.gen = g ∧ t ≤ band g S i) ω

lemma mem_of_band_odd {g : Bool} {S : Finset FactorIndex} {i : FactorIndex} {j : ℕ}
    (h : band g S i = 2 * j + 1) : i ∈ S := by
  by_contra hi
  simp only [band, hi, ite_false] at h
  omega

/-- A slot bound for the chosen factors. -/
lemma exists_slot_bound (S : Finset FactorIndex) : ∃ N₀, ∀ i ∈ S, i.slot < N₀ :=
  ⟨S.sup fun i => i.slot + 1, fun _i hi =>
    Nat.lt_of_succ_le (Finset.le_sup (f := fun i => i.slot + 1) hi)⟩

lemma pairwise_band_flat (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    (N : ℕ) : (flat g N).Pairwise fun i j => band g S i ≤ band g S j :=
  (pairwise_rank_flat g N).imp fun h => band_mono g S hS h

/-! ### Bands below `o[k]` are ranks below `o[k]` -/

/-- For `k < m`, the bands `< 2k + 1` are exactly the ranks `< rank o[k]`. -/
theorem band_lt_iff_rank_lt {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    {k : ℕ} (hk : k < (order g S).length) {i : FactorIndex} (hi : i.gen = g) :
    band g S i < 2 * k + 1 ↔ i.rank < ((order g S).get ⟨k, hk⟩).rank := by
  have ha : band g S (order g S)[k] = 2 * k + 1 := band_order_getElem g S k hk
  have hag : ((order g S)[k]).gen = g := (mem_order.1 (List.getElem_mem hk)).2
  simp only [List.get_eq_getElem]
  constructor
  · intro h
    by_contra hr
    rcases (not_lt.1 hr).lt_or_eq with hr | hr
    · have := band_mono g S hS hr
      omega
    · rw [rank_injective (hag.trans hi.symm) hr] at ha
      omega
  · intro hr
    have h1 := band_mono g S hS hr
    rcases (h1.trans_eq ha).lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (eq_order_getElem_of_band g S hS (mem_of_band_odd h2) hk h2 ▸ hr) (lt_irrefl _)

/-- For `k < m`, the prefix mask keeps the factors of `g` of rank `< rank o[k]`. -/
theorem belowMask_eq_rank {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    {k : ℕ} (hk : k < (order g S).length) (ω : ParamSpace) :
    belowMask g S (2 * k + 1) ω =
      mask (fun i => i.gen = g ∧ i.rank < ((order g S).get ⟨k, hk⟩).rank) ω := by
  funext i
  simp only [belowMask, mask]
  by_cases hi : i.gen = g
  · simp only [hi, true_and, band_lt_iff_rank_lt hS hk hi]
  · simp only [hi, false_and, ite_false]

/-- For `k < m`, the rest mask keeps the factors of `g` of rank `≥ rank o[k]`. -/
theorem aboveMask_eq_rank {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    {k : ℕ} (hk : k < (order g S).length) (ω : ParamSpace) :
    aboveMask g S (2 * k + 1) ω =
      mask (fun i => i.gen = g ∧ ((order g S).get ⟨k, hk⟩).rank ≤ i.rank) ω := by
  funext i
  simp only [aboveMask, mask]
  by_cases hi : i.gen = g
  · have := band_lt_iff_rank_lt hS hk hi
    simp only [hi, true_and, ← not_lt, this]
  · simp only [hi, false_and, ite_false]

/-- Factors of rank `≥ rank j` have size exponent `≥ j.l` (size `≤` that of `j`). -/
lemma l_le_of_rank_le {i j : FactorIndex} (h : j.rank ≤ i.rank) : j.l ≤ i.l :=
  not_lt.1 fun hl => absurd (rank_lt_of_l_lt hl) (not_lt.2 h)

namespace Data

variable (D : Data)

lemma K_belowMask {g : Bool} {S : Finset FactorIndex} {t : ℕ} {ω : ParamSpace}
    {i : FactorIndex} (hi : i.gen = g) :
    D.K (belowMask g S t ω) i = if band g S i < t then D.K ω i else id := by
  by_cases h : band g S i < t
  · rw [ite_eq_left h]
    simp only [Data.K, belowMask]
    rw [mask_apply_of (keep := fun i => i.gen = g ∧ band g S i < t) (ω := ω) ⟨hi, h⟩]
  · rw [ite_eq_right h]
    funext x
    simp only [Data.K, belowMask]
    rw [mask_apply_of_not (keep := fun i => i.gen = g ∧ band g S i < t) (ω := ω)
      fun h' => h h'.2, D.fac_zero]
    rfl

lemma K_aboveMask {g : Bool} {S : Finset FactorIndex} {t : ℕ} {ω : ParamSpace}
    {i : FactorIndex} (hi : i.gen = g) :
    D.K (aboveMask g S t ω) i = if t ≤ band g S i then D.K ω i else id := by
  by_cases h : t ≤ band g S i
  · rw [ite_eq_left h]
    simp only [Data.K, aboveMask]
    rw [mask_apply_of (keep := fun i => i.gen = g ∧ t ≤ band g S i) (ω := ω) ⟨hi, h⟩]
  · rw [ite_eq_right h]
    funext x
    simp only [Data.K, aboveMask]
    rw [mask_apply_of_not (keep := fun i => i.gen = g ∧ t ≤ band g S i) (ω := ω)
      fun h' => h h'.2, D.fac_zero]
    rfl

/-- The `j`-th chosen factor at its parameter (the identity for `j ≥ m`). -/
def chosenFac (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (j : ℕ) : ConservativeMap :=
  if h : j < (order g S).length then
    D.fac ((order g S).get ⟨j, h⟩) (ω ((order g S).get ⟨j, h⟩))
  else ConservativeMap.id

/-- Band `2j + 1` at a finite truncation past the slots of `S`: the chosen factor `o[j]`. -/
lemma compList_band_odd {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (j N : ℕ) (hN : ∀ i ∈ S, i.slot < N) :
    compList ((flat g N).map fun i => if band g S i = 2 * j + 1 then D.K ω i else id) =
      (D.chosenFac g S ω j).toFun := by
  by_cases hj : j < (order g S).length
  · rw [compList_single _ _ (nodup_flat g N) (order g S)[j]]
    · have ha : band g S (order g S)[j] = 2 * j + 1 := band_order_getElem g S j hj
      have haS := mem_order.1 (List.getElem_mem hj)
      simp only [ha, ite_true, chosenFac, hj, ↓reduceDIte, List.get_eq_getElem]
      by_cases hl : 5 ≤ (order g S)[j].l
      · rw [ite_eq_left (mem_flat.2 ⟨haS.2, hl, hN _ haS.1⟩)]
        rfl
      · rw [ite_eq_right fun h => hl (mem_flat.1 h).2.1]
        funext x
        exact (D.fac_low _ _ (by omega) x).symm
    · intro i _ hia
      exact ite_eq_right fun h => hia (eq_order_getElem_of_band g S hS (mem_of_band_odd h) hj h)
  · rw [compList_map_eq_id]
    · simp only [chosenFac, hj, ↓reduceDIte]
      rfl
    · intro i _
      refine ite_eq_right fun h => hj ?_
      have hiS := mem_of_band_odd h
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (mem_order.2 ⟨hiS, hS _ hiS⟩)
      rw [band_order_getElem g S k hk] at h
      have : k = j := by omega
      exact this ▸ hk

/-- The band maps at truncation `N`: piece `b/2` for even `b`, the chosen factor `o[b/2]`
for odd `b`. -/
def bandSeq (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (b N : ℕ) : R2 → R2 :=
  if b % 2 = 0 then fwd (D.colours (pieceMask g S (b / 2) ω) g) N
  else (D.chosenFac g S ω (b / 2)).toFun

/-- The band maps in the limit. -/
def bandLim (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (b : ℕ) : R2 → R2 :=
  if b % 2 = 0 then fwdLim (D.colours (pieceMask g S (b / 2) ω) g)
  else (D.chosenFac g S ω (b / 2)).toFun

/-- **Finite truncation**: past the slots of `S`, the product over the bands `< t` is the
composition of the band maps. -/
lemma fwd_belowMask {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (t N : ℕ) (hN : ∀ i ∈ S, i.slot < N) :
    fwd (D.colours (belowMask g S t ω) g) N =
      compList ((List.range t).map fun b => D.bandSeq g S ω b N) := by
  rw [Data.colours, fwd_colourMap_eq]
  rw [compList_map_congr (f' := fun i => if band g S i < t then D.K ω i else id)
    fun i hi => D.K_belowMask (mem_flat.1 hi).1]
  rw [compList_band_split_lt _ _ _ (pairwise_band_flat g S hS N)]
  refine compList_map_congr fun b _ => ?_
  by_cases hb : b % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
    simp only [bandSeq, hb, ite_true, show 2 * j / 2 = j by omega]
    rw [Data.colours, fwd_colourMap_eq]
    refine compList_map_congr fun i hi => ?_
    rw [D.K_pieceMask (mem_flat.1 hi).1]
  · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
    simp only [bandSeq, hb, ite_false, show (2 * j + 1) / 2 = j by omega]
    exact D.compList_band_odd hS ω j N hN

lemma tendstoUniformly_bandSeq (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (b : ℕ) :
    TendstoUniformly (fun N => D.bandSeq g S ω b N) (D.bandLim g S ω b) atTop := by
  by_cases hb : b % 2 = 0
  · simp only [bandSeq, bandLim, hb, ite_true]
    exact (D.nearIdSeq _ g).tendstoUniformly_fwd
  · simp only [bandSeq, bandLim, hb, ite_false]
    exact fun u hu => Eventually.of_forall fun _ _ => refl_mem_uniformity hu

lemma continuous_bandLim (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (b : ℕ) :
    Continuous (D.bandLim g S ω b) := by
  by_cases hb : b % 2 = 0
  · simp only [bandLim, hb, ite_true]
    exact (D.nearIdSeq _ g).differentiable_fwdLim.continuous
  · simp only [bandLim, hb, ite_false]
    exact (D.chosenFac g S ω (b / 2)).contDiff_toFun.continuous

/-- **The limit**: the infinite product over the bands `< t` is the composition of the band
maps. -/
theorem fwdLim_belowMask {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (t : ℕ) :
    fwdLim (D.colours (belowMask g S t ω) g) = compList ((List.range t).map (D.bandLim g S ω)) := by
  funext y
  obtain ⟨N₀, hN₀⟩ := exists_slot_bound S
  have h1 := (D.nearIdSeq (belowMask g S t ω) g).tendsto_fwd y
  have h2 := tendsto_compList_seq (fun b N => D.bandSeq g S ω b N) (D.bandLim g S ω)
    (List.range t) (fun b _ => D.tendstoUniformly_bandSeq g S ω b)
    (fun b _ => D.continuous_bandLim g S ω b) (tendsto_const_nhds (x := y))
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [D.fwd_belowMask hS ω t N fun i hi => lt_of_lt_of_le (hN₀ i hi) hN]

/-! ### The prefix lists -/

/-- The prefix `[piece 0, o[0], piece 1, …, o[k-1], piece k]` of the decomposition. -/
def prefixList (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ) :
    List ConservativeMap :=
  (List.range (k + 1)).flatMap fun k' =>
    if k' < k then [D.piece g S k' ω, D.chosenFac g S ω k'] else [D.piece g S k' ω]

lemma prefixList_eq (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ) :
    D.prefixList g S ω k =
      (List.range k).flatMap (fun k' => [D.piece g S k' ω, D.chosenFac g S ω k']) ++
        [D.piece g S k ω] := by
  rw [prefixList, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    ite_eq_right (lt_irrefl k)]
  congr 1
  exact List.flatMap_congr fun k' hk' => ite_eq_left (List.mem_range.1 hk')

lemma prefixList_succ (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ) :
    D.prefixList g S ω (k + 1) =
      D.prefixList g S ω k ++ [D.chosenFac g S ω k, D.piece g S (k + 1) ω] := by
  rw [prefixList_eq, prefixList_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma piece_toFun_succ (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ) :
    (D.piece g S (k + 1) ω).toFun = fwdLim (D.colours (pieceMask g S (k + 1) ω) g) := by
  simp only [Data.piece, prod_toFun, Nat.succ_ne_zero, ite_false]
  rfl

lemma piece_toFun_zero (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) :
    (D.piece g S 0 ω).toFun =
      fwdLim (D.colours (pieceMask g S 0 ω) g) ∘ (D.F₀.sel g).toFun := by
  simp only [Data.piece, prod_toFun, ite_true]

/-- The prefix as the composition of the band maps `< 2k + 1`, after the base map. -/
lemma prefixList_toFun_eq_bandLim (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ) :
    (composeList (D.prefixList g S ω k)).toFun =
      compList ((List.range (2 * k + 1)).map (D.bandLim g S ω)) ∘ (D.F₀.sel g).toFun := by
  induction k with
  | zero =>
    rw [composeList_toFun]
    simp only [prefixList, zero_add, List.range_one, List.flatMap_cons, List.flatMap_nil,
      lt_irrefl, ite_false, List.append_nil, List.map_cons, List.map_nil, compList_cons,
      compList_nil, Function.id_comp, mul_zero, piece_toFun_zero, bandLim, Nat.zero_mod,
      ite_true, Nat.zero_div]
  | succ k ih =>
    rw [prefixList_succ, composeList_toFun, List.map_append, compList_append,
      ← composeList_toFun (D.prefixList g S ω k), ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      List.range_succ (n := 2 * k + 1 + 1), List.range_succ (n := 2 * k + 1), List.map_append, List.map_append, compList_append, compList_append]
    simp only [List.map_cons, List.map_nil, compList_cons, compList_nil, Function.id_comp,
      piece_toFun_succ, bandLim, show (2 * k + 1) % 2 = 1 by omega,
      show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, one_ne_zero, ite_false, ite_true]
    rfl

/-- **The prefix version** (fields `motion`, `partial_bound`): pieces `0..k` and the chosen
factors `o[0..k-1]` compose to the generator truncated to the bands `< 2k + 1` (for `k < m`:
the factors of rank `< rank o[k]`, `belowMask_eq_rank`). -/
theorem prefixList_toFun {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (k : ℕ) :
    (composeList (D.prefixList g S ω k)).toFun =
      (D.prod (belowMask g S (2 * k + 1) ω) g (D.F₀.sel g)).toFun := by
  rw [prefixList_toFun_eq_bandLim, prod_toFun, D.fwdLim_belowMask hS]

/-- The prefix and the truncated generator have the same derivative on the torus (for
`partial_bound`). -/
theorem derT_prefixList {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (k : ℕ) :
    (composeList (D.prefixList g S ω k)).derT =
      (D.prod (belowMask g S (2 * k + 1) ω) g (D.F₀.sel g)).derT := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => simp only [ConservativeMap.derT_tproj, D.prefixList_toFun hS]

/-- The prefix and the truncated generator induce the same torus map. -/
theorem torusMap_prefixList {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (k : ℕ) :
    (composeList (D.prefixList g S ω k)).torusMap =
      (D.prod (belowMask g S (2 * k + 1) ω) g (D.F₀.sel g)).torusMap := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => simp only [ConservativeMap.torusMap_tproj, D.prefixList_toFun hS]

lemma genMask_eq_belowMask {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) : genMask g ω = belowMask g S (2 * (order g S).length + 1) ω := by
  funext i
  simp only [genMask, belowMask, mask]
  by_cases hi : i.gen = g
  · simp only [hi, band_lt g S hS i, and_self, ite_true]
  · simp only [hi, false_and, ite_false]

/-- The whole generator is the full prefix (`k = m`). -/
theorem sel_toFun_eq_prefixList {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) :
    ((D.pair ω).sel g).toFun = (composeList (D.prefixList g S ω (order g S).length)).toFun := by
  rw [D.prefixList_toFun hS, pair_sel, genMask_eq_belowMask hS]

/-- **`decomp`** (the `FactorScheme` field, with `factor := D.fac`, `piece := D.piece`,
`order := order`, `pair := D.pair`). -/
theorem decomp (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) :
    tproj ∘ ((D.pair ω).sel g).toFun =
      tproj ∘ (composeList ((List.range ((order g S).length + 1)).flatMap fun k =>
        if h : k < (order g S).length then
          [D.piece g S k ω, D.fac ((order g S).get ⟨k, h⟩) (ω ((order g S).get ⟨k, h⟩))]
        else [D.piece g S k ω])).toFun := by
  rw [D.sel_toFun_eq_prefixList hS, prefixList]
  congr 4
  funext k
  by_cases h : k < (order g S).length
  · simp only [h, ↓reduceDIte, ite_true, chosenFac]
  · simp only [h, ↓reduceDIte, ite_false]

/-- The lists in the fields `motion` and `partial_bound` are `prefixList`. -/
theorem prefixList_eq_scheme (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) (k : ℕ)
    (hk : k < (order g S).length) :
    ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [D.piece g S k' ω, D.fac ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [D.piece g S k' ω]) = D.prefixList g S ω k := by
  simp only [prefixList]
  congr 1
  funext k'
  by_cases h : k' < k
  · simp only [h, ↓reduceDIte, ite_true, chosenFac, lt_trans h hk]
  · simp only [h, ↓reduceDIte, ite_false]

/-! ### The generator as the product above a threshold after the product below -/

lemma fwd_genMask_eq {g : Bool} {S : Finset FactorIndex} (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (t N : ℕ) :
    fwd (D.colours (genMask g ω) g) N =
      fwd (D.colours (aboveMask g S t ω) g) N ∘ fwd (D.colours (belowMask g S t ω) g) N := by
  simp only [Data.colours, fwd_colourMap_eq]
  rw [compList_cut _ _ _ (pairwise_band_flat g S hS N) t]
  congr 1
  · refine compList_map_congr fun i hi => ?_
    rw [D.K_aboveMask (mem_flat.1 hi).1, D.K_genMask (mem_flat.1 hi).1]
  · refine compList_map_congr fun i hi => ?_
    rw [D.K_belowMask (mem_flat.1 hi).1, D.K_genMask (mem_flat.1 hi).1]

/-- **The rest of the generator**: for every band threshold `t`, the generator is the product
over the bands `≥ t` (base map `id`) after the product over the bands `< t` (base map
`F₀.sel g`). With `t = 2k + 1` and `prefixList_toFun`, the second map is the prefix up to
piece `k`. -/
theorem sel_toFun_eq_above_comp_below {g : Bool} {S : Finset FactorIndex}
    (hS : ∀ i ∈ S, i.gen = g) (ω : ParamSpace) (t : ℕ) :
    ((D.pair ω).sel g).toFun =
      (D.prod (aboveMask g S t ω) g ConservativeMap.id).toFun ∘
        (D.prod (belowMask g S t ω) g (D.F₀.sel g)).toFun := by
  rw [pair_sel, prod_toFun, prod_toFun, prod_toFun]
  funext x
  simp only [Function.comp_apply]
  set y := (D.F₀.sel g).toFun x
  show fwdLim _ y = fwdLim _ (fwdLim _ y)
  have h1 := (D.nearIdSeq (genMask g ω) g).tendsto_fwd y
  have h2 := (D.nearIdSeq (aboveMask g S t ω) g).tendstoUniformly_fwd.tendsto_comp
    (D.nearIdSeq (aboveMask g S t ω) g).differentiable_fwdLim.continuous.continuousAt
    ((D.nearIdSeq (belowMask g S t ω) g).tendsto_fwd y)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 2 with N
  rw [D.fwd_genMask_eq hS ω t N]
  rfl

/-- The prefix form used by `motion`: the generator is the product above `2k + 1` after the
prefix up to piece `k`. -/
theorem sel_toFun_eq_above_comp_prefix {g : Bool} {S : Finset FactorIndex}
    (hS : ∀ i ∈ S, i.gen = g) (ω : ParamSpace) (k : ℕ) :
    ((D.pair ω).sel g).toFun =
      (D.prod (aboveMask g S (2 * k + 1) ω) g ConservativeMap.id).toFun ∘
        (composeList (D.prefixList g S ω k)).toFun := by
  rw [D.prefixList_toFun hS, D.sel_toFun_eq_above_comp_below hS]

end Data

end Construction

end TorusEoA

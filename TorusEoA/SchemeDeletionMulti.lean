import TorusEoA.DeleteMargin
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Multi-factor `lem:delete` and measurability of jets

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, `lem:delete`
(L503–525) with several chosen factors at once, and the Borel measurability of jets in the
parameters (L1072).

## Multi-factor deletion

`S` is a finite set of chosen factors, of either generator. Every use of a generator `g` along a
signed word is expanded around the chosen factors of `g` (`chosenOf S g`, `decomp`):
`piece₀, K_{o₀}, piece₁, …, piece_m` for a forward use (`expF`), the inverses in reverse order
for an inverse use (`letterExp`, `invRev`). Pieces are retained, chosen-factor occurrences are
marked for deletion except the designated one (L514–521).

* `delete_pointwise_multi`: if every non-designated chosen-factor occurrence has its actual input
  (`inputAt`) farther than `4s` from its centre (`LetterFar`), the path jet is
  `V (K_i^{±1} (U j))`, with `U = multiU`, `V = multiV` built from pieces only.
* `multiU_eq`, `multiV_eq`: `U` and `V` are frozen off all of `S`, as conservative maps. This
  uses the new field `FactorScheme.piece_gen`.
* `delete_pointwise_multi_none`, `multiW_eq`: a path without designated occurrence has the
  frozen jet of `multiW`.
* `delete_pointwise_multi_of_far`, `delete_pointwise_multi_none_of_far`: the same under the
  per-factor margin `4s + 2 C a_s` on the endpoint in the positive direction `chiS`
  (`letterFar_of_chi`, from `motion` and `factor_disp`).

## Measurability

`measurable_signedCM_torusMap`, `measurable_signedCM_derT`: for a signed word `w` and a start
`q`, the endpoint and the derivative along `w` are measurable in `ω`. The proof combines
continuity in the point and measurability in `ω` (`measurable_uncurry_of_continuous_of_measurable`)
with the fields `measurable_toFun`, `measurable_derT`, `measurable_inv_toFun` and
`measurable_inv_derT`.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

open Deletion ConservativeMap

namespace FactorScheme

variable (Sc : FactorScheme)

/-! ### Measurability of jets in the parameters (L1072) -/

theorem measurable_sel_torusMap (g : Bool) (q : Torus) :
    Measurable fun ω => ((Sc.pair ω).sel g).torusMap q := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact continuous_tproj.measurable.comp (Sc.measurable_toFun g x)

theorem measurable_letterCM_torusMap (a : Bool × Bool) (q : Torus) :
    Measurable fun ω => ((Sc.pair ω).letterCM a).torusMap q := by
  obtain ⟨g, s⟩ := a
  cases s
  · induction q using QuotientAddGroup.induction_on with
    | H x => exact continuous_tproj.measurable.comp (Sc.measurable_inv_toFun g x)
  · exact Sc.measurable_sel_torusMap g q

theorem measurable_letterCM_derT (a : Bool × Bool) (q : Torus) :
    Measurable fun ω => ((Sc.pair ω).letterCM a).derT q := by
  obtain ⟨g, s⟩ := a
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    cases s
    · exact Sc.measurable_inv_derT g x
    · exact Sc.measurable_derT g x

/-- **The endpoint of a signed word is measurable in the parameters.** -/
theorem measurable_signedCM_torusMap (w : List (Bool × Bool)) (q : Torus) :
    Measurable fun ω => ((Sc.pair ω).signedCM w).torusMap q := by
  induction w generalizing q with
  | nil =>
    simp only [ConservativePair.signedCM, torusMap_id_sd]
    exact measurable_const
  | cons a w ih =>
    have hj : Measurable (Function.uncurry fun (p : Torus) (ω : ParamSpace) =>
        ((Sc.pair ω).signedCM w).torusMap p) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => ((Sc.pair ω).signedCM w).continuous_torusMap) ih
    have := hj.comp ((Sc.measurable_letterCM_torusMap a q).prodMk measurable_id)
    simpa [Function.comp_def, ConservativePair.torusMap_signedCM_cons] using this

/-- **The derivative along a signed word is measurable in the parameters.** -/
theorem measurable_signedCM_derT (w : List (Bool × Bool)) (q : Torus) :
    Measurable fun ω => ((Sc.pair ω).signedCM w).derT q := by
  induction w generalizing q with
  | nil =>
    simp only [ConservativePair.signedCM, derT_id_sd]
    exact measurable_const
  | cons a w ih =>
    have hj : Measurable (Function.uncurry fun (p : Torus) (ω : ParamSpace) =>
        ((Sc.pair ω).signedCM w).derT p) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => ((Sc.pair ω).signedCM w).continuous_derT) ih
    have h1 := hj.comp ((Sc.measurable_letterCM_torusMap a q).prodMk measurable_id)
    have h2 := Sc.measurable_letterCM_derT a q
    have hc : Continuous fun p : (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2) => p.1.comp p.2 :=
      continuous_fst.clm_comp continuous_snd
    have := hc.measurable.comp (h1.prodMk h2)
    convert this using 1
    funext ω
    simp only [Function.comp_apply, Function.uncurry_apply_pair, _root_.id,
      ConservativePair.signedCM, derT_comp_sd]

end FactorScheme

/-! ### Marked maps -/

/-- A list of marked maps as a marked path of steps. -/
noncomputable def toMarked (l : List (Bool × ConservativeMap)) : TMarked :=
  l.map fun p => (p.1, p.2.toStep)

/-- The retained maps of a list of marked maps. -/
def kept (l : List (Bool × ConservativeMap)) : List ConservativeMap :=
  (l.filter (·.1)).map Prod.snd

/-- Invert every map (keeping its mark) and reverse the order. -/
def invRev (l : List (Bool × ConservativeMap)) : List (Bool × ConservativeMap) :=
  (l.map fun p => (p.1, p.2.inv)).reverse

lemma toMarked_append (a b : List (Bool × ConservativeMap)) :
    toMarked (a ++ b) = toMarked a ++ toMarked b := List.map_append

lemma kept_append (a b : List (Bool × ConservativeMap)) : kept (a ++ b) = kept a ++ kept b := by
  simp [kept, List.filter_append]

lemma kept_invRev (l : List (Bool × ConservativeMap)) :
    kept (invRev l) = ((kept l).map ConservativeMap.inv).reverse := by
  simp [kept, invRev, List.filter_reverse, List.filter_map, List.map_reverse, List.map_map,
    Function.comp_def]

lemma invRev_append (a b : List (Bool × ConservativeMap)) :
    invRev (a ++ b) = invRev b ++ invRev a := by
  simp [invRev]

lemma invRev_map_snd (l : List (Bool × ConservativeMap)) :
    (invRev l).map Prod.snd = ((l.map Prod.snd).map ConservativeMap.inv).reverse := by
  simp [invRev, List.map_reverse, List.map_map, Function.comp_def]

lemma kept_cons_true (f : ConservativeMap) (l : List (Bool × ConservativeMap)) :
    kept ((true, f) :: l) = f :: kept l := by
  simp [kept]

lemma composeList_cons (a : ConservativeMap) (l : List ConservativeMap) :
    composeList (a :: l) = (composeList l).comp a := rfl

theorem run_toMarked (j : TJet) (l : List (Bool × ConservativeMap)) :
    run j (toMarked l) = (composeList (l.map Prod.snd)).toStep.act j := by
  rw [← run_map_toStep]
  exact run_congr_marks j (by simp [toMarked, Function.comp_def])

theorem compareRun_toMarked (j : TJet) (l : List (Bool × ConservativeMap)) :
    compareRun j (toMarked l) = (composeList (kept l)).toStep.act j := by
  rw [compareRun_eq_run_filter]
  have : (toMarked l).filter (·.1) = toMarked (l.filter (·.1)) := by
    simp [toMarked, List.filter_map, Function.comp_def]
  rw [this, run_toMarked]
  rfl

theorem toStep_composeList_append (A B : List ConservativeMap) :
    (composeList (A ++ B)).toStep = (composeList B).toStep.comp (composeList A).toStep := by
  induction A with
  | nil => rw [List.nil_append, composeList, toStep_id]; rfl
  | cons a A ih => rw [List.cons_append, composeList, composeList, toStep_comp, ih, toStep_comp]; rfl

theorem toStep_composeList_inv_rev (L : List ConservativeMap) :
    (composeList ((L.map ConservativeMap.inv).reverse)).toStep = (composeList L).inv.toStep := by
  induction L with
  | nil => rw [List.map_nil, List.reverse_nil, composeList, toStep_id, toStep_inv_id]
  | cons a L ih =>
    rw [List.map_cons, List.reverse_cons, toStep_composeList_append, ih]
    show (composeList [a.inv]).toStep.comp _ = ((composeList L).comp a).inv.toStep
    rw [toStep_inv_comp]
    simp only [composeList, toStep_comp, toStep_id]
    rfl

lemma torusMap_composeList_cons (a : ConservativeMap) (l : List ConservativeMap) (q : Torus) :
    (composeList (a :: l)).torusMap q = (composeList l).torusMap (a.torusMap q) :=
  torusMap_comp_sd _ _ q

lemma torusMap_composeList_append (A B : List ConservativeMap) (q : Torus) :
    (composeList (A ++ B)).torusMap q = (composeList B).torusMap ((composeList A).torusMap q) := by
  induction A generalizing q with
  | nil => rw [List.nil_append, composeList, torusMap_id_sd]
  | cons a A ih => rw [List.cons_append, torusMap_composeList_cons, ih, torusMap_composeList_cons]

lemma torusMap_composeList_inv_cons (a : ConservativeMap) (l : List ConservativeMap)
    (q : Torus) :
    (composeList (a :: l)).inv.torusMap q = a.inv.torusMap ((composeList l).inv.torusMap q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma torusMap_composeList_inv_nil (q : Torus) : (composeList []).inv.torusMap q = q := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma torusMap_composeList_inv_append (A B : List ConservativeMap) (q : Torus) :
    (composeList (A ++ B)).inv.torusMap q =
      (composeList A).inv.torusMap ((composeList B).inv.torusMap q) := by
  induction A generalizing q with
  | nil => rw [List.nil_append, torusMap_composeList_inv_nil]
  | cons a A ih =>
    rw [List.cons_append, torusMap_composeList_inv_cons, ih, torusMap_composeList_inv_cons]

/-! ### Expansions along an ordered list of chosen factors -/

/-- The maps `P k, K f₀, P (k+1), K f₁, …` along the factors `o` (without the final piece). -/
def expMaps (P : ℕ → ConservativeMap) (Kf : FactorIndex → ConservativeMap) :
    List FactorIndex → ℕ → List ConservativeMap
  | [], _ => []
  | f :: o, k => P k :: Kf f :: expMaps P Kf o (k + 1)

/-- The same with marks: pieces `true`, the factor `f` marked `m f`. -/
def expPre (P : ℕ → ConservativeMap) (Kf : FactorIndex → ConservativeMap)
    (m : FactorIndex → Bool) : List FactorIndex → ℕ → List (Bool × ConservativeMap)
  | [], _ => []
  | f :: o, k => (true, P k) :: (m f, Kf f) :: expPre P Kf m o (k + 1)

section Exp

variable (P : ℕ → ConservativeMap) (Kf : FactorIndex → ConservativeMap) (m : FactorIndex → Bool)

lemma expPre_map_snd (o : List FactorIndex) (k : ℕ) :
    (expPre P Kf m o k).map Prod.snd = expMaps P Kf o k := by
  induction o generalizing k with
  | nil => rfl
  | cons f o ih => simp [expPre, expMaps, ih]

lemma expMaps_append (o₁ o₂ : List FactorIndex) (k : ℕ) :
    expMaps P Kf (o₁ ++ o₂) k = expMaps P Kf o₁ k ++ expMaps P Kf o₂ (k + o₁.length) := by
  induction o₁ generalizing k with
  | nil => rfl
  | cons f o ih =>
    simp only [List.cons_append, expMaps, ih, List.length_cons]
    simp [Nat.add_right_comm, Nat.add_assoc]

lemma expPre_append (o₁ o₂ : List FactorIndex) (k : ℕ) :
    expPre P Kf m (o₁ ++ o₂) k = expPre P Kf m o₁ k ++ expPre P Kf m o₂ (k + o₁.length) := by
  induction o₁ generalizing k with
  | nil => rfl
  | cons f o ih =>
    simp only [List.cons_append, expPre, ih, List.length_cons]
    simp [Nat.add_right_comm, Nat.add_assoc]

lemma expPre_congr_mark {m' : FactorIndex → Bool} (o : List FactorIndex) (k : ℕ)
    (h : ∀ f ∈ o, m f = m' f) : expPre P Kf m o k = expPre P Kf m' o k := by
  induction o generalizing k with
  | nil => rfl
  | cons f o ih =>
    simp only [expPre]
    rw [h f List.mem_cons_self, ih _ fun f' hf' => h f' (List.mem_cons_of_mem _ hf')]

lemma kept_expPre_false (o : List FactorIndex) (k : ℕ) :
    kept (expPre P Kf (fun _ => false) o k) = (List.range' k o.length).map P := by
  induction o generalizing k with
  | nil => rfl
  | cons f o ih =>
    rw [List.length_cons, List.range'_succ, List.map_cons, ← ih]
    simp [kept, expPre]

lemma flatMap_range_eq (L : List FactorIndex) (n : ℕ) (hn : n ≤ L.length) :
    (List.range n).flatMap (fun k =>
      if h : k < L.length then [P k, Kf (L.get ⟨k, h⟩)] else [P k]) =
      expMaps P Kf (L.take n) 0 := by
  induction n with
  | zero => simp [expMaps]
  | succ n ih =>
    have hn' : n < L.length := hn
    rw [List.range_succ, List.flatMap_append, ih hn'.le, List.take_add_one,
      List.getElem?_eq_getElem hn', Option.toList_some, expMaps_append, List.length_take,
      min_eq_left hn'.le]
    simp [hn', expMaps]

lemma flatMap_range_motion (L : List FactorIndex) (r : ℕ) (hr : r < L.length) (n : ℕ)
    (hn : n ≤ r) :
    (List.range n).flatMap (fun k' =>
      if h : k' < r then [P k', Kf (L.get ⟨k', lt_trans h hr⟩)] else [P k']) =
      expMaps P Kf (L.take n) 0 := by
  induction n with
  | zero => simp [expMaps]
  | succ n ih =>
    have hn' : n < r := hn
    have hnL : n < L.length := lt_trans hn' hr
    rw [List.range_succ, List.flatMap_append, ih hn'.le, List.take_add_one,
      List.getElem?_eq_getElem hnL, Option.toList_some, expMaps_append, List.length_take,
      min_eq_left hnL.le]
    simp [hn', expMaps]

lemma toFun_composeList_append (A B : List ConservativeMap) :
    (composeList (A ++ B)).toFun = (composeList B).toFun ∘ (composeList A).toFun := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    show (composeList (A ++ B)).toFun ∘ a.toFun = _
    rw [ih]
    rfl

end Exp

namespace FactorScheme

variable (Sc : FactorScheme)

/-- The chosen factors of generator `g`. -/
def chosenOf (S : Finset FactorIndex) (g : Bool) : Finset FactorIndex := S.filter (·.gen = g)

lemma chosenOf_gen (S : Finset FactorIndex) (g : Bool) : ∀ i ∈ chosenOf S g, i.gen = g := by
  intro i hi
  exact (Finset.mem_filter.mp hi).2

/-- The order of the chosen factors of `g` along `g`. -/
noncomputable abbrev ord (S : Finset FactorIndex) (g : Bool) : List FactorIndex :=
  Sc.order g (chosenOf S g)

/-- The pieces of `g` around its chosen factors. -/
noncomputable abbrev pc (S : Finset FactorIndex) (ω : ParamSpace) (g : Bool) :
    ℕ → ConservativeMap := fun k => Sc.piece g (chosenOf S g) k ω

/-- The factors at the parameters `ω`. -/
noncomputable abbrev kf (ω : ParamSpace) : FactorIndex → ConservativeMap :=
  fun f => Sc.factor f (ω f)

/-- **Forward expansion** of a use of `g` around all chosen factors of `g`, marks `m`. -/
noncomputable def expF (S : Finset FactorIndex) (ω : ParamSpace) (g : Bool)
    (m : FactorIndex → Bool) : List (Bool × ConservativeMap) :=
  expPre (Sc.pc S ω g) (Sc.kf ω) m (Sc.ord S g) 0 ++ [(true, Sc.pc S ω g (Sc.ord S g).length)]

/-- **Expansion of a signed letter** around `S`: forward, or inverted and reversed. -/
noncomputable def letterExp (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) : List (Bool × ConservativeMap) :=
  if a.2 then Sc.expF S ω a.1 m else invRev (Sc.expF S ω a.1 m)

theorem expandList_eq (S : Finset FactorIndex) (ω : ParamSpace) (g : Bool) :
    Sc.expandList g (chosenOf S g) ω =
      expMaps (Sc.pc S ω g) (Sc.kf ω) (Sc.ord S g) 0 ++ [Sc.pc S ω g (Sc.ord S g).length] := by
  unfold expandList
  rw [List.range_succ, List.flatMap_append,
    flatMap_range_eq (Sc.pc S ω g) (Sc.kf ω) _ _ le_rfl, List.take_length]
  simp

theorem expF_map_snd (S : Finset FactorIndex) (ω : ParamSpace) (g : Bool)
    (m : FactorIndex → Bool) :
    (Sc.expF S ω g m).map Prod.snd = Sc.expandList g (chosenOf S g) ω := by
  rw [expandList_eq, expF, List.map_append, expPre_map_snd]
  rfl

/-- A list of marked maps with the maps of the expansion of `g` runs as the letter `(g, s)`. -/
theorem run_of_map_snd (S : Finset FactorIndex) (ω : ParamSpace) (g s : Bool)
    (l : List (Bool × ConservativeMap)) (hl : l.map Prod.snd = Sc.expandList g (chosenOf S g) ω)
    (J : TJet) :
    run J (toMarked (if s then l else invRev l)) = ((Sc.pair ω).letterCM (g, s)).toStep.act J := by
  cases s
  · show run J (toMarked (invRev l)) = ((Sc.pair ω).sel g).inv.toStep.act J
    rw [run_toMarked, toStep_eq_of_tproj (tproj_inv_of_tproj
      (Sc.decomp g (chosenOf S g) (chosenOf_gen S g) ω))]
    change _ = (composeList (Sc.expandList g (chosenOf S g) ω)).inv.toStep.act J
    rw [invRev_map_snd, hl, toStep_composeList_inv_rev]
  · show run J (toMarked l) = ((Sc.pair ω).sel g).toStep.act J
    rw [run_toMarked, hl, Sc.toStep_sel_eq_expandList g _ (chosenOf_gen S g) ω]

theorem run_letterExp (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) (J : TJet) :
    run J (toMarked (Sc.letterExp S ω a m)) = ((Sc.pair ω).letterCM a).toStep.act J :=
  Sc.run_of_map_snd S ω a.1 a.2 _ (Sc.expF_map_snd S ω a.1 m) J

/-- The expanded path with every chosen-factor occurrence marked for deletion. -/
noncomputable def pathExp (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) :
    List (Bool × ConservativeMap) :=
  w.flatMap fun a => Sc.letterExp S ω a (fun _ => false)

theorem run_pathExp (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (J : TJet) :
    run J (toMarked (Sc.pathExp S ω w)) = ((Sc.pair ω).signedCM w).toStep.act J := by
  induction w generalizing J with
  | nil =>
    show J = _
    rw [ConservativePair.signedCM, toStep_id, one_act]
  | cons a w ih =>
    rw [pathExp, List.flatMap_cons, toMarked_append, run_append, run_letterExp]
    rw [pathExp] at ih
    rw [ih, ConservativePair.signedCM, toStep_comp, comp_act]

/-! ### Safety: every deleted occurrence is far from its centre at its actual input -/

lemma torusMap_composeList_nil (q : Torus) : (composeList []).torusMap q = q := torusMap_id_sd q

theorem safe_expPre (ω : ParamSpace) (P : ℕ → ConservativeMap) (m : FactorIndex → Bool)
    (o : List FactorIndex) (k : ℕ) (J : TJet)
    (h : ∀ r (hr : r < o.length), m o[r] = false →
      4 * o[r].size < dist ((composeList (expMaps P (Sc.kf ω) (o.take r) k ++ [P (k + r)])).torusMap
        J.1) (tproj o[r].centre)) :
    Safe J (toMarked (expPre P (Sc.kf ω) m o k)) := by
  induction o generalizing k J with
  | nil => trivial
  | cons f o ih =>
    refine ⟨fun h => by simp at h, fun hf => ?_, ?_⟩
    · have := h 0 (by simp) hf
      simp only [List.take_zero, expMaps, List.nil_append, Nat.add_zero,
        List.getElem_cons_zero, torusMap_composeList_cons, torusMap_composeList_nil] at this
      exact Sc.factor_act_of_far f (ω f) _ this
    · refine ih (k + 1) _ fun r hr hr' => ?_
      have := h (r + 1) (by simp; omega) (by simpa using hr')
      simp only [List.take_succ_cons, expMaps, List.cons_append, torusMap_composeList_cons,
        List.getElem_cons_succ] at this
      rw [show k + 1 + r = k + (r + 1) by omega]
      exact this

theorem safe_invRev_expPre (ω : ParamSpace) (P : ℕ → ConservativeMap) (m : FactorIndex → Bool)
    (o : List FactorIndex) (k : ℕ) (J : TJet)
    (h : ∀ r (hr : r < o.length), m o[r] = false →
      4 * o[r].size < dist ((composeList (expMaps P (Sc.kf ω) (o.drop (r + 1)) (k + r + 1))).inv.torusMap
        J.1) (tproj o[r].centre)) :
    Safe J (toMarked (invRev (expPre P (Sc.kf ω) m o k))) := by
  induction o generalizing k J with
  | nil => trivial
  | cons f o ih =>
    have hsplit : invRev (expPre P (Sc.kf ω) m (f :: o) k) =
        invRev (expPre P (Sc.kf ω) m o (k + 1)) ++ [(m f, (Sc.kf ω f).inv), (true, (P k).inv)] := by
      simp [expPre, invRev]
    rw [hsplit, toMarked_append]
    refine safe_append' _ _ _ (ih (k + 1) J fun r hr hr' => ?_) ?_
    · have := h (r + 1) (by simp; omega) (by simpa using hr')
      simp only [List.drop_succ_cons, List.getElem_cons_succ] at this
      rw [show k + 1 + r + 1 = k + (r + 1) + 1 by omega]
      exact this
    · rw [run_toMarked, invRev_map_snd, expPre_map_snd, toStep_composeList_inv_rev]
      refine ⟨fun hf => ?_, fun h => by simp at h, trivial⟩
      have := h 0 (by simp) hf
      simp only [List.drop_succ_cons, List.drop_zero, Nat.add_zero, List.getElem_cons_zero] at this
      exact Sc.factorS_act_of_far f ω false _ this

/-- The actual input to the `r`-th chosen factor of a use of the signed letter `a` from `y`:
for a forward use, the image of `y` under the part of the expansion before `K_r`; for an
inverse use, the image under the inverse of the part after `K_r`. -/
noncomputable def inputAt (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool) (r : ℕ)
    (y : Torus) : Torus :=
  if a.2 then
    (composeList (expMaps (Sc.pc S ω a.1) (Sc.kf ω) ((Sc.ord S a.1).take r) 0 ++
      [Sc.pc S ω a.1 r])).torusMap y
  else
    (composeList (expMaps (Sc.pc S ω a.1) (Sc.kf ω) ((Sc.ord S a.1).drop (r + 1)) (r + 1) ++
      [Sc.pc S ω a.1 (Sc.ord S a.1).length])).inv.torusMap y

/-- Every chosen-factor occurrence of the letter `a` from `y` with mark `false` has its actual
input farther than `4s` from its centre. -/
def LetterFar (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) (y : Torus) : Prop :=
  ∀ r (hr : r < (Sc.ord S a.1).length), m (Sc.ord S a.1)[r] = false →
    4 * (Sc.ord S a.1)[r].size < dist (Sc.inputAt S ω a r y) (tproj (Sc.ord S a.1)[r].centre)

theorem safe_letterExp (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) (J : TJet) (h : Sc.LetterFar S ω a m J.1) :
    Safe J (toMarked (Sc.letterExp S ω a m)) := by
  obtain ⟨g, s⟩ := a
  cases s
  · show Safe J (toMarked (invRev (Sc.expF S ω g m)))
    rw [expF, invRev_append, toMarked_append,
      show invRev [(true, Sc.pc S ω g (Sc.ord S g).length)] =
        [(true, (Sc.pc S ω g (Sc.ord S g).length).inv)] from rfl]
    refine ⟨fun h => by simp at h, ?_⟩
    refine Sc.safe_invRev_expPre ω _ m _ 0 _ fun r hr hr' => ?_
    have := h r hr hr'
    simp only [inputAt, Bool.false_eq_true, ite_false, torusMap_composeList_inv_append,
      torusMap_composeList_inv_cons, torusMap_composeList_inv_nil] at this
    simp only [Nat.zero_add]
    exact this
  · show Safe J (toMarked (Sc.expF S ω g m))
    rw [expF, toMarked_append]
    refine safe_append' _ _ _ (Sc.safe_expPre ω _ m _ 0 J fun r hr hr' => ?_)
      ⟨fun h => by simp at h, trivial⟩
    have := h r hr hr'
    simpa [inputAt] using this

theorem safe_pathExp (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (J : TJet)
    (h : ∀ k (hk : k < w.length), Sc.LetterFar S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap J.1)) :
    Safe J (toMarked (Sc.pathExp S ω w)) := by
  induction w generalizing J with
  | nil => trivial
  | cons a w ih =>
    rw [pathExp, List.flatMap_cons, toMarked_append]
    refine safe_append' _ _ _ (Sc.safe_letterExp S ω a _ J ?_) ?_
    · have := h 0 (by simp)
      simpa [ConservativePair.signedCM, torusMap_id_sd] using this
    · rw [run_letterExp]
      refine ih _ fun k hk => ?_
      have := h (k + 1) (by simp; omega)
      rw [List.take_succ_cons, ConservativePair.torusMap_signedCM_cons] at this
      exact this

/-! ### Freezing off all chosen factors -/

theorem pc_frozen (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (g : Bool) (k : ℕ) :
    Sc.pc S ω g k = Sc.pc S ω' g k := by
  let ω'' : ParamSpace := fun j => if j.gen = g then ω' j else ω j
  have h1 : Sc.piece g (chosenOf S g) k ω = Sc.piece g (chosenOf S g) k ω'' := by
    refine Sc.piece_frozen _ _ k ω ω'' fun j hj => ?_
    by_cases hg : j.gen = g
    · simp only [ω'', hg, ite_true]
      refine hω j fun hjS => hj ?_
      simp [chosenOf, hg, Finset.mem_coe.mp hjS]
    · simp [ω'', hg]
  have h2 : Sc.piece g (chosenOf S g) k ω'' = Sc.piece g (chosenOf S g) k ω' :=
    Sc.piece_gen _ _ k ω'' ω' fun j hj => by simp [ω'', hj]
  exact h1.trans h2

theorem kept_letterExp_frozen (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (a : Bool × Bool) :
    kept (Sc.letterExp S ω a (fun _ => false)) = kept (Sc.letterExp S ω' a (fun _ => false)) := by
  have hP := Sc.pc_frozen S hω a.1
  unfold letterExp expF
  rw [show Sc.pc S ω a.1 = Sc.pc S ω' a.1 from funext hP]
  split_ifs <;> simp only [kept_invRev, kept_append, kept_expPre_false]

theorem kept_pathExp_frozen (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (w : List (Bool × Bool)) :
    kept (Sc.pathExp S ω w) = kept (Sc.pathExp S ω' w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [pathExp, List.flatMap_cons, kept_append] at ih ⊢
    rw [ih, Sc.kept_letterExp_frozen S hω a]

/-- The frozen comparison map of a path without designated occurrence. -/
noncomputable def multiW (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) :
    ConservativeMap :=
  composeList (kept (Sc.pathExp S ω w))

theorem multiW_eq (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (w : List (Bool × Bool)) :
    Sc.multiW S ω w = Sc.multiW S ω' w := by
  rw [multiW, multiW, Sc.kept_pathExp_frozen S hω]

/-- **A path without designated occurrence has a frozen jet.** If every occurrence of a
chosen factor along the signed word `w` from `j` is far at its actual input, the path jet is
the jet of `multiW`, which depends only on the parameters off `S` (`multiW_eq`). -/
theorem delete_pointwise_multi_none (S : Finset FactorIndex) (ω : ParamSpace)
    (w : List (Bool × Bool)) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), Sc.LetterFar S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1)) :
    ((Sc.pair ω).signedCM w).toStep.act j = (Sc.multiW S ω w).toStep.act j := by
  rw [← Sc.run_pathExp S ω w j, delete_eq _ _ (Sc.safe_pathExp S ω w j hfar),
    compareRun_toMarked]
  rfl

/-! ### One designated occurrence -/

/-- The position of the designated factor `i` in the order of `i`'s generator. -/
noncomputable abbrev pos (S : Finset FactorIndex) (i : FactorIndex) : ℕ :=
  (Sc.ord S i.gen).idxOf i

/-- The part of the forward expansion of `i`'s generator before `K_i` (all other chosen
factors marked for deletion). -/
noncomputable def beforeF (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) :
    List (Bool × ConservativeMap) :=
  expPre (Sc.pc S ω i.gen) (Sc.kf ω) (fun _ => false) ((Sc.ord S i.gen).take (Sc.pos S i)) 0 ++
    [(true, Sc.pc S ω i.gen (Sc.pos S i))]

/-- The part of the forward expansion of `i`'s generator after `K_i`. -/
noncomputable def afterF (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) :
    List (Bool × ConservativeMap) :=
  expPre (Sc.pc S ω i.gen) (Sc.kf ω) (fun _ => false)
      ((Sc.ord S i.gen).drop (Sc.pos S i + 1)) (Sc.pos S i + 1) ++
    [(true, Sc.pc S ω i.gen (Sc.ord S i.gen).length)]

/-- The part of the designated letter `(i.gen, s)` before `K_i^{±1}`. -/
noncomputable def beforeS (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) (s : Bool) :
    List (Bool × ConservativeMap) :=
  if s then Sc.beforeF S ω i else invRev (Sc.afterF S ω i)

/-- The part of the designated letter `(i.gen, s)` after `K_i^{±1}`. -/
noncomputable def afterS (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) (s : Bool) :
    List (Bool × ConservativeMap) :=
  if s then Sc.afterF S ω i else invRev (Sc.beforeF S ω i)

theorem mem_ord (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S) :
    i ∈ Sc.ord S i.gen := by
  have := (Sc.order_perm i.gen (chosenOf S i.gen) (chosenOf_gen S i.gen)).2
  rw [← List.mem_toFinset, this]
  simp [chosenOf, hi]

/-- The designated letter splits at `K_i^{±1}`. -/
theorem letterExp_desig (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) (hi : i ∈ S)
    (s : Bool) :
    Sc.letterExp S ω (i.gen, s) (fun f => decide (f = i)) =
      Sc.beforeS S ω i s ++ (true, Sc.factorS i ω s) :: Sc.afterS S ω i s := by
  have hmem := Sc.mem_ord S i hi
  have hnd := (Sc.order_perm i.gen (chosenOf S i.gen) (chosenOf_gen S i.gen)).1
  set o := Sc.ord S i.gen with ho
  have hr : Sc.pos S i < o.length := List.idxOf_lt_length_of_mem hmem
  have hor : o[Sc.pos S i] = i := List.getElem_idxOf hr
  have hsplit : o = o.take (Sc.pos S i) ++ i :: o.drop (Sc.pos S i + 1) := by
    conv_lhs => rw [← List.take_append_drop (Sc.pos S i) o, List.drop_eq_getElem_cons hr, hor]
  have hnd' : (i :: (o.take (Sc.pos S i) ++ o.drop (Sc.pos S i + 1))).Nodup := by
    rw [← List.perm_middle.nodup_iff, ← hsplit]
    exact hnd
  have hnot := (List.nodup_cons.mp hnd').1
  rw [List.mem_append, not_or] at hnot
  have hexp : expPre (Sc.pc S ω i.gen) (Sc.kf ω) (fun f => decide (f = i)) o 0 =
      expPre (Sc.pc S ω i.gen) (Sc.kf ω) (fun _ => false) (o.take (Sc.pos S i)) 0 ++
        (true, Sc.pc S ω i.gen (Sc.pos S i)) :: (true, Sc.kf ω i) ::
          expPre (Sc.pc S ω i.gen) (Sc.kf ω) (fun _ => false) (o.drop (Sc.pos S i + 1))
            (Sc.pos S i + 1) := by
    conv_lhs => rw [hsplit]
    rw [expPre_append, List.length_take, min_eq_left hr.le, Nat.zero_add]
    simp only [expPre, decide_true]
    rw [expPre_congr_mark (Sc.pc S ω i.gen) (Sc.kf ω) (fun f => decide (f = i))
        (m' := fun _ => false) (o.take (Sc.pos S i)) 0 fun f hf => by
          simp only [decide_eq_false_iff_not]; rintro rfl; exact hnot.1 hf,
      expPre_congr_mark (Sc.pc S ω i.gen) (Sc.kf ω) (fun f => decide (f = i))
        (m' := fun _ => false) (o.drop (Sc.pos S i + 1)) (Sc.pos S i + 1) fun f hf => by
          simp only [decide_eq_false_iff_not]; rintro rfl; exact hnot.2 hf]
  cases s
  · show invRev (Sc.expF S ω i.gen _) = invRev (Sc.afterF S ω i) ++
      (true, (Sc.factor i (ω i)).inv) :: invRev (Sc.beforeF S ω i)
    rw [expF, ← ho, hexp, beforeF, afterF, ← ho]
    simp [invRev]
  · show Sc.expF S ω i.gen _ = Sc.beforeF S ω i ++ (true, Sc.factor i (ω i)) :: Sc.afterF S ω i
    rw [expF, ← ho, hexp, beforeF, afterF, ← ho]
    simp

/-- The frozen prefix `U` of `eq:del` with all non-designated chosen factors deleted: the
retained maps (pieces) before the designated `K_i^{±1}`. -/
noncomputable def multiU (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (i : FactorIndex) (s : Bool) : ConservativeMap :=
  composeList (kept (Sc.pathExp S ω (w.take t)) ++ kept (Sc.beforeS S ω i s))

/-- The frozen suffix `V`: the retained maps (pieces) after the designated `K_i^{±1}`. -/
noncomputable def multiV (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (i : FactorIndex) (s : Bool) : ConservativeMap :=
  composeList (kept (Sc.afterS S ω i s) ++ kept (Sc.pathExp S ω (w.drop (t + 1))))

/-- **Multi-factor pointwise `lem:delete`** (L503–525, eq:del; the deletion of every
non-designated use of every chosen factor, L514–521). `S` is the finite set of chosen factors;
every use of a generator `g` along the signed word `w` is expanded around the chosen factors of
`g`. The designated occurrence is `K_i^{±1}` at step `t`, with `i ∈ S` and `w[t] = (i.gen, s)`.
If every other chosen-factor occurrence (at the other steps, `hfar`, and at the designated step,
`hfart`) has its actual input farther than `4s` from its centre, the path jet from `j` is
`V (K_i^{±1} (U j))`, with `U = multiU`, `V = multiV` made of pieces only, frozen off `S`
(`multiU_eq`, `multiV_eq`). -/
theorem delete_pointwise_multi (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (s : Bool) (ht : t < w.length)
    (hti : w[t] = (i.gen, s)) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFar S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1))
    (hfart : Sc.LetterFar S ω (i.gen, s) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap j.1)) :
    ((Sc.pair ω).signedCM w).toStep.act j =
      (Sc.multiV S ω w t i s).toStep.act
        ((Sc.factorS i ω s).toStep.act ((Sc.multiU S ω w t i s).toStep.act j)) := by
  set path := Sc.pathExp S ω (w.take t) ++
    (Sc.letterExp S ω (i.gen, s) (fun f => decide (f = i)) ++ Sc.pathExp S ω (w.drop (t + 1)))
    with hpath
  have hrun : run j (toMarked path) = ((Sc.pair ω).signedCM w).toStep.act j := by
    rw [hpath, toMarked_append, toMarked_append, run_append, run_append, run_pathExp,
      run_letterExp, run_pathExp]
    conv_rhs => rw [← List.take_append_drop t w, List.drop_eq_getElem_cons ht, hti]
    rw [ConservativePair.toStep_signedCM_append, ConservativePair.signedCM, toStep_comp]
    rfl
  have hsafe : Safe j (toMarked path) := by
    rw [hpath, toMarked_append, toMarked_append]
    refine safe_append' _ _ _ ?_ (safe_append' _ _ _ ?_ ?_)
    · refine Sc.safe_pathExp S ω _ j fun k hk => ?_
      have hkt : k < t := by simp at hk; omega
      rw [List.take_take, min_eq_left hkt.le, List.getElem_take]
      exact hfar k (by omega) hkt.ne
    · rw [run_pathExp]
      exact Sc.safe_letterExp S ω _ _ _ hfart
    · rw [run_letterExp, run_pathExp]
      refine Sc.safe_pathExp S ω _ _ fun k hk => ?_
      have hk2 : t + 1 + k < w.length := by simp at hk; omega
      rw [List.getElem_drop]
      have := hfar (t + 1 + k) hk2 (by omega)
      have hw : w.take (t + 1 + k) = w.take t ++ (w[t] :: (w.drop (t + 1)).take k) := by
        rw [show t + 1 + k = t + (k + 1) by omega, List.take_add, List.drop_eq_getElem_cons ht,
          List.take_succ_cons]
      rw [hw, ConservativePair.torusMap_signedCM_append,
        ConservativePair.torusMap_signedCM_cons, hti] at this
      exact this
  rw [← hrun, delete_eq _ _ hsafe, compareRun_toMarked, hpath, Sc.letterExp_desig S ω i hi s,
    kept_append, kept_append, kept_append, kept_cons_true,
    show ∀ (A B C D : List ConservativeMap) (K : ConservativeMap),
      A ++ ((B ++ K :: C) ++ D) = (A ++ B) ++ (K :: (C ++ D)) from fun A B C D K => by simp,
    toStep_composeList_append, comp_act, composeList_cons, toStep_comp, comp_act]
  rfl

theorem kept_beforeS_frozen (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (i : FactorIndex) (s : Bool) :
    kept (Sc.beforeS S ω i s) = kept (Sc.beforeS S ω' i s) := by
  have hP := funext (Sc.pc_frozen S hω i.gen)
  unfold beforeS beforeF afterF
  rw [hP]
  split_ifs <;> simp only [kept_invRev, kept_append, kept_expPre_false]

theorem kept_afterS_frozen (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (i : FactorIndex) (s : Bool) :
    kept (Sc.afterS S ω i s) = kept (Sc.afterS S ω' i s) := by
  have hP := funext (Sc.pc_frozen S hω i.gen)
  unfold afterS beforeF afterF
  rw [hP]
  split_ifs <;> simp only [kept_invRev, kept_append, kept_expPre_false]

/-- **`U` is frozen off all chosen factors** (as a conservative map). -/
theorem multiU_eq (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (w : List (Bool × Bool)) (t : ℕ)
    (i : FactorIndex) (s : Bool) :
    Sc.multiU S ω w t i s = Sc.multiU S ω' w t i s := by
  rw [multiU, multiU, Sc.kept_pathExp_frozen S hω, Sc.kept_beforeS_frozen S hω]

/-- **`V` is frozen off all chosen factors** (as a conservative map). -/
theorem multiV_eq (S : Finset FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff (↑S : Set FactorIndex) ω ω') (w : List (Bool × Bool)) (t : ℕ)
    (i : FactorIndex) (s : Bool) :
    Sc.multiV S ω w t i s = Sc.multiV S ω' w t i s := by
  rw [multiV, multiV, Sc.kept_pathExp_frozen S hω, Sc.kept_afterS_frozen S hω]

/-! ### The margin hypothesis from positive endpoints (L507–513, L806–812) -/

/-- `motion` for the `r`-th chosen factor of `g` around the chosen factors of `g` in `S`. -/
theorem motion_multi (S : Finset FactorIndex) (ω : ParamSpace) (g : Bool) (x : R2) (r : ℕ)
    (hr : r < (Sc.ord S g).length) :
    dist (tproj ((composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) ((Sc.ord S g).take r) 0 ++
        [Sc.pc S ω g r])).toFun x)) (((Sc.pair ω).sel g).torusMap (tproj x)) ≤
      Sc.motionC * ampA Sc.ε Sc.κ (Sc.ord S g)[r].size := by
  have hm := Sc.motion g (chosenOf S g) (chosenOf_gen S g) ω x r hr
  rw [List.range_succ, List.flatMap_append,
    flatMap_range_motion (Sc.pc S ω g) (Sc.kf ω) _ r hr r le_rfl] at hm
  simpa using hm

/-- The positive-endpoint margin: every chosen-factor occurrence of `a` from `y` with mark
`false` has `χ` farther than `4s + 2 C a_s` from its centre (per factor). -/
def LetterFarChi (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) (y : Torus) : Prop :=
  ∀ r (hr : r < (Sc.ord S a.1).length), m (Sc.ord S a.1)[r] = false →
    4 * (Sc.ord S a.1)[r].size + 2 * Sc.motionC * ampA Sc.ε Sc.κ (Sc.ord S a.1)[r].size <
      dist (Sc.chiS ω a y) (tproj (Sc.ord S a.1)[r].centre)

theorem letterFar_of_chi (S : Finset FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (m : FactorIndex → Bool) (y : Torus) (h : Sc.LetterFarChi S ω a m y) :
    Sc.LetterFar S ω a m y := by
  intro r hr hm
  have h1 := h r hr hm
  obtain ⟨g, s⟩ := a
  set o := Sc.ord S g with ho
  have hC := mul_nonneg Sc.motionC_nonneg (Sc.ampA_pos o[r]).le
  induction y using QuotientAddGroup.induction_on with
  | H x' =>
  cases s
  · -- inverse use: the input to `K_r⁻¹` is the output of `K_r` along the forward traversal
    set sel := (Sc.pair ω).sel g
    set x := sel.invFun x'
    have hsel : sel.toFun x = x' := sel.right_inv x'
    set pre := composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r) 0 ++ [Sc.pc S ω g r])
    set K := Sc.kf ω o[r]
    set suf := composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.drop (r + 1)) (r + 1) ++
      [Sc.pc S ω g o.length])
    set u := pre.toFun x
    set z := K.toFun u
    have hlist : Sc.expandList g (chosenOf S g) ω =
        (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r) 0 ++ [Sc.pc S ω g r]) ++
          K :: (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.drop (r + 1)) (r + 1) ++
            [Sc.pc S ω g o.length]) := by
      rw [expandList_eq, ← ho]
      have : expMaps (Sc.pc S ω g) (Sc.kf ω) o 0 =
          expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r ++ o[r] :: o.drop (r + 1)) 0 := by
        rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
      rw [this, expMaps_append, List.length_take, min_eq_left hr.le]
      simp [expMaps, K]
    have hdec := congrFun (Sc.decomp g (chosenOf S g) (chosenOf_gen S g) ω) x
    change tproj (sel.toFun x) = tproj ((composeList (Sc.expandList g (chosenOf S g) ω)).toFun x)
      at hdec
    rw [hlist, toFun_composeList_append] at hdec
    have hz : tproj (suf.toFun z) = tproj x' := by
      rw [← hsel, hdec]
      rfl
    have hinput : Sc.inputAt S ω (g, false) r (tproj x') = tproj z := by
      show tproj (suf.invFun x') = tproj z
      apply suf.tproj_eq_of_tproj_toFun_eq
      rw [suf.right_inv, hz]
    have hmot := Sc.motion_multi S ω g x r hr
    rw [ConservativeMap.torusMap_tproj, hsel] at hmot
    have hdisp := Sc.factor_disp o[r] (ω o[r]) u
    have hchi : Sc.chiS ω (g, false) (tproj x') = tproj x' := rfl
    rw [hchi] at h1
    rw [hinput]
    have t1 := dist_triangle (tproj x') (tproj z) (tproj o[r].centre)
    have t2 := dist_triangle (tproj z) (tproj u) (tproj x')
    rw [dist_comm (tproj x') (tproj z)] at t1
    change dist (tproj (K.toFun u)) (tproj u) ≤ _ at hdisp
    change dist (tproj u) (tproj x') ≤ _ at hmot
    linarith
  · -- forward use: the input to `K_r` is within `C a_s` of `χ = g(y)`
    have hmot := Sc.motion_multi S ω g x' r hr
    have hinput : Sc.inputAt S ω (g, true) r (tproj x') =
        tproj ((composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r) 0 ++
          [Sc.pc S ω g r])).toFun x') := rfl
    have hchi : Sc.chiS ω (g, true) (tproj x') = ((Sc.pair ω).sel g).torusMap (tproj x') := rfl
    rw [hchi] at h1
    rw [hinput]
    have t1 := dist_triangle (((Sc.pair ω).sel g).torusMap (tproj x'))
      (tproj ((composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r) 0 ++
          [Sc.pc S ω g r])).toFun x')) (tproj o[r].centre)
    rw [dist_comm] at hmot
    linarith

/-- **Multi-factor pointwise `lem:delete` with the margin on positive endpoints.** As
`delete_pointwise_multi`, with the far hypotheses replaced by: at every non-designated
chosen-factor occurrence, the endpoint in the positive direction `χ` is farther than
`4s + 2 C a_s` from the centre of that factor (`s` its size). -/
theorem delete_pointwise_multi_of_far (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (s : Bool) (ht : t < w.length)
    (hti : w[t] = (i.gen, s)) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1))
    (hfart : Sc.LetterFarChi S ω (i.gen, s) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap j.1)) :
    ((Sc.pair ω).signedCM w).toStep.act j =
      (Sc.multiV S ω w t i s).toStep.act
        ((Sc.factorS i ω s).toStep.act ((Sc.multiU S ω w t i s).toStep.act j)) :=
  Sc.delete_pointwise_multi S i hi ω w t s ht hti j
    (fun k hk hkt => Sc.letterFar_of_chi S ω _ _ _ (hfar k hk hkt))
    (Sc.letterFar_of_chi S ω _ _ _ hfart)

/-- **A path without designated occurrence has a frozen jet**, with the margin on positive
endpoints. -/
theorem delete_pointwise_multi_none_of_far (S : Finset FactorIndex) (ω : ParamSpace)
    (w : List (Bool × Bool)) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1)) :
    ((Sc.pair ω).signedCM w).toStep.act j = (Sc.multiW S ω w).toStep.act j :=
  Sc.delete_pointwise_multi_none S ω w j fun k hk => Sc.letterFar_of_chi S ω _ _ _ (hfar k hk)

end FactorScheme

end TorusEoA

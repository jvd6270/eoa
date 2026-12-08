import TorusEoA.Scheme
import TorusEoA.Deletion

/-!
# The pointwise `lem:delete` for the random pair

This instantiates the abstract deletion lemma of `Deletion.lean` (`lem:delete`, torus paper
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L503–525, pointwise
part) for the factor-level interface `FactorScheme` of `Scheme.lean`, following
`T5_DESIGN.md`, "Plan for the scheme-specific `lem:delete`", steps 1–4.

* **Steps from maps.** `ConservativeMap.toStep h` is the step `(torusMap h, derT h)` on the
  torus with fibres `ℝ²`. `toStep_comp` is the chain rule on the torus, and
  `run_map_toStep` says that the run of the steps of a list of maps is the jet of
  `composeList`.
* **Equal torus maps give equal steps** (`toStep_eq_of_tproj`): two lifts that agree modulo
  `ℤ²` differ by a continuous lattice-valued function, which is locally constant, so their
  derivatives agree.
* **Expansion of a generator step** (`expandStep`, `run_expandStep`) around a finite set `S`
  of chosen factors of that generator, via `FactorScheme.decomp`.
* **Pointwise `lem:delete`** (`delete_pointwise`) for one path (start jet `j`, forward word
  `w`), one chosen factor `i` and one designated step `t`: if at every other use of `i`'s
  generator the actual input to `K_i` is at torus distance `> 4s` from the centre, the path
  jet is `V (K_i (U j))`, with `U = frozenU`, `V = frozenV` built from frozen pieces and the
  other letters; `frozenU_toStep_eq` / `frozenV_toStep_eq` say they do not change when the
  parameters change only at `i`.
* **Signed words** (`delete_pointwise_signed`): the same for words in `f^{±1}, g^{±1}`
  (`ConservativePair.signedCM`). An inverse use of `i`'s generator expands as
  `piece₁⁻¹, K_i⁻¹, piece₀⁻¹`; `K_i⁻¹` is the identity where `K_i` is
  (`tproj_inv_eq_self`), so the same margin condition applies, at the input of `K_i^{±1}`.

The `Scheme.lean` field `sel_frozen` (each generator depends only on its own factors) is what
freezes the letters of the other generator.
-/

open MeasureTheory Filter Topology

namespace TorusEoA

open Deletion

/-- Jets on the torus: base point and accumulated derivative from the source plane `ℝ²`. -/
abbrev TJet := Deletion.Jet Torus (fun _ => R2) R2
/-- Steps on the torus with fibres `ℝ²`. -/
abbrev TStep := Deletion.Step Torus (fun _ => R2)
/-- Marked paths on the torus. -/
abbrev TMarked := Deletion.Marked Torus (fun _ => R2)

theorem TStep.ext' {a b : TStep} (hb : a.base = b.base)
    (ht : ∀ q v, a.tangent q v = b.tangent q v) : a = b := by
  obtain ⟨ab, at'⟩ := a
  obtain ⟨bb, bt⟩ := b
  dsimp only at hb ht
  subst hb
  congr
  funext q v
  exact ht q v

/-! ### Generic facts on runs -/

section Generic

universe u v w
variable {X : Type u} {T : X → Type v} {B : Type w}

/-- The actual run does not depend on the marks. -/
theorem run_congr_marks (j : Jet X T B) {p p' : Marked X T}
    (h : p.map Prod.snd = p'.map Prod.snd) : run j p = run j p' := by
  induction p generalizing p' j with
  | nil =>
    cases p' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a p ih =>
    cases p' with
    | nil => simp at h
    | cons a' p' =>
      simp only [List.map_cons, List.cons.injEq] at h
      show run (a.2.act j) p = run (a'.2.act j) p'
      rw [h.1]
      exact ih _ h.2

theorem safe_append' (j : Jet X T B) (a b : Marked X T) (ha : Safe j a)
    (hb : Safe (run j a) b) : Safe j (a ++ b) := by
  induction a generalizing j with
  | nil => exact hb
  | cons item rest ih =>
    obtain ⟨k, s⟩ := item
    exact ⟨ha.1, ih _ ha.2 hb⟩

theorem safe_of_forall_true (j : Jet X T B) (p : Marked X T) (h : ∀ q ∈ p, q.1 = true) :
    Safe j p := by
  induction p generalizing j with
  | nil => trivial
  | cons item rest ih =>
    obtain ⟨k, s⟩ := item
    refine ⟨fun hk => ?_, ih _ fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
    have := h (k, s) List.mem_cons_self
    simp only at this
    rw [this] at hk
    exact absurd hk (by decide)

end Generic

/-! ### Continuous lattice-valued functions are locally constant -/

lemma lat_eq_zero_of_norm_lt_one (n : Fin 2 → ℤ) (h : ‖lat n‖ < 1) : lat n = 0 := by
  funext k
  have hk : |(n k : ℝ)| < 1 := by
    have := norm_le_pi_norm (lat n) k
    rw [Real.norm_eq_abs] at this
    exact lt_of_le_of_lt this h
  have : n k = 0 := by
    rw [← Int.cast_abs] at hk
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hk)
  simp [lat, this]

lemma eventually_sub_eq_of_tproj {φ ψ : R2 → R2} (hφ : Continuous φ) (hψ : Continuous ψ)
    (x : R2) (h : ∀ᶠ y in 𝓝 x, tproj (φ y) = tproj (ψ y)) :
    ∀ᶠ y in 𝓝 x, φ y - ψ y = φ x - ψ x := by
  have hc : Continuous fun y => ‖(φ y - ψ y) - (φ x - ψ x)‖ :=
    ((hφ.sub hψ).sub continuous_const).norm
  have hball : ∀ᶠ y in 𝓝 x, ‖(φ y - ψ y) - (φ x - ψ x)‖ < 1 :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simp))
  have hx : -φ x + ψ x ∈ lattice := QuotientAddGroup.eq.mp h.self_of_nhds
  filter_upwards [hball, h] with y hy hy'
  have hy'' : -φ y + ψ y ∈ lattice := QuotientAddGroup.eq.mp hy'
  have hmem : (φ y - ψ y) - (φ x - ψ x) ∈ lattice := by
    have := lattice.sub_mem hx hy''
    convert this using 1
    abel
  obtain ⟨n, hn⟩ := (mem_lattice_iff _).mp hmem
  rw [hn] at hy
  exact sub_eq_zero.mp (hn.trans (lat_eq_zero_of_norm_lt_one n hy))

/-- Two continuous maps that agree modulo `ℤ²` near `x` have the same derivative at `x`. -/
lemma fderiv_eq_of_eventually_tproj {φ ψ : R2 → R2} (hφ : Continuous φ) (hψ : Continuous ψ)
    (x : R2) (h : ∀ᶠ y in 𝓝 x, tproj (φ y) = tproj (ψ y)) :
    fderiv ℝ φ x = fderiv ℝ ψ x := by
  have he : φ =ᶠ[𝓝 x] fun y => ψ y + (φ x - ψ x) := by
    filter_upwards [eventually_sub_eq_of_tproj hφ hψ x h] with y hy
    rw [← hy]
    abel
  rw [he.fderiv_eq, fderiv_add_const]

/-! ### Steps from conservative maps -/

namespace ConservativeMap

/-- The step of a conservative map on the torus: the induced map and its derivative. -/
noncomputable def toStep (h : ConservativeMap) : TStep where
  base := h.torusMap
  tangent q := h.derT q

@[simp] lemma toStep_base (h : ConservativeMap) : h.toStep.base = h.torusMap := rfl

lemma toStep_act (h : ConservativeMap) (J : TJet) :
    h.toStep.act J = ⟨h.torusMap J.1, h.derT J.1 ∘ J.2⟩ := rfl

lemma torusMap_comp_sd (g f : ConservativeMap) (q : Torus) :
    (g.comp f).torusMap q = g.torusMap (f.torusMap q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma derT_comp_sd (g f : ConservativeMap) (q : Torus) :
    (g.comp f).derT q = (g.derT (f.torusMap q)).comp (f.derT q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show fderiv ℝ (g.toFun ∘ f.toFun) x =
      (fderiv ℝ g.toFun (f.toFun x)).comp (fderiv ℝ f.toFun x)
    exact fderiv_comp x ((g.contDiff_toFun.differentiable (by norm_num)) _)
      ((f.contDiff_toFun.differentiable (by norm_num)) _)

/-- The chain rule on the torus. -/
theorem toStep_comp (g f : ConservativeMap) : (g.comp f).toStep = g.toStep.comp f.toStep :=
  TStep.ext' (funext (torusMap_comp_sd g f)) fun q v => by
    show (g.comp f).derT q v = g.derT (f.torusMap q) (f.derT q v)
    rw [derT_comp_sd]
    rfl

lemma torusMap_id_sd (q : Torus) : ConservativeMap.id.torusMap q = q := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma derT_id_sd (q : Torus) : ConservativeMap.id.derT q = ContinuousLinearMap.id ℝ R2 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact fderiv_id

theorem toStep_id : ConservativeMap.id.toStep = Step.one :=
  TStep.ext' (funext torusMap_id_sd) fun q v => by
    show ConservativeMap.id.derT q v = v
    rw [derT_id_sd]
    rfl

/-- **Equal torus maps give equal steps.** If two lifts agree modulo `ℤ²`, their differences
are continuous and lattice-valued, hence locally constant, so the derivatives agree too. -/
theorem toStep_eq_of_tproj {f g : ConservativeMap} (h : tproj ∘ f.toFun = tproj ∘ g.toFun) :
    f.toStep = g.toStep := by
  have hb : f.torusMap = g.torusMap := funext fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact congrFun h x
  refine TStep.ext' hb fun q v => ?_
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show fderiv ℝ f.toFun x v = fderiv ℝ g.toFun x v
    rw [fderiv_eq_of_eventually_tproj f.contDiff_toFun.continuous g.contDiff_toFun.continuous x
      (Eventually.of_forall fun y => congrFun h y)]

end ConservativeMap

open ConservativeMap

/-- **The run of the steps of a list of maps is the jet of `composeList`** (the chain rule on
the torus, iterated). -/
theorem run_map_toStep (j : TJet) (l : List ConservativeMap) :
    run j (l.map fun h => (true, h.toStep)) = (composeList l).toStep.act j := by
  induction l generalizing j with
  | nil => rw [composeList, toStep_id, one_act]; rfl
  | cons h l ih =>
    show run (h.toStep.act j) (l.map _) = _
    rw [ih, composeList, toStep_comp, comp_act]

/-- The same with arbitrary marks. -/
theorem run_map_toStep' (j : TJet) (l : List ConservativeMap) (m : ConservativeMap → Bool) :
    run j (l.map fun h => (m h, h.toStep)) = (composeList l).toStep.act j := by
  rw [← run_map_toStep]
  exact run_congr_marks j (by simp)

theorem toStep_composeList_congr {l l' : List ConservativeMap}
    (h : l.map toStep = l'.map toStep) : (composeList l).toStep = (composeList l').toStep := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [composeList, composeList, toStep_comp, toStep_comp, h.1, ih h.2]

namespace ConservativeMap

/-- A map that is the identity modulo `ℤ²` on an open set fixes every jet based there, value
and derivative. -/
theorem act_eq_self_of_isOpen (h : ConservativeMap) {U : Set R2} (hU : IsOpen U)
    (hfix : ∀ y ∈ U, tproj (h.toFun y) = tproj y) (x : R2) (hx : x ∈ U) (v : R2 → R2) :
    h.toStep.act (⟨tproj x, v⟩ : TJet) = ⟨tproj x, v⟩ := by
  have hev : ∀ᶠ y in 𝓝 x, tproj (h.toFun y) = tproj (_root_.id y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfix y hy
  have hD : fderiv ℝ h.toFun x = ContinuousLinearMap.id ℝ R2 := by
    rw [fderiv_eq_of_eventually_tproj h.contDiff_toFun.continuous continuous_id x hev,
      fderiv_id]
  have hx' : tproj (h.toFun x) = tproj x := hev.self_of_nhds
  show (⟨h.torusMap (tproj x), h.derT (tproj x) ∘ v⟩ : TJet) = ⟨tproj x, v⟩
  rw [torusMap_tproj, derT_tproj, hD, hx']
  rfl

/-- The torus map of a conservative map is injective. -/
lemma tproj_eq_of_tproj_toFun_eq (f : ConservativeMap) {a b : R2}
    (h : tproj (f.toFun a) = tproj (f.toFun b)) : tproj a = tproj b := by
  obtain ⟨n, hn⟩ := (tproj_eq_iff _ _).mp h
  have : b = a + lat (f.B.mulVec n) := by
    rw [← f.left_inv b, hn, f.invFun_add_lat, f.left_inv]
  rw [this, tproj_add_lat]

/-- Lifts that agree modulo `ℤ²` have inverses that agree modulo `ℤ²`. -/
lemma tproj_inv_of_tproj {f g : ConservativeMap} (h : tproj ∘ f.toFun = tproj ∘ g.toFun) :
    tproj ∘ f.inv.toFun = tproj ∘ g.inv.toFun := by
  funext y
  show tproj (f.invFun y) = tproj (g.invFun y)
  apply g.tproj_eq_of_tproj_toFun_eq
  calc tproj (g.toFun (f.invFun y)) = tproj (f.toFun (f.invFun y)) := (congrFun h _).symm
    _ = tproj (g.toFun (g.invFun y)) := by rw [f.right_inv, g.right_inv]

/-- If `h` is the identity modulo `ℤ²` on a set, so is its inverse. -/
lemma tproj_inv_eq_self (h : ConservativeMap) {y : R2} (hy : tproj (h.toFun y) = tproj y) :
    tproj (h.invFun y) = tproj y := by
  apply h.tproj_eq_of_tproj_toFun_eq
  rw [h.right_inv, hy]

lemma toStep_inv_comp (g f : ConservativeMap) :
    (g.comp f).inv.toStep = f.inv.toStep.comp g.inv.toStep := by
  rw [← toStep_comp]
  exact toStep_eq_of_tproj rfl

lemma toStep_inv_id : ConservativeMap.id.inv.toStep = Step.one := by
  rw [← toStep_id]
  exact toStep_eq_of_tproj rfl

end ConservativeMap

/-- The far region of a factor is open. -/
lemma isOpen_far (i : FactorIndex) :
    IsOpen {y : R2 | 4 * i.size < dist (tproj y) (tproj i.centre)} :=
  isOpen_lt continuous_const (continuous_tproj.dist continuous_const)

namespace ConservativePair

variable (F : ConservativePair)

lemma torusMap_wordCM_cons (b : Bool) (w : List Bool) (q : Torus) :
    (F.wordCM (b :: w)).torusMap q = (F.wordCM w).torusMap ((F.sel b).torusMap q) :=
  torusMap_comp_sd _ _ q

lemma torusMap_wordCM_append (a b : List Bool) (q : Torus) :
    (F.wordCM (a ++ b)).torusMap q = (F.wordCM b).torusMap ((F.wordCM a).torusMap q) := by
  induction a generalizing q with
  | nil => rw [List.nil_append, wordCM, torusMap_id_sd]
  | cons x a ih => rw [List.cons_append, torusMap_wordCM_cons, ih, torusMap_wordCM_cons]

lemma toStep_wordCM_append (a b : List Bool) :
    (F.wordCM (a ++ b)).toStep = (F.wordCM b).toStep.comp (F.wordCM a).toStep := by
  induction a with
  | nil => rw [List.nil_append, wordCM, toStep_id]; rfl
  | cons x a ih => rw [List.cons_append, wordCM, wordCM, toStep_comp, ih, toStep_comp]; rfl

lemma torusMap_signedCM_cons (a : Bool × Bool) (w : List (Bool × Bool)) (q : Torus) :
    (F.signedCM (a :: w)).torusMap q = (F.signedCM w).torusMap ((F.letterCM a).torusMap q) :=
  torusMap_comp_sd _ _ q

lemma torusMap_signedCM_append (a b : List (Bool × Bool)) (q : Torus) :
    (F.signedCM (a ++ b)).torusMap q = (F.signedCM b).torusMap ((F.signedCM a).torusMap q) := by
  induction a generalizing q with
  | nil => rw [List.nil_append, signedCM, torusMap_id_sd]
  | cons x a ih => rw [List.cons_append, torusMap_signedCM_cons, ih, torusMap_signedCM_cons]

lemma toStep_signedCM_append (a b : List (Bool × Bool)) :
    (F.signedCM (a ++ b)).toStep = (F.signedCM b).toStep.comp (F.signedCM a).toStep := by
  induction a with
  | nil => rw [List.nil_append, signedCM, toStep_id]; rfl
  | cons x a ih => rw [List.cons_append, signedCM, signedCM, toStep_comp, ih, toStep_comp]; rfl

end ConservativePair

/-! ### Expansion of one generator step around a finite set of chosen factors -/

namespace FactorScheme

variable (Sc : FactorScheme)

/-- The maps of the decomposition of generator `g` around the finite set `S` (`decomp`), in
order of application: `piece₀, K_{i₁}, piece₁, …, K_{i_m}, piece_m`. -/
noncomputable def expandList (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace) :
    List ConservativeMap :=
  (List.range ((Sc.order g S).length + 1)).flatMap fun k =>
    if h : k < (Sc.order g S).length then
      [Sc.piece g S k ω, Sc.factor ((Sc.order g S).get ⟨k, h⟩) (ω ((Sc.order g S).get ⟨k, h⟩))]
    else [Sc.piece g S k ω]

theorem toStep_sel_eq_expandList (g : Bool) (S : Finset FactorIndex)
    (hS : ∀ i ∈ S, i.gen = g) (ω : ParamSpace) :
    ((Sc.pair ω).sel g).toStep = (composeList (Sc.expandList g S ω)).toStep :=
  toStep_eq_of_tproj (Sc.decomp g S hS ω)

/-- **Expansion of one generator step around `S`**, as a marked path: pieces are retained
(`true`); the occurrence of the chosen factor `i` is marked `mark i`. -/
noncomputable def expandStep (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace)
    (mark : FactorIndex → Bool) : TMarked :=
  (List.range ((Sc.order g S).length + 1)).flatMap fun k =>
    if h : k < (Sc.order g S).length then
      [(true, (Sc.piece g S k ω).toStep),
        (mark ((Sc.order g S).get ⟨k, h⟩),
          (Sc.factor ((Sc.order g S).get ⟨k, h⟩) (ω ((Sc.order g S).get ⟨k, h⟩))).toStep)]
    else [(true, (Sc.piece g S k ω).toStep)]

theorem expandStep_map_snd (g : Bool) (S : Finset FactorIndex) (ω : ParamSpace)
    (mark : FactorIndex → Bool) :
    (Sc.expandStep g S ω mark).map Prod.snd = (Sc.expandList g S ω).map toStep := by
  simp only [expandStep, expandList, List.map_flatMap]
  congr 1
  funext k
  split_ifs <;> rfl

/-- The run of the expanded step is the jet of the generator. -/
theorem run_expandStep (g : Bool) (S : Finset FactorIndex) (hS : ∀ i ∈ S, i.gen = g)
    (ω : ParamSpace) (mark : FactorIndex → Bool) (J : TJet) :
    run J (Sc.expandStep g S ω mark) = ((Sc.pair ω).sel g).toStep.act J := by
  rw [Sc.toStep_sel_eq_expandList g S hS ω, ← run_map_toStep]
  refine run_congr_marks J ?_
  rw [expandStep_map_snd, List.map_map]
  rfl

/-! ### One chosen factor -/

theorem order_singleton (i : FactorIndex) : Sc.order i.gen {i} = [i] := by
  obtain ⟨hnd, hfs⟩ := Sc.order_perm i.gen {i} (by simp)
  have hlen : (Sc.order i.gen {i}).length = 1 := by
    rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_singleton]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have : a ∈ ({i} : Finset FactorIndex) := by rw [← hfs, ha]; simp
  rw [ha, Finset.mem_singleton.mp this]

theorem expandList_singleton (i : FactorIndex) (ω : ParamSpace) :
    Sc.expandList i.gen {i} ω =
      [Sc.piece i.gen {i} 0 ω, Sc.factor i (ω i), Sc.piece i.gen {i} 1 ω] := by
  unfold expandList
  generalize hl : Sc.order i.gen {i} = l
  rw [order_singleton] at hl
  subst hl
  rfl

/-- The generator of `i` splits as `piece₁ ∘ K_i ∘ piece₀` at the level of steps. -/
theorem toStep_sel_gen (i : FactorIndex) (ω : ParamSpace) :
    ((Sc.pair ω).sel i.gen).toStep =
      (Sc.piece i.gen {i} 1 ω).toStep.comp
        ((Sc.factor i (ω i)).toStep.comp (Sc.piece i.gen {i} 0 ω).toStep) := by
  rw [Sc.toStep_sel_eq_expandList i.gen {i} (by simp) ω, expandList_singleton]
  simp only [composeList, toStep_comp, toStep_id]
  rfl

/-- **The support axiom with a margin gives identity jets.** If the base point is at torus
distance `> 4s` from the centre, the factor is the identity near it (`factor_eq_self`), so it
fixes the jet, value and derivative. -/
theorem factor_act_of_far (i : FactorIndex) (θ : FactorParam) (J : TJet)
    (hJ : 4 * i.size < dist J.1 (tproj i.centre)) : (Sc.factor i θ).toStep.act J = J := by
  obtain ⟨q, v⟩ := J
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    exact act_eq_self_of_isOpen _ (isOpen_far i) (fun y hy => Sc.factor_eq_self i θ y hy.le)
      x hJ v

/-- One letter of the path, expanded around the single chosen factor `i`: a letter of `i`'s
generator becomes `piece₀, K_i, piece₁` with `K_i` marked `d`; another letter is retained. -/
noncomputable def letterMarked (i : FactorIndex) (ω : ParamSpace) (b d : Bool) : TMarked :=
  if b = i.gen then
    [(true, (Sc.piece i.gen {i} 0 ω).toStep), (d, (Sc.factor i (ω i)).toStep),
      (true, (Sc.piece i.gen {i} 1 ω).toStep)]
  else [(true, ((Sc.pair ω).sel b).toStep)]

/-- The letter with `K_i` deleted: `piece₁ ∘ piece₀` for `i`'s generator, the generator
itself otherwise. -/
noncomputable def reducedLetter (i : FactorIndex) (ω : ParamSpace) (b : Bool) :
    ConservativeMap :=
  if b = i.gen then (Sc.piece i.gen {i} 1 ω).comp (Sc.piece i.gen {i} 0 ω)
  else (Sc.pair ω).sel b

theorem run_letterMarked (i : FactorIndex) (ω : ParamSpace) (b d : Bool) (J : TJet) :
    run J (Sc.letterMarked i ω b d) = ((Sc.pair ω).sel b).toStep.act J := by
  unfold letterMarked
  split_ifs with hb
  · subst hb
    rw [toStep_sel_gen]
    rfl
  · rfl

theorem compareRun_letterMarked (i : FactorIndex) (ω : ParamSpace) (b : Bool) (J : TJet) :
    compareRun J (Sc.letterMarked i ω b false) = (Sc.reducedLetter i ω b).toStep.act J := by
  unfold letterMarked reducedLetter
  split_ifs with hb
  · rw [toStep_comp]
    rfl
  · rfl

theorem run_flatMap_letterMarked (i : FactorIndex) (ω : ParamSpace) (d : Bool)
    (ws : List Bool) (J : TJet) :
    run J (ws.flatMap fun b => Sc.letterMarked i ω b d) = ((Sc.pair ω).wordCM ws).toStep.act J := by
  induction ws generalizing J with
  | nil =>
    show J = _
    rw [ConservativePair.wordCM, toStep_id, one_act]
  | cons b ws ih =>
    rw [List.flatMap_cons, run_append, run_letterMarked, ih, ConservativePair.wordCM,
      toStep_comp, comp_act]

theorem compareRun_flatMap_letterMarked (i : FactorIndex) (ω : ParamSpace) (ws : List Bool)
    (J : TJet) :
    compareRun J (ws.flatMap fun b => Sc.letterMarked i ω b false) =
      (composeList (ws.map (Sc.reducedLetter i ω))).toStep.act J := by
  induction ws generalizing J with
  | nil =>
    show J = _
    rw [List.map_nil, composeList, toStep_id, one_act]
  | cons b ws ih =>
    rw [List.flatMap_cons, compareRun_append, compareRun_letterMarked, ih, List.map_cons,
      composeList, toStep_comp, comp_act]

theorem safe_letterMarked (i : FactorIndex) (ω : ParamSpace) (b : Bool) (J : TJet)
    (h : b = i.gen →
      4 * i.size < dist ((Sc.piece i.gen {i} 0 ω).torusMap J.1) (tproj i.centre)) :
    Safe J (Sc.letterMarked i ω b false) := by
  unfold letterMarked
  split_ifs with hb
  · exact ⟨fun h => absurd h (by decide),
      fun _ => Sc.factor_act_of_far i (ω i) _ (h hb), fun h => absurd h (by decide), trivial⟩
  · exact ⟨fun h => absurd h (by decide), trivial⟩

theorem safe_flatMap_letterMarked (i : FactorIndex) (ω : ParamSpace) (ws : List Bool)
    (J : TJet)
    (h : ∀ k (hk : k < ws.length), ws[k] = i.gen →
      4 * i.size < dist ((Sc.piece i.gen {i} 0 ω).torusMap
        (((Sc.pair ω).wordCM (ws.take k)).torusMap J.1)) (tproj i.centre)) :
    Safe J (ws.flatMap fun b => Sc.letterMarked i ω b false) := by
  induction ws generalizing J with
  | nil => trivial
  | cons b ws ih =>
    rw [List.flatMap_cons]
    refine safe_append' _ _ _ (Sc.safe_letterMarked i ω b J fun hb => ?_) ?_
    · have := h 0 (by simp) (by simpa using hb)
      simpa [ConservativePair.wordCM, torusMap_id_sd] using this
    · rw [run_letterMarked]
      refine ih _ fun k hk hk' => ?_
      have := h (k + 1) (by simp; omega) (by simpa using hk')
      rw [List.take_succ_cons, ConservativePair.torusMap_wordCM_cons] at this
      exact this

/-! ### The pointwise `lem:delete` -/

/-- The frozen prefix `U`: the letters before the designated step with `K_i` deleted, then
`piece₀` of the designated step. -/
noncomputable def frozenU (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ) :
    ConservativeMap :=
  (Sc.piece i.gen {i} 0 ω).comp (composeList ((w.take t).map (Sc.reducedLetter i ω)))

/-- The frozen suffix `V`: `piece₁` of the designated step, then the later letters with `K_i`
deleted. -/
noncomputable def frozenV (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ) :
    ConservativeMap :=
  (composeList ((w.drop (t + 1)).map (Sc.reducedLetter i ω))).comp (Sc.piece i.gen {i} 1 ω)

/-- The marked path of the word `w` with designated step `t`: every use of `i`'s generator is
expanded around `i`; the occurrence of `K_i` at step `t` is retained, the others are marked
for deletion. -/
noncomputable def markedPath (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ) :
    TMarked :=
  (w.take t).flatMap (fun b => Sc.letterMarked i ω b false) ++
    (Sc.letterMarked i ω i.gen true ++
      (w.drop (t + 1)).flatMap fun b => Sc.letterMarked i ω b false)

theorem run_markedPath (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ)
    (ht : t < w.length) (hti : w[t] = i.gen) (j : TJet) :
    run j (Sc.markedPath i ω w t) = ((Sc.pair ω).wordCM w).toStep.act j := by
  rw [markedPath, run_append, run_append, run_flatMap_letterMarked, run_letterMarked,
    run_flatMap_letterMarked]
  conv_rhs => rw [← List.take_append_drop t w, List.drop_eq_getElem_cons ht, hti]
  rw [ConservativePair.toStep_wordCM_append, ConservativePair.wordCM, toStep_comp]
  rfl

theorem safe_markedPath (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ)
    (ht : t < w.length) (hti : w[t] = i.gen) (j : TJet)
    (hsafe : ∀ k (hk : k < w.length), k ≠ t → w[k] = i.gen →
      4 * i.size < dist ((Sc.piece i.gen {i} 0 ω).torusMap
        (((Sc.pair ω).wordCM (w.take k)).torusMap j.1)) (tproj i.centre)) :
    Safe j (Sc.markedPath i ω w t) := by
  refine safe_append' _ _ _ ?_ (safe_append' _ _ _ ?_ ?_)
  · refine Sc.safe_flatMap_letterMarked i ω _ j fun k hk hk' => ?_
    have hkt : k < t := by simp at hk; omega
    rw [List.take_take, min_eq_left hkt.le]
    rw [List.getElem_take] at hk'
    exact hsafe k (by omega) hkt.ne hk'
  · refine safe_of_forall_true _ _ fun q hq => ?_
    simp only [letterMarked, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  · rw [run_flatMap_letterMarked, run_letterMarked]
    refine Sc.safe_flatMap_letterMarked i ω _ _ fun k hk hk' => ?_
    have hk2 : t + 1 + k < w.length := by simp at hk; omega
    rw [List.getElem_drop] at hk'
    have := hsafe (t + 1 + k) hk2 (by omega) hk'
    have hw : w.take (t + 1 + k) = w.take t ++ (w[t] :: (w.drop (t + 1)).take k) := by
      rw [show t + 1 + k = t + (k + 1) by omega, List.take_add, List.drop_eq_getElem_cons ht,
        List.take_succ_cons]
    rw [hw, ConservativePair.torusMap_wordCM_append,
      ConservativePair.torusMap_wordCM_cons] at this
    rw [hti] at this
    exact this

/-- **Pointwise `lem:delete`** (L503–525, eq:del) for one path, one chosen factor `i` and one
designated step. The path is the forward word `w` (letters in application order) from the jet
`j`; step `t` is a use of `i`'s generator. Suppose that at every other use `k ≠ t` of `i`'s
generator, the actual input to `K_i` (the image under `piece₀` of the actual point before step
`k`) is at torus distance `> 4s` from the centre of `i`. Then the path jet is
`V (K_i (U j))` with `U = frozenU`, `V = frozenV`, which do not depend on `ω i`
(`frozenU_toStep_eq`, `frozenV_toStep_eq`). -/
theorem delete_pointwise (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ)
    (ht : t < w.length) (hti : w[t] = i.gen) (j : TJet)
    (hsafe : ∀ k (hk : k < w.length), k ≠ t → w[k] = i.gen →
      4 * i.size < dist ((Sc.piece i.gen {i} 0 ω).torusMap
        (((Sc.pair ω).wordCM (w.take k)).torusMap j.1)) (tproj i.centre)) :
    ((Sc.pair ω).wordCM w).toStep.act j =
      (Sc.frozenV i ω w t).toStep.act
        ((Sc.factor i (ω i)).toStep.act ((Sc.frozenU i ω w t).toStep.act j)) := by
  have hs := Sc.safe_markedPath i ω w t ht hti j hsafe
  have hpath : Sc.markedPath i ω w t =
      ((w.take t).flatMap (fun b => Sc.letterMarked i ω b false) ++
        [(true, (Sc.piece i.gen {i} 0 ω).toStep)]) ++
      (true, (Sc.factor i (ω i)).toStep) ::
        ((true, (Sc.piece i.gen {i} 1 ω).toStep) ::
          (w.drop (t + 1)).flatMap fun b => Sc.letterMarked i ω b false) := by
    simp [markedPath, letterMarked]
  rw [← Sc.run_markedPath i ω w t ht hti j]
  rw [hpath] at hs ⊢
  rw [isolated_occurrence _ _ _ _ hs, compareRun_append, compareRun_flatMap_letterMarked]
  show compareRun ((Sc.piece i.gen {i} 1 ω).toStep.act _) _ = _
  rw [compareRun_flatMap_letterMarked]
  simp only [frozenU, frozenV, toStep_comp]
  rfl

/-- The reduced letters are frozen: they do not change when `ω` changes only at `i`. -/
theorem reducedLetter_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff {i} ω ω') (b : Bool) :
    (Sc.reducedLetter i ω b).toStep = (Sc.reducedLetter i ω' b).toStep := by
  have h' : AgreeOff (↑({i} : Finset FactorIndex)) ω ω' := by simpa using hω
  unfold reducedLetter
  split_ifs with hb
  · rw [Sc.piece_frozen _ _ 0 ω ω' h', Sc.piece_frozen _ _ 1 ω ω' h']
  · refine toStep_eq_of_tproj (Sc.sel_frozen b ω ω' fun i' hi' => hω i' fun hmem => hb ?_)
    rw [Set.mem_singleton_iff.mp hmem] at hi'
    exact hi'.symm

theorem frozenU_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω')
    (w : List Bool) (t : ℕ) :
    (Sc.frozenU i ω w t).toStep = (Sc.frozenU i ω' w t).toStep := by
  have h' : AgreeOff (↑({i} : Finset FactorIndex)) ω ω' := by simpa using hω
  simp only [frozenU, toStep_comp]
  rw [Sc.piece_frozen _ _ 0 ω ω' h', toStep_composeList_congr]
  simp only [List.map_map]
  exact List.map_congr_left fun b _ => Sc.reducedLetter_toStep_eq i hω b

theorem frozenV_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω')
    (w : List Bool) (t : ℕ) :
    (Sc.frozenV i ω w t).toStep = (Sc.frozenV i ω' w t).toStep := by
  have h' : AgreeOff (↑({i} : Finset FactorIndex)) ω ω' := by simpa using hω
  simp only [frozenV, toStep_comp]
  rw [Sc.piece_frozen _ _ 1 ω ω' h', toStep_composeList_congr]
  simp only [List.map_map]
  exact List.map_congr_left fun b _ => Sc.reducedLetter_toStep_eq i hω b

/-! ### Signed words: forward and inverse uses -/

/-- The piece before `K_i^{±1}` in a use of `i`'s generator with sign `s`: `piece₀` for a
forward use, `piece₁⁻¹` for an inverse use. -/
noncomputable def preS (i : FactorIndex) (ω : ParamSpace) (s : Bool) : ConservativeMap :=
  if s then Sc.piece i.gen {i} 0 ω else (Sc.piece i.gen {i} 1 ω).inv

/-- The piece after `K_i^{±1}`: `piece₁` for a forward use, `piece₀⁻¹` for an inverse use. -/
noncomputable def postS (i : FactorIndex) (ω : ParamSpace) (s : Bool) : ConservativeMap :=
  if s then Sc.piece i.gen {i} 1 ω else (Sc.piece i.gen {i} 0 ω).inv

/-- `K_i^{±1}`. -/
noncomputable def factorS (i : FactorIndex) (ω : ParamSpace) (s : Bool) : ConservativeMap :=
  if s then Sc.factor i (ω i) else (Sc.factor i (ω i)).inv

/-- A use of `i`'s generator with sign `s` splits as `postS ∘ K_i^{±1} ∘ preS` (steps). -/
theorem toStep_letterCM_gen (i : FactorIndex) (ω : ParamSpace) (s : Bool) :
    ((Sc.pair ω).letterCM (i.gen, s)).toStep =
      (Sc.postS i ω s).toStep.comp ((Sc.factorS i ω s).toStep.comp (Sc.preS i ω s).toStep) := by
  cases s
  · show ((Sc.pair ω).sel i.gen).inv.toStep = _
    rw [toStep_eq_of_tproj (tproj_inv_of_tproj (Sc.decomp i.gen {i} (by simp) ω))]
    change (composeList (Sc.expandList i.gen {i} ω)).inv.toStep = _
    rw [expandList_singleton]
    simp only [composeList, toStep_inv_comp, toStep_inv_id]
    rfl
  · show ((Sc.pair ω).sel i.gen).toStep = _
    rw [toStep_sel_gen]
    rfl

theorem factorS_act_of_far (i : FactorIndex) (ω : ParamSpace) (s : Bool) (J : TJet)
    (hJ : 4 * i.size < dist J.1 (tproj i.centre)) : (Sc.factorS i ω s).toStep.act J = J := by
  cases s
  · obtain ⟨q, v⟩ := J
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      exact act_eq_self_of_isOpen (Sc.factor i (ω i)).inv (isOpen_far i)
        (fun y hy => (Sc.factor i (ω i)).tproj_inv_eq_self (Sc.factor_eq_self i (ω i) y hy.le))
        x hJ v
  · exact Sc.factor_act_of_far i (ω i) J hJ

/-- One signed letter, expanded around the chosen factor `i`. -/
noncomputable def letterMarkedS (i : FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (d : Bool) : TMarked :=
  if a.1 = i.gen then
    [(true, (Sc.preS i ω a.2).toStep), (d, (Sc.factorS i ω a.2).toStep),
      (true, (Sc.postS i ω a.2).toStep)]
  else [(true, ((Sc.pair ω).letterCM a).toStep)]

/-- The signed letter with `K_i^{±1}` deleted. -/
noncomputable def reducedLetterS (i : FactorIndex) (ω : ParamSpace) (a : Bool × Bool) :
    ConservativeMap :=
  if a.1 = i.gen then (Sc.postS i ω a.2).comp (Sc.preS i ω a.2) else (Sc.pair ω).letterCM a

theorem run_letterMarkedS (i : FactorIndex) (ω : ParamSpace) (a : Bool × Bool) (d : Bool)
    (J : TJet) : run J (Sc.letterMarkedS i ω a d) = ((Sc.pair ω).letterCM a).toStep.act J := by
  unfold letterMarkedS
  split_ifs with hb
  · obtain ⟨b, s⟩ := a
    dsimp only at hb
    subst hb
    rw [toStep_letterCM_gen]
    rfl
  · rfl

theorem compareRun_letterMarkedS (i : FactorIndex) (ω : ParamSpace) (a : Bool × Bool)
    (J : TJet) :
    compareRun J (Sc.letterMarkedS i ω a false) = (Sc.reducedLetterS i ω a).toStep.act J := by
  unfold letterMarkedS reducedLetterS
  split_ifs with hb
  · rw [toStep_comp]
    rfl
  · rfl

theorem run_flatMap_letterMarkedS (i : FactorIndex) (ω : ParamSpace) (d : Bool)
    (ws : List (Bool × Bool)) (J : TJet) :
    run J (ws.flatMap fun a => Sc.letterMarkedS i ω a d) =
      ((Sc.pair ω).signedCM ws).toStep.act J := by
  induction ws generalizing J with
  | nil =>
    show J = _
    rw [ConservativePair.signedCM, toStep_id, one_act]
  | cons a ws ih =>
    rw [List.flatMap_cons, run_append, run_letterMarkedS, ih, ConservativePair.signedCM,
      toStep_comp, comp_act]

theorem compareRun_flatMap_letterMarkedS (i : FactorIndex) (ω : ParamSpace)
    (ws : List (Bool × Bool)) (J : TJet) :
    compareRun J (ws.flatMap fun a => Sc.letterMarkedS i ω a false) =
      (composeList (ws.map (Sc.reducedLetterS i ω))).toStep.act J := by
  induction ws generalizing J with
  | nil =>
    show J = _
    rw [List.map_nil, composeList, toStep_id, one_act]
  | cons a ws ih =>
    rw [List.flatMap_cons, compareRun_append, compareRun_letterMarkedS, ih, List.map_cons,
      composeList, toStep_comp, comp_act]

theorem safe_letterMarkedS (i : FactorIndex) (ω : ParamSpace) (a : Bool × Bool) (J : TJet)
    (h : a.1 = i.gen →
      4 * i.size < dist ((Sc.preS i ω a.2).torusMap J.1) (tproj i.centre)) :
    Safe J (Sc.letterMarkedS i ω a false) := by
  unfold letterMarkedS
  split_ifs with hb
  · exact ⟨fun h => absurd h (by decide),
      fun _ => Sc.factorS_act_of_far i ω a.2 _ (h hb), fun h => absurd h (by decide), trivial⟩
  · exact ⟨fun h => absurd h (by decide), trivial⟩

theorem safe_flatMap_letterMarkedS (i : FactorIndex) (ω : ParamSpace) (ws : List (Bool × Bool))
    (J : TJet)
    (h : ∀ k (hk : k < ws.length), ws[k].1 = i.gen →
      4 * i.size < dist ((Sc.preS i ω ws[k].2).torusMap
        (((Sc.pair ω).signedCM (ws.take k)).torusMap J.1)) (tproj i.centre)) :
    Safe J (ws.flatMap fun a => Sc.letterMarkedS i ω a false) := by
  induction ws generalizing J with
  | nil => trivial
  | cons a ws ih =>
    rw [List.flatMap_cons]
    refine safe_append' _ _ _ (Sc.safe_letterMarkedS i ω a J fun hb => ?_) ?_
    · have := h 0 (by simp) (by simpa using hb)
      simpa [ConservativePair.signedCM, torusMap_id_sd] using this
    · rw [run_letterMarkedS]
      refine ih _ fun k hk hk' => ?_
      have := h (k + 1) (by simp; omega) (by simpa using hk')
      rw [List.take_succ_cons, ConservativePair.torusMap_signedCM_cons] at this
      exact this

/-- The frozen prefix `U` for a designated use of sign `s`. -/
noncomputable def frozenUS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ)
    (s : Bool) : ConservativeMap :=
  (Sc.preS i ω s).comp (composeList ((w.take t).map (Sc.reducedLetterS i ω)))

/-- The frozen suffix `V` for a designated use of sign `s`. -/
noncomputable def frozenVS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ)
    (s : Bool) : ConservativeMap :=
  (composeList ((w.drop (t + 1)).map (Sc.reducedLetterS i ω))).comp (Sc.postS i ω s)

/-- The marked path of the signed word `w` with designated step `t` of sign `s`. -/
noncomputable def markedPathS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (s : Bool) : TMarked :=
  (w.take t).flatMap (fun a => Sc.letterMarkedS i ω a false) ++
    (Sc.letterMarkedS i ω (i.gen, s) true ++
      (w.drop (t + 1)).flatMap fun a => Sc.letterMarkedS i ω a false)

theorem run_markedPathS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ)
    (s : Bool) (ht : t < w.length) (hti : w[t] = (i.gen, s)) (j : TJet) :
    run j (Sc.markedPathS i ω w t s) = ((Sc.pair ω).signedCM w).toStep.act j := by
  rw [markedPathS, run_append, run_append, run_flatMap_letterMarkedS, run_letterMarkedS,
    run_flatMap_letterMarkedS]
  conv_rhs => rw [← List.take_append_drop t w, List.drop_eq_getElem_cons ht, hti]
  rw [ConservativePair.toStep_signedCM_append, ConservativePair.signedCM, toStep_comp]
  rfl

theorem safe_markedPathS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ)
    (s : Bool) (ht : t < w.length) (hti : w[t] = (i.gen, s)) (j : TJet)
    (hsafe : ∀ k (hk : k < w.length), k ≠ t → w[k].1 = i.gen →
      4 * i.size < dist ((Sc.preS i ω w[k].2).torusMap
        (((Sc.pair ω).signedCM (w.take k)).torusMap j.1)) (tproj i.centre)) :
    Safe j (Sc.markedPathS i ω w t s) := by
  refine safe_append' _ _ _ ?_ (safe_append' _ _ _ ?_ ?_)
  · refine Sc.safe_flatMap_letterMarkedS i ω _ j fun k hk hk' => ?_
    have hkt : k < t := by simp at hk; omega
    rw [List.take_take, min_eq_left hkt.le]
    rw [List.getElem_take] at hk' ⊢
    exact hsafe k (by omega) hkt.ne hk'
  · refine safe_of_forall_true _ _ fun q hq => ?_
    simp only [letterMarkedS, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  · rw [run_flatMap_letterMarkedS, run_letterMarkedS]
    refine Sc.safe_flatMap_letterMarkedS i ω _ _ fun k hk hk' => ?_
    have hk2 : t + 1 + k < w.length := by simp at hk; omega
    rw [List.getElem_drop] at hk' ⊢
    have := hsafe (t + 1 + k) hk2 (by omega) hk'
    have hw : w.take (t + 1 + k) = w.take t ++ (w[t] :: (w.drop (t + 1)).take k) := by
      rw [show t + 1 + k = t + (k + 1) by omega, List.take_add, List.drop_eq_getElem_cons ht,
        List.take_succ_cons]
    rw [hw, ConservativePair.torusMap_signedCM_append,
      ConservativePair.torusMap_signedCM_cons, hti] at this
    exact this

/-- **Pointwise `lem:delete` for signed words** (L503–525, eq:del with `K_i^{±1}`). The path
is the signed word `w` (letters `(generator, sign)` in application order) from the jet `j`;
step `t` is a use of `i`'s generator with sign `s`. If at every other use `k ≠ t` of `i`'s
generator (of either sign) the actual input to `K_i^{±1}` (the image under `preS` of the
actual point before step `k`) is at torus distance `> 4s` from the centre, the path jet is
`V (K_i^{±1} (U j))` with `U = frozenUS`, `V = frozenVS`, which do not depend on `ω i`
(`frozenUS_toStep_eq`, `frozenVS_toStep_eq`). -/
theorem delete_pointwise_signed (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (s : Bool) (ht : t < w.length) (hti : w[t] = (i.gen, s)) (j : TJet)
    (hsafe : ∀ k (hk : k < w.length), k ≠ t → w[k].1 = i.gen →
      4 * i.size < dist ((Sc.preS i ω w[k].2).torusMap
        (((Sc.pair ω).signedCM (w.take k)).torusMap j.1)) (tproj i.centre)) :
    ((Sc.pair ω).signedCM w).toStep.act j =
      (Sc.frozenVS i ω w t s).toStep.act
        ((Sc.factorS i ω s).toStep.act ((Sc.frozenUS i ω w t s).toStep.act j)) := by
  have hs := Sc.safe_markedPathS i ω w t s ht hti j hsafe
  have hpath : Sc.markedPathS i ω w t s =
      ((w.take t).flatMap (fun a => Sc.letterMarkedS i ω a false) ++
        [(true, (Sc.preS i ω s).toStep)]) ++
      (true, (Sc.factorS i ω s).toStep) ::
        ((true, (Sc.postS i ω s).toStep) ::
          (w.drop (t + 1)).flatMap fun a => Sc.letterMarkedS i ω a false) := by
    simp [markedPathS, letterMarkedS]
  rw [← Sc.run_markedPathS i ω w t s ht hti j]
  rw [hpath] at hs ⊢
  rw [isolated_occurrence _ _ _ _ hs, compareRun_append, compareRun_flatMap_letterMarkedS]
  show compareRun ((Sc.postS i ω s).toStep.act _) _ = _
  rw [compareRun_flatMap_letterMarkedS]
  simp only [frozenUS, frozenVS, toStep_comp]
  rfl

theorem preS_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω') (s : Bool) :
    Sc.preS i ω s = Sc.preS i ω' s := by
  have h' : AgreeOff (↑({i} : Finset FactorIndex)) ω ω' := by simpa using hω
  unfold preS
  rw [Sc.piece_frozen _ _ 0 ω ω' h', Sc.piece_frozen _ _ 1 ω ω' h']

theorem postS_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω') (s : Bool) :
    Sc.postS i ω s = Sc.postS i ω' s := by
  have h' : AgreeOff (↑({i} : Finset FactorIndex)) ω ω' := by simpa using hω
  unfold postS
  rw [Sc.piece_frozen _ _ 0 ω ω' h', Sc.piece_frozen _ _ 1 ω ω' h']

theorem reducedLetterS_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace}
    (hω : AgreeOff {i} ω ω') (a : Bool × Bool) :
    (Sc.reducedLetterS i ω a).toStep = (Sc.reducedLetterS i ω' a).toStep := by
  unfold reducedLetterS
  split_ifs with hb
  · rw [Sc.preS_eq i hω, Sc.postS_eq i hω]
  · have hsel := Sc.sel_frozen a.1 ω ω' fun i' hi' => hω i' fun hmem => hb (by
      rw [Set.mem_singleton_iff.mp hmem] at hi'
      exact hi'.symm)
    obtain ⟨b, s⟩ := a
    cases s
    · exact toStep_eq_of_tproj (tproj_inv_of_tproj hsel)
    · exact toStep_eq_of_tproj hsel

theorem frozenUS_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω')
    (w : List (Bool × Bool)) (t : ℕ) (s : Bool) :
    (Sc.frozenUS i ω w t s).toStep = (Sc.frozenUS i ω' w t s).toStep := by
  simp only [frozenUS, toStep_comp]
  rw [Sc.preS_eq i hω, toStep_composeList_congr]
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => Sc.reducedLetterS_toStep_eq i hω a

theorem frozenVS_toStep_eq (i : FactorIndex) {ω ω' : ParamSpace} (hω : AgreeOff {i} ω ω')
    (w : List (Bool × Bool)) (t : ℕ) (s : Bool) :
    (Sc.frozenVS i ω w t s).toStep = (Sc.frozenVS i ω' w t s).toStep := by
  simp only [frozenVS, toStep_comp]
  rw [Sc.postS_eq i hω, toStep_composeList_congr]
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => Sc.reducedLetterS_toStep_eq i hω a

end FactorScheme

end TorusEoA

import TorusEoA.ShortLemma
import TorusEoA.SchemeDeletionMulti
import TorusEoA.DerivLipschitz

/-!
# `lem:short`: the scheme instantiation of the product bound

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L831–857.

* `factor_torusMap_affine`, `factor_derT_affine`: on the open `2s`-disk a factor acts as
  `factorAffine`, with derivative `exp(d E(e))` (`fderiv_eq_of_eventually_tproj`).
* `nearLift`: a lift of a torus point at minimal distance from a given centre.
* `multiU_act_eq`: the frozen prefix `U` of `delete_pointwise_multi` is the actual path up to
  the input of the designated factor (`partialIn`), value and derivative, on the far event;
  `dist_partialIn_chi`: that input is within `C a_s` of `χ`.
* **`short_scheme_bound`**: steps 1–2 of `lem:short` for the scheme (`q` paths, distinct
  designated factors indexed by `S`, core and `LetterFarChi` conditions on the event).
* `dist_inv_torusMap_le`, `dist_chi_gt_of_private`: privacy at radius `r` separates the
  positive endpoints of forward uses of one generator by `> r / L` (L806–812).

* `partialIn_lower`, `letter_lower`, `word_lower`, `multiU_derT_lower`: the vector at the
  input of the designated factor has length `≥ L^{-(t+1)} ‖v‖` (`bound` and the field
  `partial_bound`, `lem:bounds` L493).
* **`short_scheme_bound`** (with `ρ_i = L^{-(t_i+1)}` derived; the version with a general `ρ` is
  `short_scheme_bound_of_rho`).
* `shortEvent`, `measurableSet_shortEvent`, `short_event_bound`: the event (cube, core,
  `LetterFarChi`) is measurable, and the bound holds on it.
* `letterFarChi_of_private`, **`short_private_bound`**: privacy at radius `τ/2` with
  `5 s + 2 C a_s ≤ τ/(2L)` gives the margins; the bound on the privacy event.
* `factor_ne_of_private`: designated factors of private visits are distinct.

Not yet formalized: the union bound over lists (one early time and one size-`s_r` core per
path: covering of the torus by the cores, `(C n s_r^{-2})^q` lists, the a.s. cube condition)
and the asymptotics at the scales `n = 3^r`, `k = K r`, `τ = δ_k/16`, `s_r ≈ δ_k²`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace TorusEoA

open Deletion ConservativeMap

/-! ### The affine factor as a step -/

theorem fderiv_factorAffine (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) (y u : R2) :
    fderiv ℝ (factorAffine ε κ i θ) y u =
      (NormedSpace.exp (ampD ε κ i.size • tracelessMat θ.e)).mulVec u := by
  set M := NormedSpace.exp (ampD ε κ i.size • tracelessMat θ.e)
  have hfun : factorAffine ε κ i θ = fun x =>
      (i.centre - M.mulVec i.centre + ampA ε κ i.size • θ.b) +
        LinearMap.toContinuousLinearMap (Matrix.toLin' M) x := by
    funext x
    simp only [factorAffine, M, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec_sub]
    abel
  rw [hfun, fderiv_const_add, ContinuousLinearMap.fderiv]
  simp

theorem continuous_factorAffine (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) :
    Continuous (factorAffine ε κ i θ) := by
  unfold factorAffine
  exact (continuous_const.add (continuous_const.matrix_mulVec
    (continuous_id.sub continuous_const))).add continuous_const

/-- A lift of a torus point at minimal distance from `c`. -/
noncomputable def nearLift (c : R2) (y : Torus) : R2 :=
  Classical.choose (QuotientAddGroup.mk_surjective y) +
    lat (Classical.choose (exists_rep_dist_eq c (Classical.choose (QuotientAddGroup.mk_surjective y))))

theorem tproj_nearLift (c : R2) (y : Torus) : tproj (nearLift c y) = y := by
  rw [nearLift, tproj_add_lat]
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective y)

theorem dist_nearLift (c : R2) (y : Torus) : dist c (nearLift c y) = dist (tproj c) y := by
  have h := Classical.choose_spec
    (exists_rep_dist_eq c (Classical.choose (QuotientAddGroup.mk_surjective y)))
  rw [nearLift, h]
  congr 1
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective y)

namespace FactorScheme

variable (Sc : FactorScheme)

theorem factor_torusMap_affine (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l)
    (hθ : ∀ k, θ k ∈ Set.Icc (-1 : ℝ) 1) (y : R2) (hy : ‖y - i.centre‖ < 2 * i.size) :
    (Sc.factor i θ).torusMap (tproj y) = tproj (factorAffine Sc.ε Sc.κ i θ y) := by
  rw [torusMap_tproj]
  exact Sc.factor_affine i θ hl hθ y hy.le

theorem factor_derT_affine (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l)
    (hθ : ∀ k, θ k ∈ Set.Icc (-1 : ℝ) 1) (y : R2) (hy : ‖y - i.centre‖ < 2 * i.size) (u : R2) :
    (Sc.factor i θ).derT (tproj y) u =
      (NormedSpace.exp (ampD Sc.ε Sc.κ i.size • tracelessMat θ.e)).mulVec u := by
  rw [derT_tproj, fderiv_eq_of_eventually_tproj (Sc.factor i θ).contDiff_toFun.continuous
    (continuous_factorAffine Sc.ε Sc.κ i θ) y, fderiv_factorAffine]
  have hopen : IsOpen {z : R2 | ‖z - i.centre‖ < 2 * i.size} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact Sc.factor_affine i θ hl hθ z (le_of_lt hz)

/-! ### The jet at the input of the designated factor -/

theorem safe_of_append_left (j : TJet) (a b : TMarked) (h : Safe j (a ++ b)) : Safe j a := by
  induction a generalizing j with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨k, s⟩ := p
    exact ⟨h.1, ih _ h.2⟩

/-- The actual partial generator before the designated factor `i` (forward use). -/
noncomputable def partialIn (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) :
    ConservativeMap :=
  composeList (expMaps (Sc.pc S ω i.gen) (Sc.kf ω) ((Sc.ord S i.gen).take (Sc.pos S i)) 0 ++
    [Sc.pc S ω i.gen (Sc.pos S i)])

/-- **The frozen prefix `U` is the actual path up to the input of the designated factor**,
value and derivative, when all other chosen-factor occurrences are far. -/
theorem multiU_act_eq (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (ht : t < w.length) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1))
    (hfart : Sc.LetterFarChi S ω (i.gen, true) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap j.1)) :
    (Sc.multiU S ω w t i true).toStep.act j =
      (Sc.partialIn S ω i).toStep.act (((Sc.pair ω).signedCM (w.take t)).toStep.act j) := by
  rw [multiU, toStep_composeList_append, comp_act]
  have hpre : (composeList (kept (Sc.pathExp S ω (w.take t)))).toStep.act j =
      ((Sc.pair ω).signedCM (w.take t)).toStep.act j := by
    rw [Sc.delete_pointwise_multi_none_of_far S ω (w.take t) j fun k hk => ?_]
    · rfl
    · have hkt : k < t := by simp at hk; omega
      rw [List.take_take, min_eq_left hkt.le, List.getElem_take]
      exact hfar k (by omega) hkt.ne
  rw [hpre]
  set J := ((Sc.pair ω).signedCM (w.take t)).toStep.act j
  have hJ : J.1 = ((Sc.pair ω).signedCM (w.take t)).torusMap j.1 := rfl
  have hsafe := Sc.safe_letterExp S ω (i.gen, true) (fun f => decide (f = i)) J
    (Sc.letterFar_of_chi S ω _ _ _ (hJ ▸ hfart))
  rw [Sc.letterExp_desig S ω i hi true, toMarked_append] at hsafe
  have hs := safe_of_append_left J _ _ hsafe
  have hb : Sc.beforeS S ω i true = Sc.beforeF S ω i := rfl
  rw [hb] at hs ⊢
  rw [← compareRun_toMarked, ← delete_eq _ _ hs, run_toMarked]
  congr 2
  simp [beforeF, expPre_map_snd, partialIn]

/-- The input point of the designated factor is within `C a_s` of `χ`. -/
theorem dist_partialIn_chi (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (y : Torus) :
    dist ((Sc.partialIn S ω i).torusMap y) (Sc.chiS ω (i.gen, true) y) ≤
      Sc.motionC * ampA Sc.ε Sc.κ i.size := by
  have hmem := Sc.mem_ord S i hi
  have hr : Sc.pos S i < (Sc.ord S i.gen).length := List.idxOf_lt_length_of_mem hmem
  have hor : (Sc.ord S i.gen)[Sc.pos S i] = i := List.getElem_idxOf hr
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    have hm := Sc.motion_multi S ω i.gen x (Sc.pos S i) hr
    rw [hor] at hm
    exact hm

theorem size_pos (i : FactorIndex) : 0 < i.size := by
  unfold FactorIndex.size
  positivity

/-- **Steps 1–2 of `lem:short` for the scheme** (L847–853). `S` is the set of designated
factors, one per path, indexed by `S` itself (so the factors are distinct). Path `i` is the
signed word `w i` from the common start `x` with start vector `v`; its step `t i` is a forward
use of `i`'s generator. On the event `A` (any measurable set) suppose, for every `i`:
* `ω i` lies in the coefficient cube;
* the positive endpoint `χ` of the designated step lies in the core, at torus distance `≤ s`
  from the centre of `i`;
* every other chosen-factor occurrence along the path satisfies the margin `LetterFarChi`
  (at the other steps, and at the designated step for the other chosen factors of the same
  generator);
* the vector at the input of the designated factor (`multiU`, frozen) has length `≥ ρ i`.

If `s ≤ 1/32` (so `l ≥ 5`, as `factor_affine` requires), `C a_s < s`, `a_s ≤ 1` and
`d_s ≤ d₀`, the probability of `A` and of all terminal vectors `D_x w_i v` having sup norm
`≤ ε₀` is at most `∏_i C a_i⁻² d_i⁻³ ρ_i⁻² ε₀²`, with absolute `C` and `d₀`. -/
theorem short_scheme_bound_of_rho :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ 1 ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
      ∀ (x : Torus) (v : R2) (w : S → List (Bool × Bool)) (t : S → ℕ)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, true)) →
      ∀ (A : Set ParamSpace), MeasurableSet A → ∀ ρ : S → ℝ, (∀ i, 0 < ρ i) →
      (∀ ω ∈ A, ∀ i : S,
        ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
        dist (Sc.chiS ω ((i : FactorIndex).gen, true)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
        (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
        Sc.LetterFarChi S ω ((i : FactorIndex).gen, true) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x) ∧
        ρ i ≤ ‖(Sc.multiU S ω (w i) (t i) i true).derT x v‖) →
      ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw (A ∩ {ω | ∀ i : S, ‖((Sc.pair ω).signedCM (w i)).derT x v‖ ≤ ε₀}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          ENNReal.ofReal (ρ i ^ 2)⁻¹ * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_product_bound
  refine ⟨C, d₀, hd₀, fun Sc S hS x v w t ht hti A hAm ρ hρ hA ε₀ hε₀ => ?_⟩
  let Upt : S → ParamSpace → Torus := fun i ω => (Sc.multiU S ω (w i) (t i) i true).torusMap x
  let Uvec : S → ParamSpace → R2 := fun i ω => (Sc.multiU S ω (w i) (t i) i true).derT x v
  let xin : S → ParamSpace → R2 := fun i ω =>
    if dist (tproj (i : FactorIndex).centre) (Upt i ω) < 2 * (i : FactorIndex).size then
      nearLift (i : FactorIndex).centre (Upt i ω) else (i : FactorIndex).centre
  let win : S → ParamSpace → R2 := fun i ω =>
    if ρ i ≤ ‖Uvec i ω‖ then Uvec i ω else fun _ => ρ i
  let Vf : S → ParamSpace → ConservativeMap := fun i ω => Sc.multiV S ω (w i) (t i) i true
  let Φ : ParamSpace → S → R2 := fun ω i => ((Sc.pair ω).signedCM (w i)).derT x v
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (ContinuousLinearMap.apply ℝ R2 v).continuous.measurable.comp
      (Sc.measurable_signedCM_derT (w i) x)
  have hS' : ∀ i ∈ S, 0 < ampA Sc.ε Sc.κ i.size ∧ ampA Sc.ε Sc.κ i.size ≤ 1 ∧
      0 < ampD Sc.ε Sc.κ i.size ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ := fun i hi =>
    ⟨Sc.ampA_pos i, (hS i hi).2.2.1, div_pos (Sc.ampA_pos i) (size_pos i), (hS i hi).2.2.2⟩
  have hbd : ∀ i ω, ‖xin i ω - (i : FactorIndex).centre‖ ≤ 1 ∧ ρ i ≤ ‖win i ω‖ := by
    intro i ω
    have hs := (hS i i.2).1
    refine ⟨?_, ?_⟩
    · simp only [xin]
      split_ifs with h
      · rw [← dist_eq_norm, dist_comm, dist_nearLift]
        linarith
      · simp
    · simp only [win]
      split_ifs with h
      · exact h
      · rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (hρ i)]
  have hfz : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
      xin i ω = xin i ω' ∧ win i ω = win i ω' ∧ Vf i ω = Vf i ω' := by
    intro i ω ω' h
    simp [xin, win, Vf, Upt, Uvec, Sc.multiU_eq S h, Sc.multiV_eq S h]
  refine H Sc.ε Sc.κ S hS' hAm hΦ xin win Vf ρ hρ hbd hfz (fun ω hω i => ?_) ε₀ hε₀
  obtain ⟨hθ, hcore, hfar, hfart, hρU⟩ := hA ω hω i
  refine ⟨hθ, ?_⟩
  have hθ' : ∀ k, ω i k ∈ Set.Icc (-1 : ℝ) 1 := fun k => ⟨hθ.1 k, hθ.2 k⟩
  have hU := Sc.multiU_act_eq S i i.2 ω (w i) (t i) (ht i) ⟨x, id⟩ hfar hfart
  have hUpt : Upt i ω = (Sc.partialIn S ω i).torusMap
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x) := congrArg Sigma.fst hU
  have hin : dist (tproj (i : FactorIndex).centre) (Upt i ω) < 2 * (i : FactorIndex).size := by
    set y := ((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x
    set χ := Sc.chiS ω ((i : FactorIndex).gen, true) y
    have h1 := Sc.dist_partialIn_chi S i i.2 ω y
    have h2 := (hS i i.2).2.1
    have h3 := dist_triangle (tproj (i : FactorIndex).centre) χ (Upt i ω)
    have e1 : dist (tproj (i : FactorIndex).centre) χ = dist χ (tproj (i : FactorIndex).centre) :=
      dist_comm _ _
    have e2 : dist χ (Upt i ω) = dist ((Sc.partialIn S ω i).torusMap y) χ := by
      rw [dist_comm, hUpt]
    linarith
  have hx : tproj (xin i ω) = Upt i ω := by
    simp only [xin, hin, ↓reduceIte]
    exact tproj_nearLift _ _
  have hxn : ‖xin i ω - (i : FactorIndex).centre‖ < 2 * (i : FactorIndex).size := by
    simp only [xin, hin, ↓reduceIte]
    rw [← dist_eq_norm, dist_comm, dist_nearLift]
    exact hin
  have hw : win i ω = Uvec i ω := ite_eq_left_of_eq_true _ _ (eq_true hρU)
  have key := Sc.delete_pointwise_multi_of_far S i i.2 ω (w i) (t i) true (ht i) (hti i)
    ⟨x, id⟩ hfar hfart
  have hv : Φ ω i = (((Sc.pair ω).signedCM (w i)).toStep.act ⟨x, id⟩).2 v := rfl
  rw [hv, key]
  show (Vf i ω).derT ((Sc.factorS i ω true).torusMap (Upt i ω))
    ((Sc.factorS i ω true).derT (Upt i ω) (Uvec i ω)) = _
  have hK : Sc.factorS i ω true = Sc.factor i (ω i) := rfl
  have hl : 5 ≤ (i : FactorIndex).l :=
    FactorIndex.five_le_l_of_size_le _ (hS i i.2).1
  rw [hK, ← hx, Sc.factor_torusMap_affine i (ω i) hl hθ' _ hxn,
    Sc.factor_derT_affine i (ω i) hl hθ' _ hxn, factorVectorOut, hw]

/-! ### The length of the vector at the input of the designated factor -/

/-- The partial generator before the designated factor contracts by at most `L`
(`partial_bound`, `lem:bounds`). -/
theorem partialIn_lower (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (q : Torus) (u : R2) :
    ‖u‖ ≤ Sc.L * ‖(Sc.partialIn S ω i).derT q u‖ := by
  have hmem := Sc.mem_ord S i hi
  have hr : Sc.pos S i < (Sc.ord S i.gen).length := List.idxOf_lt_length_of_mem hmem
  have hm := (Sc.partial_bound i.gen (chosenOf S i.gen) (chosenOf_gen S i.gen) ω (Sc.pos S i)
    hr q u).2
  rw [List.range_succ, List.flatMap_append,
    flatMap_range_motion (Sc.pc S ω i.gen) (Sc.kf ω) _ (Sc.pos S i) hr (Sc.pos S i) le_rfl]
    at hm
  simpa [partialIn] using hm

theorem derT_inv_comp_derT (h : ConservativeMap) (q : Torus) (u : R2) :
    h.inv.derT (h.torusMap q) (h.derT q u) = u := by
  have hs : (h.inv.comp h).toStep = ConservativeMap.id.toStep :=
    toStep_eq_of_tproj (funext fun x => congrArg tproj (h.left_inv x))
  have := congrArg (fun st : TStep => st.tangent q u) hs
  simp only [toStep] at this
  rw [derT_comp_sd, derT_id_sd] at this
  exact this

theorem derT_comp_derT_inv (h : ConservativeMap) (q : Torus) (u : R2) :
    h.derT (h.inv.torusMap q) (h.inv.derT q u) = u := by
  have hs : (h.comp h.inv).toStep = ConservativeMap.id.toStep :=
    toStep_eq_of_tproj (funext fun x => congrArg tproj (h.right_inv x))
  have := congrArg (fun st : TStep => st.tangent q u) hs
  simp only [toStep] at this
  rw [derT_comp_sd, derT_id_sd] at this
  exact this

theorem L_nonneg : 0 ≤ Sc.L := by linarith [Sc.hL]

/-- Each letter contracts by at most `L` (`bound`). -/
theorem letter_lower (ω : ParamSpace) (a : Bool × Bool) (q : Torus) (u : R2) :
    ‖u‖ ≤ Sc.L * ‖((Sc.pair ω).letterCM a).derT q u‖ := by
  obtain ⟨g, s⟩ := a
  set h := (Sc.pair ω).sel g
  cases s
  · have hl : (Sc.pair ω).letterCM (g, false) = h.inv := rfl
    rw [hl]
    calc ‖u‖ = ‖h.derT (h.inv.torusMap q) (h.inv.derT q u)‖ := by rw [derT_comp_derT_inv]
      _ ≤ ‖h.derT (h.inv.torusMap q)‖ * ‖h.inv.derT q u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Sc.L * ‖h.inv.derT q u‖ := by
          gcongr
          exact (Sc.bound ω g _).1
  · have hl : (Sc.pair ω).letterCM (g, true) = h := rfl
    rw [hl]
    calc ‖u‖ = ‖h.inv.derT (h.torusMap q) (h.derT q u)‖ := by rw [derT_inv_comp_derT]
      _ ≤ ‖h.inv.derT (h.torusMap q)‖ * ‖h.derT q u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Sc.L * ‖h.derT q u‖ := by
          gcongr
          exact (Sc.bound ω g _).2

/-- A signed word of length `m` contracts by at most `L^m`. -/
theorem word_lower (ω : ParamSpace) (w : List (Bool × Bool)) (q : Torus) (u : R2) :
    ‖u‖ ≤ Sc.L ^ w.length * ‖((Sc.pair ω).signedCM w).derT q u‖ := by
  induction w generalizing q u with
  | nil =>
    simp [ConservativePair.signedCM, derT_id_sd]
  | cons a w ih =>
    have h1 := Sc.letter_lower ω a q u
    have h2 := ih (((Sc.pair ω).letterCM a).torusMap q) (((Sc.pair ω).letterCM a).derT q u)
    have hd : ((Sc.pair ω).signedCM (a :: w)).derT q u =
        ((Sc.pair ω).signedCM w).derT (((Sc.pair ω).letterCM a).torusMap q)
          (((Sc.pair ω).letterCM a).derT q u) := by
      simp only [ConservativePair.signedCM, derT_comp_sd]
      rfl
    rw [hd, List.length_cons, pow_succ]
    calc ‖u‖ ≤ Sc.L * ‖((Sc.pair ω).letterCM a).derT q u‖ := h1
      _ ≤ Sc.L * (Sc.L ^ w.length * ‖((Sc.pair ω).signedCM w).derT
            (((Sc.pair ω).letterCM a).torusMap q) (((Sc.pair ω).letterCM a).derT q u)‖) := by
          gcongr
          exact Sc.L_nonneg
      _ = _ := by ring

/-- **The vector at the input of the designated factor has length `≥ L^{-(t+1)} ‖v‖`**
(L851–852), on the far event. -/
theorem multiU_derT_lower (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (ht : t < w.length) (x : Torus) (v : R2)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap x))
    (hfart : Sc.LetterFarChi S ω (i.gen, true) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap x)) :
    ‖v‖ ≤ Sc.L ^ (t + 1) * ‖(Sc.multiU S ω w t i true).derT x v‖ := by
  have hU := Sc.multiU_act_eq S i hi ω w t ht ⟨x, id⟩ hfar hfart
  have hvec : (Sc.multiU S ω w t i true).derT x v =
      (Sc.partialIn S ω i).derT (((Sc.pair ω).signedCM (w.take t)).torusMap x)
        (((Sc.pair ω).signedCM (w.take t)).derT x v) :=
    congrArg (fun J : TJet => J.2 v) hU
  have hlen : (w.take t).length = t := by simp; omega
  have h1 := Sc.word_lower ω (w.take t) x v
  have h2 := Sc.partialIn_lower S i hi ω (((Sc.pair ω).signedCM (w.take t)).torusMap x)
    (((Sc.pair ω).signedCM (w.take t)).derT x v)
  rw [hlen] at h1
  rw [hvec, pow_succ]
  calc ‖v‖ ≤ Sc.L ^ t * ‖((Sc.pair ω).signedCM (w.take t)).derT x v‖ := h1
    _ ≤ Sc.L ^ t * (Sc.L * ‖(Sc.partialIn S ω i).derT
          (((Sc.pair ω).signedCM (w.take t)).torusMap x)
          (((Sc.pair ω).signedCM (w.take t)).derT x v)‖) := by
        gcongr
        exact pow_nonneg Sc.L_nonneg _
    _ = _ := by ring

/-- **Steps 1–2 of `lem:short` for the scheme, with the input-vector bound from
`lem:bounds`** (L847–853). As `short_scheme_bound_of_rho`, with a unit (sup norm) start vector
and `ρ_i = L^{-(t_i+1)}` derived from `bound` and `partial_bound`: the probability of the
event and of all terminal vectors having sup norm `≤ ε₀` is at most
`∏_i C a_i⁻² d_i⁻³ L^{2(t_i+1)} ε₀²`. -/
theorem short_scheme_bound :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ 1 ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
      ∀ (x : Torus) (v : R2), ‖v‖ = 1 → ∀ (w : S → List (Bool × Bool)) (t : S → ℕ)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, true)) →
      ∀ (A : Set ParamSpace), MeasurableSet A →
      (∀ ω ∈ A, ∀ i : S,
        ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
        dist (Sc.chiS ω ((i : FactorIndex).gen, true)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
        (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
        Sc.LetterFarChi S ω ((i : FactorIndex).gen, true) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)) →
      ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw (A ∩ {ω | ∀ i : S, ‖((Sc.pair ω).signedCM (w i)).derT x v‖ ≤ ε₀}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          ENNReal.ofReal (Sc.L ^ (2 * (t i + 1))) * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_scheme_bound_of_rho
  refine ⟨C, d₀, hd₀, fun Sc S hS x v hv w t ht hti A hAm hA ε₀ hε₀ => ?_⟩
  have hL : 0 < Sc.L := by linarith [Sc.hL]
  have h := H Sc S hS x v w t ht hti A hAm (fun i => (Sc.L ^ (t i + 1))⁻¹)
    (fun i => inv_pos.mpr (pow_pos hL _)) (fun ω hω i => by
      obtain ⟨h1, h2, h3, h4⟩ := hA ω hω i
      refine ⟨h1, h2, h3, h4, ?_⟩
      have := Sc.multiU_derT_lower S i i.2 ω (w i) (t i) (ht i) x v h3 h4
      rw [hv] at this
      rw [inv_le_iff_one_le_mul₀ (pow_pos hL _), mul_comm]
      exact this) ε₀ hε₀
  refine h.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [inv_pow, inv_inv, ← pow_mul, mul_comm (t i + 1) 2]

/-! ### Measurability of the event (L1072) -/

theorem measurable_chiS_word (a : Bool × Bool) (u : List (Bool × Bool)) (x : Torus) :
    Measurable fun ω => Sc.chiS ω a (((Sc.pair ω).signedCM u).torusMap x) := by
  obtain ⟨g, s⟩ := a
  cases s
  · exact Sc.measurable_signedCM_torusMap u x
  · have h : (fun ω => Sc.chiS ω (g, true) (((Sc.pair ω).signedCM u).torusMap x)) =
        fun ω => ((Sc.pair ω).signedCM (u ++ [(g, true)])).torusMap x := by
      funext ω
      rw [ConservativePair.torusMap_signedCM_append, ConservativePair.torusMap_signedCM_cons,
        ConservativePair.signedCM, torusMap_id_sd]
      rfl
    rw [h]
    exact Sc.measurable_signedCM_torusMap _ x

theorem measurableSet_letterFarChi (S : Finset FactorIndex) (a : Bool × Bool)
    (m : FactorIndex → Bool) (u : List (Bool × Bool)) (x : Torus) :
    MeasurableSet {ω | Sc.LetterFarChi S ω a m (((Sc.pair ω).signedCM u).torusMap x)} := by
  have h : {ω | Sc.LetterFarChi S ω a m (((Sc.pair ω).signedCM u).torusMap x)} =
      ⋂ r, ⋂ hr : r < (Sc.ord S a.1).length, ⋂ _ : m (Sc.ord S a.1)[r] = false,
        {ω | 4 * (Sc.ord S a.1)[r].size + 2 * Sc.motionC * ampA Sc.ε Sc.κ (Sc.ord S a.1)[r].size <
          dist (Sc.chiS ω a (((Sc.pair ω).signedCM u).torusMap x))
            (tproj (Sc.ord S a.1)[r].centre)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, LetterFarChi]
  rw [h]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((Sc.measurable_chiS_word a u x).dist measurable_const)

/-- **The event of `lem:short` for a list of designated factors** (L847–849): every designated
parameter lies in the cube, every designated positive endpoint lies in the core of its factor,
and every other chosen-factor occurrence satisfies the margin `LetterFarChi`. -/
def shortEvent (S : Finset FactorIndex) (x : Torus) (w : S → List (Bool × Bool)) (t : S → ℕ) :
    Set ParamSpace :=
  {ω | ∀ i : S,
    ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
    dist (Sc.chiS ω ((i : FactorIndex).gen, true)
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
    (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
      (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
    Sc.LetterFarChi S ω ((i : FactorIndex).gen, true) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)}

theorem measurableSet_shortEvent (S : Finset FactorIndex) (x : Torus)
    (w : S → List (Bool × Bool)) (t : S → ℕ) : MeasurableSet (Sc.shortEvent S x w t) := by
  have h : Sc.shortEvent S x w t = ⋂ i : S,
      ((fun ω : ParamSpace => ω i) ⁻¹' Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∩
        {ω | dist (Sc.chiS ω ((i : FactorIndex).gen, true)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size}) ∩
      ((⋂ k, ⋂ hk : k < (w i).length, ⋂ _ : k ≠ t i,
        {ω | Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)}) ∩
        {ω | Sc.LetterFarChi S ω ((i : FactorIndex).gen, true) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)}) := by
    ext ω
    simp only [shortEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, and_assoc]
  rw [h]
  refine MeasurableSet.iInter fun i => ((measurable_pi_apply _ measurableSet_Icc).inter
    (measurableSet_le ((Sc.measurable_chiS_word _ _ x).dist measurable_const)
      measurable_const)).inter ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        MeasurableSet.iInter fun _ => Sc.measurableSet_letterFarChi S _ _ _ x).inter
      (Sc.measurableSet_letterFarChi S _ _ _ x))

/-- `short_scheme_bound` on the event `shortEvent` itself. -/
theorem short_event_bound :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ 1 ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
      ∀ (x : Torus) (v : R2), ‖v‖ = 1 → ∀ (w : S → List (Bool × Bool)) (t : S → ℕ)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, true)) → ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw (Sc.shortEvent S x w t ∩
          {ω | ∀ i : S, ‖((Sc.pair ω).signedCM (w i)).derT x v‖ ≤ ε₀}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          ENNReal.ofReal (Sc.L ^ (2 * (t i + 1))) * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_scheme_bound
  exact ⟨C, d₀, hd₀, fun Sc S hS x v hv w t ht hti ε₀ hε₀ =>
    H Sc S hS x v hv w t ht hti _ (Sc.measurableSet_shortEvent S x w t) (fun ω hω => hω) ε₀ hε₀⟩

/-! ### Privacy gives separation of positive endpoints (L806–812) -/

/-- The inverse of a generator is `L`-Lipschitz for the torus distance. -/
theorem dist_inv_torusMap_le (ω : ParamSpace) (g : Bool) (a b : Torus) :
    dist (((Sc.pair ω).sel g).inv.torusMap a) (((Sc.pair ω).sel g).inv.torusMap b) ≤
      Sc.L * dist a b := by
  set h := ((Sc.pair ω).sel g).inv
  induction a using QuotientAddGroup.induction_on with
  | H p =>
  induction b using QuotientAddGroup.induction_on with
  | H p' =>
  obtain ⟨n, hn⟩ := exists_rep_dist_eq p p'
  have hdiff : ∀ z ∈ (Set.univ : Set R2), DifferentiableAt ℝ h.toFun z := fun z _ =>
    (h.contDiff_toFun.differentiable (by norm_num)) z
  have hbd : ∀ z ∈ (Set.univ : Set R2), ‖fderiv ℝ h.toFun z‖ ≤ Sc.L := fun z _ => by
    rw [← derT_tproj]
    exact (Sc.bound ω g (tproj z)).2
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (Set.mem_univ p)
    (Set.mem_univ (p' + lat n))
  have e1 : h.torusMap (tproj p') = tproj (h.toFun (p' + lat n)) := by
    rw [← torusMap_tproj, tproj_add_lat]
  rw [torusMap_tproj, e1]
  calc dist (tproj (h.toFun p)) (tproj (h.toFun (p' + lat n)))
      ≤ dist (h.toFun p) (h.toFun (p' + lat n)) := by
        rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
        exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ Sc.L * dist p (p' + lat n) := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev p]
        exact hmv
    _ = Sc.L * dist (tproj p) (tproj p') := by rw [hn]

/-- **Privacy separates positive endpoints** (L806–812, forward steps). If two points are at
torus distance `> ρ`, their images under the same generator are at distance `> ρ / L`. -/
theorem dist_chi_gt_of_private (ω : ParamSpace) (g : Bool) (y y' : Torus) {r : ℝ}
    (h : r < dist y y') :
    r / Sc.L < dist (Sc.chiS ω (g, true) y) (Sc.chiS ω (g, true) y') := by
  have hL : 0 < Sc.L := by linarith [Sc.hL]
  have hinv : ∀ z : Torus,
      ((Sc.pair ω).sel g).inv.torusMap (((Sc.pair ω).sel g).torusMap z) = z := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H p =>
      rw [torusMap_tproj, torusMap_tproj]
      exact congrArg tproj (((Sc.pair ω).sel g).left_inv p)
  have := Sc.dist_inv_torusMap_le ω g (((Sc.pair ω).sel g).torusMap y)
    (((Sc.pair ω).sel g).torusMap y')
  rw [hinv, hinv] at this
  rw [div_lt_iff₀ hL]
  show r < dist (((Sc.pair ω).sel g).torusMap y) (((Sc.pair ω).sel g).torusMap y') * Sc.L
  linarith

theorem mem_S_of_mem_ord (S : Finset FactorIndex) (g : Bool) (f : FactorIndex)
    (hf : f ∈ Sc.ord S g) : f ∈ S ∧ f.gen = g := by
  have h := (Sc.order_perm g (chosenOf S g) (chosenOf_gen S g)).2
  rw [← List.mem_toFinset, h] at hf
  simpa [chosenOf] using hf

/-- One comparison: a privately visited designated endpoint in the core of `f` keeps every
other positive endpoint of the same generator out of the `4s + 2 C a_s` disk about `f`. -/
theorem far_of_private_aux (ω : ParamSpace) (g : Bool) (y y' : Torus) (f : FactorIndex) {τ : ℝ}
    (hsep : 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ τ / 2 / Sc.L)
    (hcore : dist (Sc.chiS ω (g, true) y') (tproj f.centre) ≤ f.size)
    (hpriv : τ / 2 < dist y' y) :
    4 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size <
      dist (Sc.chiS ω (g, true) y) (tproj f.centre) := by
  have h := Sc.dist_chi_gt_of_private ω g y' y hpriv
  have h3 := dist_triangle (Sc.chiS ω (g, true) y') (tproj f.centre) (Sc.chiS ω (g, true) y)
  rw [dist_comm (tproj f.centre)] at h3
  linarith

/-- **Privacy gives the margins** (L804–812). Take forward paths `w j` from `x` (all letters
forward), designated steps `t i` (uses of `i`'s generator) whose positive endpoints lie in the
cores of their factors. If every designated vertex is private in the tuple at radius `τ/2`
(farther than `τ/2` from every other vertex `(j, k)`, `k < |w j|`) and
`5 s + 2 C a_s ≤ τ / (2L)` for every designated factor, then every other chosen-factor
occurrence satisfies `LetterFarChi`. -/
theorem letterFarChi_of_private (S : Finset FactorIndex) (x : Torus)
    (w : S → List (Bool × Bool)) (t : S → ℕ) (ht : ∀ i, t i < (w i).length) (ω : ParamSpace)
    {τ : ℝ} (hfwd : ∀ (j : S) k (hk : k < (w j).length), ((w j)[k]).2 = true)
    (hsep : ∀ f ∈ S, 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ τ / 2 / Sc.L)
    (hcore : ∀ i : S, dist (Sc.chiS ω ((i : FactorIndex).gen, true)
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size)
    (hpriv : ∀ (i j : S) k, k < (w j).length → (j, k) ≠ (i, t i) →
      τ / 2 < dist (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)
        (((Sc.pair ω).signedCM ((w j).take k)).torusMap x)) :
    (∀ (j : S) k (hk : k < (w j).length), k ≠ t j → Sc.LetterFarChi S ω (w j)[k]
        (fun _ => false) (((Sc.pair ω).signedCM ((w j).take k)).torusMap x)) ∧
    (∀ i : S, Sc.LetterFarChi S ω ((i : FactorIndex).gen, true) (fun f => decide (f = i))
        (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)) := by
  -- the common step: an occurrence at `(j, k)` with positive letter `(g, true)`
  have key : ∀ (j : S) k, k < (w j).length → ∀ g (m : FactorIndex → Bool),
      (∀ f (hf : f ∈ S), m f = false → (j, k) ≠ (⟨f, hf⟩, t ⟨f, hf⟩)) →
      Sc.LetterFarChi S ω (g, true) m (((Sc.pair ω).signedCM ((w j).take k)).torusMap x) := by
    intro j k hk g m hne r hr hm
    obtain ⟨hfS, hfg⟩ := Sc.mem_S_of_mem_ord S g _ (List.getElem_mem hr)
    set f := (Sc.ord S g)[r]
    have hc := hcore ⟨f, hfS⟩
    simp only at hc
    rw [hfg] at hc
    exact Sc.far_of_private_aux ω g _ _ f (hsep f hfS) hc
      (hpriv ⟨f, hfS⟩ j k hk (hne f hfS hm))
  refine ⟨fun j k hk hkt => ?_, fun i => ?_⟩
  · have ha : (w j)[k] = (((w j)[k]).1, true) := by
      rw [← hfwd j k hk]
    rw [ha]
    refine key j k hk _ _ fun f hf _ h => hkt ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h2, ← h1]
  · refine key i (t i) (ht i) _ _ fun f hf hm h => ?_
    have h1 := congrArg Prod.fst h
    simp only at h1
    have : f = (i : FactorIndex) := (congrArg Subtype.val h1).symm
    simp [this] at hm

/-- **Steps 1–2 of `lem:short` on the privacy event** (L847–853 with L804–812). Forward paths
`w i` from `x` with a unit start vector; designated steps `t i` are uses of `i`'s generator.
On the event that every designated parameter lies in the cube, every designated positive
endpoint lies in the core of its factor, and every designated vertex is private in the tuple
at radius `τ/2`, all terminal vectors have sup norm `≤ ε₀` with probability at most
`∏_i C a_i⁻² d_i⁻³ L^{2(t_i+1)} ε₀²`, provided `5 s + 2 C a_s ≤ τ/(2L)` for the designated
sizes. -/
theorem short_private_bound :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex) {τ : ℝ},
      (∀ i ∈ S, i.size ≤ 1 / 32 ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ 1 ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ ∧
        5 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size ≤ τ / 2 / Sc.L) →
      ∀ (x : Torus) (v : R2), ‖v‖ = 1 → ∀ (w : S → List (Bool × Bool)) (t : S → ℕ)
        (ht : ∀ i, t i < (w i).length),
      (∀ (j : S) k (hk : k < (w j).length), ((w j)[k]).2 = true) →
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, true)) → ∀ ε₀ : ℝ, 0 ≤ ε₀ →
      paramLaw ({ω | ∀ i : S,
          ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((i : FactorIndex).gen, true)
            (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
            (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
          ∀ (j : S) k, k < (w j).length → (j, k) ≠ (i, t i) →
            τ / 2 < dist (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)
              (((Sc.pair ω).signedCM ((w j).take k)).torusMap x)} ∩
          {ω | ∀ i : S, ‖((Sc.pair ω).signedCM (w i)).derT x v‖ ≤ ε₀}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          ENNReal.ofReal (Sc.L ^ (2 * (t i + 1))) * ENNReal.ofReal (ε₀ ^ 2) := by
  obtain ⟨C, d₀, hd₀, H⟩ := short_event_bound
  refine ⟨C, d₀, hd₀, fun Sc S τ hS x v hv w t ht hfwd hti ε₀ hε₀ => ?_⟩
  refine (measure_mono (Set.inter_subset_inter_left _ fun ω hω => ?_)).trans
    (H Sc S (fun i hi => ⟨(hS i hi).1, (hS i hi).2.1, (hS i hi).2.2.1, (hS i hi).2.2.2.1⟩)
      x v hv w t ht hti ε₀ hε₀)
  have hfar := Sc.letterFarChi_of_private S x w t ht ω hfwd (fun f hf => (hS f hf).2.2.2.2)
    (fun i => (hω i).2.1) (fun i j k hk hne => (hω i).2.2 j k hk hne)
  exact fun i => ⟨(hω i).1, (hω i).2.1, hfar.1 i, hfar.2 i⟩

/-- **Distinct designated factors** (L849): two designated vertices private from each other at
radius `τ/2`, using the same generator, whose positive endpoints lie in the cores of factors
`f`, `f'` with `2s < τ/(2L)`, have `f ≠ f'`. -/
theorem factor_ne_of_private (ω : ParamSpace) (g : Bool) (y y' : Torus) (f f' : FactorIndex)
    {τ : ℝ} (hsep : 2 * f.size ≤ τ / 2 / Sc.L)
    (hc : dist (Sc.chiS ω (g, true) y) (tproj f.centre) ≤ f.size)
    (hc' : dist (Sc.chiS ω (g, true) y') (tproj f'.centre) ≤ f'.size)
    (hpriv : τ / 2 < dist y y') : f ≠ f' := by
  rintro rfl
  have h := Sc.dist_chi_gt_of_private ω g y y' hpriv
  have h3 := dist_triangle (Sc.chiS ω (g, true) y) (tproj f.centre) (Sc.chiS ω (g, true) y')
  rw [dist_comm (tproj f.centre)] at h3
  linarith

end FactorScheme

end TorusEoA




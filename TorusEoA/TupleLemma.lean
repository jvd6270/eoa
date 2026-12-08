import TorusEoA.ShortLemmaFinal
import TorusEoA.FrameDensity

/-!
# A fixed tuple and a fine box (`lem:tuple`, steps 1–2 and the box volume)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:tuple`, L1017–1034. This is the frame analogue of `lem:short` (`ShortLemma.lean`,
`ShortLemmaFinal.lean`): for `q` designated factors (one per path, forward or inverse), the
first jets `(w(y), D_y w)` of the paths have joint law at most `∏ C a_s⁻² d_s⁻³ (m ⊗ H)`, by
`lem:delete` and the frame density of `lem:affine` (3) started from the standard frame `I`;
the box `3D` has `m ⊗ H` volume `≤ C M e^{−18T}`.

Frames are stored by rows (`RowFrame`, `frameOf`); `H = frameHaar`.

## Main results

* `measurePreserving_toFun`: the lift of a conservative map preserves Lebesgue measure on `ℝ²`
  (change of variables, `|det| = 1`).
* `liftAct`, `measurePreserving_liftAct`: a frozen suffix `V` acts on (lifted point, frame) by
  `(p, D) ↦ (V(c + p), D_{c+p} V · D)`, preserving `m ⊗ H` (L541–543).
* `affPre`: the forward (`s = true`) or inverse (`s = false`) affine factor acting on
  (point, frame), centred at the factor centre, with input point `u` and input frame `D_in`.
* `affJet_law_le`, `factorJetOut_test_le`: **one designated factor followed by a frozen
  suffix**: the law of the terminal lifted jet is `≤ C a⁻² d⁻³ (m ⊗ H)`.
* `tuple_product_bound`: **steps 1–2 of `lem:tuple` in comparison form, lifted jets**: for a
  product test `∏ T_i ⊆ ∏ (ℝ² × RowFrame)`, probability `≤ ∏ C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`.
* `cellAt`, `torusFrameMass`, `prod_mass_le_cell`, `injOn_tproj_image`: the `m ⊗ H` mass of a
  test set of (torus point, frame), computed on a unit cell; a fundamental-domain comparison
  (the factor outputs lie in a ball of radius `1/4`, on which `p ↦ tproj (V p)` is injective).
* `factorJetOut_torus_test_le`, `tuple_product_bound_torus`: the same bounds for tests on
  torus jets, with `torusFrameMass`.
* `FactorScheme.tuple_scheme_bound`: **the scheme instantiation** for signed paths with forward
  designated uses; `FactorScheme.tuple_scheme_bound_signed`: the same for designated uses of
  either sign. Hypotheses as in `short_scheme_bound` (cube, `χ` in the core, `LetterFarChi`).
  Inverse uses need `factor_inv_affine` (`K_i⁻¹` is affine with derivative `exp(−d E)` on the
  image of the core), `multiU_act_eq_inv` and `inv_input_near` (the input of `K_i⁻¹` is
  `K_i` of a point within `C a_s` of `χ`), and `tuple_cmp` (the comparison for one path).
* `frameBox_volume_le`, `tuple_box_volume`: **the box volume** (L1025–1027): a box with position
  square of side `δₚ` and matrix entries in intervals of width `δ`, second-row entries bounded
  by `M`, has `m ⊗ H` volume `≤ δₚ² · 4 M δ³`; for `δₚ = 3e^{−6T}`, `δ = 3e^{−2T}` this is
  `≤ 972 M e^{−18T}`. `torusFrameMass_le_box`, `tuple_box_torus_mass`: the same bound for the
  torus box (`3e^{−6T} < 1`).
* `FactorScheme.letterFarChi_of_private_signed`, `FactorScheme.tuple_private_bound`: for
  **reduced signed paths**, privacy of the designated vertices at radius `τ/2` (all vertex
  occurrences, terminal ones included) gives the margins (the `h`-relative site of a use of
  the opposite sign is the next vertex, `chiS_flip`; reduction excludes the only collision,
  L802–804), and the bound of `tuple_scheme_bound_signed` holds on the privacy event.

## Not yet formalized

* The union over lists (one internal time and one size-`s_r` core per path,
  `(C n s^{-2})^q` lists, the a.s. cube condition) and the asymptotics
  `(C n s^{-2} a_s^{-2} d_s^{-3})^q e^{-18qT} = e^{-18qT + o(T)}` (eq:order).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-! ### Conservative maps preserve Lebesgue measure on the lift -/

theorem ConservativeMap.injective_toFun (V : ConservativeMap) : Function.Injective V.toFun :=
  fun a b h => by
    have := congrArg V.invFun h
    rwa [V.left_inv, V.left_inv] at this

/-- **The lift of a conservative map preserves Lebesgue measure on `ℝ²`** (change of variables,
`|det D V| = 1`). -/
theorem measurePreserving_toFun (V : ConservativeMap) :
    MeasurePreserving V.toFun (volume : Measure R2) volume := by
  have hdiff : ∀ x, HasFDerivAt V.toFun (fderiv ℝ V.toFun x) x := fun x =>
    ((V.contDiff_toFun.differentiable (by norm_num)) x).hasFDerivAt
  have hsurj : Function.Surjective V.toFun := fun y => ⟨V.invFun y, V.right_inv y⟩
  have hmeas : Measurable V.toFun := V.contDiff_toFun.continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs]
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure R2) (hmeas hs)
    (fun x _ => (hdiff x).hasFDerivWithinAt) V.injective_toFun.injOn
  rw [Set.image_preimage_eq s hsurj] at h
  rw [← h]
  simp [V.abs_det]

/-! ### A frozen suffix acting on (lifted point, frame) -/

/-- The matrix of a plane operator: `LinearMap.toMatrix'` agrees with `planeToMat`. -/
theorem toMatrix'_eq_planeToMat (X : PlaneOp) :
    LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) = planeToMat X := by
  ext i j
  rw [planeToMat_apply, LinearMap.toMatrix'_apply]
  rfl

/-- The derivative matrix of the suffix `V` at `c + q`. -/
def liftMat (V : ConservativeMap) (c q : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ V.toFun (c + q) : R2 →ₗ[ℝ] R2)

theorem continuous_liftMat (V : ConservativeMap) (c : R2) : Continuous (liftMat V c) := by
  have h : liftMat V c = fun q => planeToMat (fderiv ℝ V.toFun (c + q)) :=
    funext fun q => toMatrix'_eq_planeToMat _
  rw [h]
  exact continuous_planeToMat.comp
    ((V.contDiff_toFun.continuous_fderiv (by norm_num)).comp (continuous_const.add continuous_id))

theorem abs_det_liftMat (V : ConservativeMap) (c q : R2) : |(liftMat V c q).det| = 1 := by
  rw [liftMat, LinearMap.det_toMatrix']
  exact V.abs_det (c + q)

/-- **The action of a frozen suffix on (lifted point, frame)**, in coordinates centred at `c`:
`(p, D) ↦ (V(c + p), D_{c+p} V · D)`. -/
def liftAct (V : ConservativeMap) (c : R2) (z : R2 × RowFrame) : R2 × RowFrame :=
  (V.toFun (c + z.1), frameLmul (liftMat V c z.1) z.2)

theorem continuous_frameLmul_liftMat (V : ConservativeMap) (c : R2) :
    Continuous (fun z : R2 × RowFrame => frameLmul (liftMat V c z.1) z.2) := by
  have hA : Continuous fun z : R2 × RowFrame => liftMat V c z.1 :=
    (continuous_liftMat V c).comp continuous_fst
  have e : ∀ i j, Continuous fun z : R2 × RowFrame => liftMat V c z.1 i j :=
    fun i j => hA.matrix_elem i j
  unfold frameLmul
  exact (((e 0 0).smul (continuous_fst.comp continuous_snd)).add
      ((e 0 1).smul (continuous_snd.comp continuous_snd))).prodMk
    (((e 1 0).smul (continuous_fst.comp continuous_snd)).add
      ((e 1 1).smul (continuous_snd.comp continuous_snd)))

theorem measurable_liftAct (V : ConservativeMap) (c : R2) : Measurable (liftAct V c) :=
  ((V.contDiff_toFun.continuous.comp (continuous_const.add continuous_fst)).prodMk
    (continuous_frameLmul_liftMat V c)).measurable

/-- **A frozen suffix preserves `m ⊗ H`** on (lifted point, frame) (L541–543). -/
theorem measurePreserving_liftAct (V : ConservativeMap) (c : R2) :
    MeasurePreserving (liftAct V c) ((volume : Measure R2).prod frameHaar)
      ((volume : Measure R2).prod frameHaar) := by
  have hf : MeasurePreserving (fun q : R2 => V.toFun (c + q)) volume volume :=
    (measurePreserving_toFun V).comp (measurePreserving_add_left volume c)
  exact measurePreserving_point_frame hf (liftMat V c)
    (continuous_frameLmul_liftMat V c).measurable (abs_det_liftMat V c)

/-- The frame part of `liftAct` is the frame of the composition with the derivative. -/
theorem liftAct_frameOf (V : ConservativeMap) (c p : R2) (Y : PlaneOp) :
    liftAct V c (p, frameOf Y) =
      (V.toFun (c + p), frameOf ((fderiv ℝ V.toFun (c + p)).comp Y)) := by
  rw [liftAct, frameOf_comp_left]
  rfl

/-! ### One designated factor, forward or inverse -/

/-- **The affine factor on (point, frame)**, in coordinates centred at the factor centre, with
coefficients `z = (e, b)`, input point `u` and input frame `D_in`: forward (`s = true`)
`(exp(d E(e)) u + a b, exp(d E(e)) D_in)`, inverse (`s = false`)
`(exp(−d E(e)) (u − a b), exp(−d E(e)) D_in)` (`lem:affine` (3)). -/
def affPre (a d : ℝ) (s : Bool) (u : R2) (Din : PlaneOp) (z : Params × R2) : R2 × RowFrame :=
  if s then
    (NormedSpace.exp (d • traceless z.1) u + a • z.2,
      frameOf ((NormedSpace.exp (d • traceless z.1)).comp Din))
  else
    (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
      frameOf ((NormedSpace.exp ((-d) • traceless z.1)).comp Din))

theorem affPre_false (a d : ℝ) (u : R2) (Din : PlaneOp) :
    affPre a d false u Din = fun z : Params × R2 =>
      (NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2),
        frameOf ((NormedSpace.exp ((-d) • traceless z.1)).comp Din)) := by
  funext z; simp [affPre]

theorem affPre_true (a d : ℝ) (u : R2) (Din : PlaneOp) :
    affPre a d true u Din = fun z : Params × R2 =>
      (NormedSpace.exp (d • traceless z.1) u + a • z.2,
        frameOf ((NormedSpace.exp (d • traceless z.1)).comp Din)) := by
  funext z; simp [affPre]

theorem measurable_affPre (a d : ℝ) (s : Bool) (u : R2) (Din : PlaneOp) :
    Measurable (affPre a d s u Din) := by
  cases s
  · rw [affPre_false]
    exact (((continuous_exp_planeOp.comp ((traceless.continuous.comp continuous_fst).const_smul
      (-d))).clm_apply (continuous_const.sub (continuous_snd.const_smul a))).prodMk
      (continuous_frameOf.comp ((continuous_exp_planeOp.comp
        ((traceless.continuous.comp continuous_fst).const_smul (-d))).clm_comp
          continuous_const))).measurable
  · rw [affPre_true]
    exact ((((continuous_exp_planeOp.comp ((traceless.continuous.comp continuous_fst).const_smul
      d)).clm_apply continuous_const).add (continuous_snd.const_smul a)).prodMk
      (continuous_frameOf.comp ((continuous_exp_planeOp.comp
        ((traceless.continuous.comp continuous_fst).const_smul d)).clm_comp
          continuous_const))).measurable

private theorem smul_measure_mono {α : Type*} [MeasurableSpace α] {c c' : ℝ≥0∞} (h : c ≤ c')
    (μ : Measure α) : c • μ ≤ c' • μ := by
  intro B
  simp only [smul_apply, smul_eq_mul]
  gcongr

/-- `lem:affine` (3) for either sign, with `d > 0`. -/
theorem affPre_law_le : ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < d → d ≤ d₀ →
    ∀ (s : Bool) (u : R2) (Din : PlaneOp), |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
    (matrixLaw.prod translationLaw).map (affPre a d s u Din) ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (d ^ 3)⁻¹) •
        (volume : Measure R2).prod frameHaar := by
  obtain ⟨Cf, -, df, hdf, Hf⟩ := frame_density_forward
  obtain ⟨Ci, -, di, hdi, Hi⟩ := frame_density_inverse
  refine ⟨Cf + Ci, min df di, lt_min hdf hdi, fun a d ha hd hdd s u Din hDin => ?_⟩
  have had : |d| = d := abs_of_pos hd
  have hd' : 0 < |d| := by rwa [had]
  cases s
  · have h := Hi a d ha hd' (by rw [had]; exact hdd.trans (min_le_right _ _)) u Din hDin
    rw [had] at h
    rw [affPre_false]
    refine h.trans (smul_measure_mono ?_ _)
    gcongr
    exact_mod_cast le_add_self
  · have h := Hf a d ha hd' (by rw [had]; exact hdd.trans (min_le_left _ _)) u Din hDin
    rw [had] at h
    rw [affPre_true]
    refine h.trans (smul_measure_mono ?_ _)
    gcongr
    exact_mod_cast le_self_add

/-- **One designated factor followed by a frozen suffix** (frame analogue of
`affine_terminal_test_le`): the law of the terminal lifted jet `liftAct V c ∘ affPre` is at
most `C a⁻² d⁻³ (m ⊗ H)`, uniformly in the input point, the input frame (`|det| = 1`), the
centre and the suffix. -/
theorem affJet_law_le : ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (a d : ℝ), 0 < a → 0 < d → d ≤ d₀ →
    ∀ (s : Bool) (c u : R2) (Din : PlaneOp), |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
    ∀ V : ConservativeMap,
    (matrixLaw.prod translationLaw).map (liftAct V c ∘ affPre a d s u Din) ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (d ^ 3)⁻¹) •
        (volume : Measure R2).prod frameHaar := by
  obtain ⟨C, d₀, hd₀, H⟩ := affPre_law_le
  refine ⟨C, d₀, hd₀, fun a d ha hd hdd s c u Din hDin V => ?_⟩
  rw [← Measure.map_map (measurable_liftAct V c) (measurable_affPre a d s u Din)]
  refine (Measure.map_mono (H a d ha hd hdd s u Din hDin) (measurable_liftAct V c)).trans ?_
  rw [Measure.map_smul _ (measurable_liftAct V c).aemeasurable,
    (measurePreserving_liftAct V c).map_eq]

/-- The terminal lifted jet of a designated use (sign `s`) of factor `i` with parameter `θ`,
input point `x` (lifted, in plane coordinates), input frame `D_in` and frozen suffix `V`:
`liftAct V (centre) (affPre a_s d_s s (x − centre) D_in (e, b))`. -/
def factorJetOut (ε κ : ℝ) (i : FactorIndex) (s : Bool) (x : R2) (Din : PlaneOp)
    (V : ConservativeMap) (θ : FactorParam) : R2 × RowFrame :=
  liftAct V i.centre (affPre (ampA ε κ i.size) (ampD ε κ i.size) s (x - i.centre) Din (toEB θ))

theorem measurable_factorJetOut (ε κ : ℝ) (i : FactorIndex) (s : Bool) (x : R2) (Din : PlaneOp)
    (V : ConservativeMap) : Measurable (factorJetOut ε κ i s x Din V) :=
  (measurable_liftAct V i.centre).comp ((measurable_affPre _ _ s _ Din).comp measurable_toEB)

/-- The single-factor test for the scheme's factor law: for any measurable test
`T ⊆ ℝ² × RowFrame`, `factorLaw {θ : jet ∈ T} ≤ C a_s⁻² d_s⁻³ (m ⊗ H)(T)`. -/
theorem factorJetOut_test_le : ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (ε κ : ℝ) (i : FactorIndex),
    0 < ampA ε κ i.size → 0 < ampD ε κ i.size → ampD ε κ i.size ≤ d₀ →
    ∀ (s : Bool) (x : R2) (Din : PlaneOp), |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
    ∀ (V : ConservativeMap) (T : Set (R2 × RowFrame)), MeasurableSet T →
    factorLaw (factorJetOut ε κ i s x Din V ⁻¹' T) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ i.size ^ 2)⁻¹ *
        ENNReal.ofReal (ampD ε κ i.size ^ 3)⁻¹ * ((volume : Measure R2).prod frameHaar) T := by
  obtain ⟨C, d₀, hd₀, H⟩ := affJet_law_le
  refine ⟨C, d₀, hd₀, fun ε κ i ha hd hdd s x Din hDin V T hT => ?_⟩
  have hm := (measurable_liftAct V i.centre).comp
    (measurable_affPre (ampA ε κ i.size) (ampD ε κ i.size) s (x - i.centre) Din)
  have hpre : factorJetOut ε κ i s x Din V ⁻¹' T =
      toEB ⁻¹' ((liftAct V i.centre ∘
        affPre (ampA ε κ i.size) (ampD ε κ i.size) s (x - i.centre) Din) ⁻¹' T) := rfl
  rw [hpre]
  refine (Measure.le_map_apply measurable_toEB.aemeasurable _).trans ?_
  rw [factorLaw_map_toEB, ← Measure.map_apply hm hT]
  exact H _ _ ha hd hdd s i.centre _ Din hDin V T

/-! ### From lifted jets to torus jets: a fundamental-domain comparison -/

/-- The unit cell `∏_k [o_k, o_k + 1)` anchored at `o`. -/
def cellAt (o : R2) : Set R2 := {q | ∀ k, q k ∈ Ico (o k) (o k + 1)}

theorem measurableSet_cellAt (o : R2) : MeasurableSet (cellAt o) := by
  have : cellAt o = Set.pi univ fun k => Ico (o k) (o k + 1) := by
    ext q; simp [cellAt]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- **The `m ⊗ H` mass of a test set of (torus point, frame)**, computed on the unit cell
anchored at `o` (it does not depend on `o`; we only use the inequalities below). -/
def torusFrameMass (o : R2) (T : Set (Torus × RowFrame)) : ℝ≥0∞ :=
  ((volume : Measure R2).prod frameHaar) {z | z.1 ∈ cellAt o ∧ (tproj z.1, z.2) ∈ T}

theorem measurable_tprojFrame : Measurable (fun z : R2 × RowFrame => (tproj z.1, z.2)) :=
  (continuous_tproj.measurable.comp measurable_fst).prodMk measurable_snd

theorem lat_injective : Function.Injective lat := fun n m h => by
  funext k
  have := congrFun h k
  simp only [lat] at this
  exact_mod_cast this

/-- **Fundamental-domain comparison.** If `P ⊆ ℝ² × RowFrame` is invariant under lattice
translations of the position and `tproj` is injective on `E`, then the `m ⊗ H` mass of `P` over
`E` is at most its mass over a unit cell. -/
theorem prod_mass_le_cell {P : Set (R2 × RowFrame)} (hP : MeasurableSet P)
    (hinv : ∀ (n : Fin 2 → ℤ) (z : R2 × RowFrame), (z.1 + lat n, z.2) ∈ P ↔ z ∈ P)
    {E : Set R2} (hE : MeasurableSet E) (hinj : InjOn tproj E) (o : R2) :
    ((volume : Measure R2).prod frameHaar) (P ∩ E ×ˢ univ) ≤
      ((volume : Measure R2).prod frameHaar) (P ∩ cellAt o ×ˢ univ) := by
  set μ := (volume : Measure R2).prod frameHaar
  let G : (Fin 2 → ℤ) → Set R2 := fun n => cellAt o ∩ (· + lat n) ⁻¹' E
  let σ : (Fin 2 → ℤ) → R2 × RowFrame → R2 × RowFrame := fun n => Prod.map (· - lat n) id
  have hσ : ∀ n, MeasurePreserving (σ n) μ μ := fun n =>
    (measurePreserving_sub_right volume (lat n)).prod (MeasurePreserving.id frameHaar)
  have hG : ∀ n, MeasurableSet (G n) := fun n =>
    (measurableSet_cellAt o).inter (hE.preimage (measurable_add_const (lat n)))
  have hPG : ∀ n, MeasurableSet (P ∩ G n ×ˢ univ) := fun n =>
    hP.inter ((hG n).prod MeasurableSet.univ)
  have hcover : P ∩ E ×ˢ univ ⊆ ⋃ n, σ n ⁻¹' (P ∩ G n ×ˢ univ) := by
    rintro z ⟨hzP, hzE, -⟩
    let n : Fin 2 → ℤ := fun k => ⌊z.1 k - o k⌋
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_, mem_univ _⟩
    · have := (hinv n (z.1 - lat n, z.2)).1
      simp only [sub_add_cancel] at this
      exact this hzP
    · refine ⟨fun k => ?_, ?_⟩
      · have h1 := Int.floor_le (z.1 k - o k)
        have h2 := Int.lt_floor_add_one (z.1 k - o k)
        simp only [σ, Prod.map_fst, Pi.sub_apply, lat, n]
        constructor <;> linarith
      · simp only [σ, Prod.map_fst, Set.mem_preimage, sub_add_cancel]
        exact hzE
  have hdisj : Pairwise (Function.onFun Disjoint fun n => P ∩ G n ×ˢ univ) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun z hz hz' => hnm ?_
    have e1 : z.1 + lat n ∈ E := hz.2.1.2
    have e2 : z.1 + lat m ∈ E := hz'.2.1.2
    have ht : tproj (z.1 + lat n) = tproj (z.1 + lat m) := by
      rw [tproj_add_lat, tproj_add_lat]
    exact lat_injective (add_left_cancel (hinj e1 e2 ht))
  calc μ (P ∩ E ×ˢ univ) ≤ μ (⋃ n, σ n ⁻¹' (P ∩ G n ×ˢ univ)) := measure_mono hcover
    _ ≤ ∑' n, μ (σ n ⁻¹' (P ∩ G n ×ˢ univ)) := measure_iUnion_le _
    _ = ∑' n, μ (P ∩ G n ×ˢ univ) := by
        congr 1; funext n
        exact (hσ n).measure_preimage (hPG n).nullMeasurableSet
    _ = μ (⋃ n, P ∩ G n ×ˢ univ) := (measure_iUnion hdisj hPG).symm
    _ ≤ μ (P ∩ cellAt o ×ˢ univ) := by
        refine measure_mono (Set.iUnion_subset fun n => ?_)
        exact Set.inter_subset_inter_right _ (Set.prod_mono Set.inter_subset_left le_rfl)

/-- An integer vector of sup norm `< 1` vanishes. -/
theorem lat_eq_zero_of_norm_lt {n : Fin 2 → ℤ} (h : ‖lat n‖ < 1) : n = 0 := by
  funext k
  have hk : |(n k : ℝ)| < 1 := by
    have := (norm_le_pi_norm (lat n) k).trans_lt h
    simpa [lat, Real.norm_eq_abs] using this
  have : |n k| < 1 := by exact_mod_cast hk
  simpa using Int.abs_lt_one_iff.mp this

/-- The positions `V(c + p)` with `‖p‖ ≤ 1/4` project injectively to the torus. -/
theorem injOn_tproj_image (V : ConservativeMap) (c : R2) :
    InjOn tproj {q : R2 | ‖V.invFun q - c‖ ≤ 1 / 4} := by
  intro q hq q' hq' h
  obtain ⟨n, rfl⟩ := (tproj_eq_iff q q').1 h
  have hinv := V.invFun_add_lat q n
  simp only [Set.mem_ofPred_eq] at hq hq'
  rw [hinv] at hq'
  have hm : ‖lat (V.B.mulVec n)‖ < 1 := by
    have : lat (V.B.mulVec n) = (V.invFun q + lat (V.B.mulVec n) - c) - (V.invFun q - c) := by
      abel
    rw [this]
    calc _ ≤ ‖V.invFun q + lat (V.B.mulVec n) - c‖ + ‖V.invFun q - c‖ := norm_sub_le _ _
      _ < 1 := by linarith
  have h0 := lat_eq_zero_of_norm_lt hm
  have hq2 : V.invFun (q + lat n) = V.invFun q := by
    rw [hinv, h0]; simp
  have := congrArg V.toFun hq2
  rw [V.right_inv, V.right_inv] at this
  exact this.symm

/-- `e ∈ matrixBox` has norm `≤ 1`. -/
theorem norm_le_one_of_mem_matrixBox {e : Params} (he : e ∈ matrixBox) : ‖e‖ ≤ 1 := by
  change e.1 ∈ coefSquare ∧ e.2 ∈ Icc (-1 : ℝ) 1 at he
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun i => abs_le.mpr ⟨he.1.1 i, he.1.2 i⟩, abs_le.mpr he.2⟩

/-- On the coefficient box, the affine factor sends inputs with `‖u‖ ≤ ρ₀`, `a ≤ ρ₀` into
the ball of radius `1/4`. -/
theorem exists_affPre_small : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (a d : ℝ), 0 < a → a ≤ ρ₀ → |d| ≤ 1 →
    ∀ (s : Bool) (u : R2) (Din : PlaneOp), ‖u‖ ≤ ρ₀ → ∀ z ∈ matrixBox ×ˢ coefSquare,
    ‖(affPre a d s u Din z).1‖ ≤ 1 / 4 := by
  obtain ⟨R₀, hR₀, hR⟩ := exists_exp_bound
  refine ⟨1 / (8 * (R₀ + 1)), by positivity, fun a d ha haρ hd s u Din hu z hz => ?_⟩
  have hb : ‖a • z.2‖ ≤ 1 / (8 * (R₀ + 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc a * ‖z.2‖ ≤ 1 / (8 * (R₀ + 1)) * 1 := by
          gcongr
          exact norm_le_one_of_mem_coefSquare hz.2
      _ = _ := mul_one _
  have hρ : R₀ * (1 / (8 * (R₀ + 1))) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ' : 1 / (8 * (R₀ + 1)) ≤ 1 / 8 := by
    gcongr; linarith
  cases s
  · rw [affPre_false]
    have hE : ‖NormedSpace.exp ((-d) • traceless z.1)‖ ≤ R₀ :=
      hR z.1 hz.1 (-d) (by rwa [abs_neg])
    calc ‖NormedSpace.exp ((-d) • traceless z.1) (u - a • z.2)‖
        ≤ ‖NormedSpace.exp ((-d) • traceless z.1)‖ * ‖u - a • z.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ R₀ * (1 / (8 * (R₀ + 1)) + 1 / (8 * (R₀ + 1))) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add hu hb)
      _ ≤ 1 / 4 := by linarith
  · rw [affPre_true]
    have hE : ‖NormedSpace.exp (d • traceless z.1)‖ ≤ R₀ := hR z.1 hz.1 d hd
    calc ‖NormedSpace.exp (d • traceless z.1) u + a • z.2‖
        ≤ ‖NormedSpace.exp (d • traceless z.1) u‖ + ‖a • z.2‖ := norm_add_le _ _
      _ ≤ R₀ * (1 / (8 * (R₀ + 1))) + 1 / (8 * (R₀ + 1)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ ≤ 1 / 4 := by linarith

/-- **The single-factor test on torus jets**: for a measurable test `T ⊆ Torus × RowFrame`,
`factorLaw {θ : (tproj p_out, frame) ∈ T} ≤ C a_s⁻² d_s⁻³ · torusFrameMass o T` for every
anchor `o`, provided the input point is within `ρ₀` of the centre and `a_s ≤ ρ₀` (`ρ₀`
absolute). -/
theorem factorJetOut_torus_test_le : ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧
    ∀ (ε κ : ℝ) (i : FactorIndex),
    0 < ampA ε κ i.size → ampA ε κ i.size ≤ ρ₀ → 0 < ampD ε κ i.size → ampD ε κ i.size ≤ d₀ →
    ∀ (s : Bool) (x : R2) (Din : PlaneOp), ‖x - i.centre‖ ≤ ρ₀ →
    |LinearMap.det (Din : R2 →ₗ[ℝ] R2)| = 1 →
    ∀ (V : ConservativeMap) (T : Set (Torus × RowFrame)), MeasurableSet T → ∀ o : R2,
    factorLaw {θ | (tproj (factorJetOut ε κ i s x Din V θ).1,
        (factorJetOut ε κ i s x Din V θ).2) ∈ T} ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ i.size ^ 2)⁻¹ *
        ENNReal.ofReal (ampD ε κ i.size ^ 3)⁻¹ * torusFrameMass o T := by
  obtain ⟨C, d₀, hd₀, H⟩ := affJet_law_le
  obtain ⟨ρ₀, hρ₀, hsmall⟩ := exists_affPre_small
  refine ⟨C, min d₀ 1, ρ₀, lt_min hd₀ one_pos, hρ₀,
    fun ε κ i ha haρ hd hdd s x Din hx hDin V T hT o => ?_⟩
  set a := ampA ε κ i.size
  set d := ampD ε κ i.size
  set c := i.centre
  set Ψ := liftAct V c ∘ affPre a d s (x - c) Din
  have hΨ : Measurable Ψ := (measurable_liftAct V c).comp (measurable_affPre a d s _ Din)
  set Q : Set (R2 × RowFrame) := (fun z : R2 × RowFrame => (tproj z.1, z.2)) ⁻¹' T
  have hQ : MeasurableSet Q := measurable_tprojFrame hT
  set E : Set R2 := {q : R2 | ‖V.invFun q - c‖ ≤ 1 / 4}
  have hE : MeasurableSet E := measurableSet_le
    ((V.contDiff_invFun.continuous.sub continuous_const).norm.measurable) measurable_const
  have hQE : MeasurableSet (Q ∩ E ×ˢ univ) := hQ.inter (hE.prod MeasurableSet.univ)
  have hsub : Ψ ⁻¹' Q ⊆ Ψ ⁻¹' (Q ∩ E ×ˢ univ) ∪ (matrixBox ×ˢ coefSquare)ᶜ := by
    intro z hz
    by_cases hzb : z ∈ matrixBox ×ˢ coefSquare
    · left
      refine ⟨hz, ?_, mem_univ _⟩
      have h := hsmall a d ha haρ (by rw [abs_of_pos hd]; exact hdd.trans (min_le_right _ _))
        s (x - c) Din hx z hzb
      show ‖V.invFun (V.toFun (c + (affPre a d s (x - c) Din z).1)) - c‖ ≤ 1 / 4
      rw [V.left_inv, add_sub_cancel_left]
      exact h
    · right; exact hzb
  have hpre : {θ | (tproj (factorJetOut ε κ i s x Din V θ).1,
      (factorJetOut ε κ i s x Din V θ).2) ∈ T} = toEB ⁻¹' (Ψ ⁻¹' Q) := rfl
  rw [hpre]
  refine (Measure.le_map_apply measurable_toEB.aemeasurable _).trans ?_
  rw [factorLaw_map_toEB]
  calc (matrixLaw.prod translationLaw) (Ψ ⁻¹' Q)
      ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' (Q ∩ E ×ˢ univ) ∪ (matrixBox ×ˢ coefSquare)ᶜ) :=
        measure_mono hsub
    _ ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' (Q ∩ E ×ˢ univ)) +
          (matrixLaw.prod translationLaw) (matrixBox ×ˢ coefSquare)ᶜ := measure_union_le _ _
    _ = ((matrixLaw.prod translationLaw).map Ψ) (Q ∩ E ×ˢ univ) := by
        rw [prod_law_compl_box_square, add_zero, Measure.map_apply hΨ hQE]
    _ ≤ (((C : ℝ≥0∞) * ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal (d ^ 3)⁻¹) •
          (volume : Measure R2).prod frameHaar) (Q ∩ E ×ˢ univ) :=
        H a d ha hd (hdd.trans (min_le_left _ _)) s c (x - c) Din hDin V _
    _ ≤ _ := by
        rw [smul_apply, smul_eq_mul]
        gcongr
        refine (prod_mass_le_cell hQ (fun n z => ?_) hE (injOn_tproj_image V c) o).trans
          (measure_mono fun z hz => ⟨hz.2.1, hz.1⟩)
        simp only [Q, Set.mem_preimage, tproj_add_lat]

/-! ### Several designated factors: the product bound -/

/-- **Steps 1–2 of `lem:tuple` in comparison form** (L1029–1031): `q` designated factors, one
per path, forward or inverse (`sgn`). Let `S` be the finite set of designated factors. Suppose
that on the event `A`, for every `i ∈ S`, the (lifted) terminal jet `Φ ω i ∈ ℝ² × RowFrame` of
the path designated at `i` equals the comparison `factorJetOut` with input point `x i ω`, input
frame `D_in i ω` (`|det| = 1`, no lower bound needed) and suffix `V i ω`, all depending only on
the parameters off `S` (for the scheme: `multiU`/`multiV`, see `delete_pointwise_multi_of_far`).
Then for every product test `∏ T_i` the probability that `A` holds and every jet lies in its
test is at most `∏_{i ∈ S} C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`, with absolute `C`, `d₀`. -/
theorem tuple_product_bound :
    ∃ C : ℝ≥0, ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (ε κ : ℝ) (S : Finset FactorIndex),
      (∀ i ∈ S, 0 < ampA ε κ i.size ∧ 0 < ampD ε κ i.size ∧ ampD ε κ i.size ≤ d₀) →
      ∀ (sgn : S → Bool) {A : Set ParamSpace}, MeasurableSet A →
      ∀ {Φ : ParamSpace → S → R2 × RowFrame}, Measurable Φ →
      ∀ (x : S → ParamSpace → R2) (Din : S → ParamSpace → PlaneOp)
        (V : S → ParamSpace → ConservativeMap),
      (∀ i ω, |LinearMap.det (Din i ω : R2 →ₗ[ℝ] R2)| = 1) →
      (∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
        x i ω = x i ω' ∧ Din i ω = Din i ω' ∧ V i ω = V i ω') →
      (∀ ω ∈ A, ∀ i : S,
        Φ ω i = factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω) (ω i)) →
      ∀ T : S → Set (R2 × RowFrame), (∀ i, MeasurableSet (T i)) →
      paramLaw (A ∩ {ω | ∀ i, Φ ω i ∈ T i}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD ε κ (i : FactorIndex).size ^ 3)⁻¹ *
          ((volume : Measure R2).prod frameHaar) (T i) := by
  obtain ⟨C, d₀, hd₀, H⟩ := factorJetOut_test_le
  refine ⟨C, d₀, hd₀, fun ε κ S hS sgn A hA Φ hΦ x Din V hDin hfz hcomp T hT => ?_⟩
  have hset : {ω | ∀ i, Φ ω i ∈ T i} = Φ ⁻¹' Set.pi univ T := by
    ext ω
    simp
  rw [hset]
  refine delete_prob_pi_test S hA hΦ (fun _ => univ)
    (fun i ω => factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω))
    (fun i ω => measurable_factorJetOut _ _ _ _ _ _ _) (fun i ω ω' h => by
      obtain ⟨h1, h2, h3⟩ := hfz i ω ω' h
      rw [h1, h2, h3]) (fun ω hω i => ⟨mem_univ _, hcomp ω hω i⟩) T hT _ fun i ω' => ?_
  obtain ⟨ha, hd, hdd⟩ := hS i i.2
  rw [Measure.restrict_univ]
  exact H ε κ i ha hd hdd (sgn i) (x i ω') (Din i ω') (hDin i ω') (V i ω') (T i) (hT i)

/-- **Steps 1–2 of `lem:tuple` on torus jets** (comparison form). As `tuple_product_bound`,
with the jets `Φ ω i ∈ Torus × RowFrame` equal on `A` to the projections of the comparison
jets, input points within `ρ₀` of the centres and `a_i ≤ ρ₀`: for every product test
`∏ T_i ⊆ ∏ (Torus × RowFrame)` and anchors `o`, the probability of `A` and all jets in their
tests is `≤ ∏ C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`, with `(m ⊗ H)(T_i)` computed on a unit cell
(`torusFrameMass`). -/
theorem tuple_product_bound_torus :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (ε κ : ℝ) (S : Finset FactorIndex),
      (∀ i ∈ S, 0 < ampA ε κ i.size ∧ ampA ε κ i.size ≤ ρ₀ ∧ 0 < ampD ε κ i.size ∧
        ampD ε κ i.size ≤ d₀) →
      ∀ (sgn : S → Bool) {A : Set ParamSpace}, MeasurableSet A →
      ∀ {Φ : ParamSpace → S → Torus × RowFrame}, Measurable Φ →
      ∀ (x : S → ParamSpace → R2) (Din : S → ParamSpace → PlaneOp)
        (V : S → ParamSpace → ConservativeMap),
      (∀ i ω, ‖x i ω - (i : FactorIndex).centre‖ ≤ ρ₀ ∧
        |LinearMap.det (Din i ω : R2 →ₗ[ℝ] R2)| = 1) →
      (∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
        x i ω = x i ω' ∧ Din i ω = Din i ω' ∧ V i ω = V i ω') →
      (∀ ω ∈ A, ∀ i : S, Φ ω i =
        (tproj (factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω) (ω i)).1,
          (factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω) (ω i)).2)) →
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw (A ∩ {ω | ∀ i, Φ ω i ∈ T i}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA ε κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD ε κ (i : FactorIndex).size ^ 3)⁻¹ *
          torusFrameMass (o i) (T i) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := factorJetOut_torus_test_le
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀,
    fun ε κ S hS sgn A hA Φ hΦ x Din V hxD hfz hcomp T hT o => ?_⟩
  have hset : {ω | ∀ i, Φ ω i ∈ T i} = Φ ⁻¹' Set.pi univ T := by
    ext ω
    simp
  rw [hset]
  refine delete_prob_pi_test S hA hΦ (fun _ => univ)
    (fun i ω θ => (tproj (factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω) θ).1,
      (factorJetOut ε κ i (sgn i) (x i ω) (Din i ω) (V i ω) θ).2))
    (fun i ω => measurable_tprojFrame.comp (measurable_factorJetOut _ _ _ _ _ _ _))
    (fun i ω ω' h => by
      obtain ⟨h1, h2, h3⟩ := hfz i ω ω' h
      rw [h1, h2, h3]) (fun ω hω i => ⟨mem_univ _, hcomp ω hω i⟩) T hT _ fun i ω' => ?_
  obtain ⟨ha, haρ, hd, hdd⟩ := hS i i.2
  rw [Measure.restrict_univ]
  exact H ε κ i ha haρ hd hdd (sgn i) (x i ω') (Din i ω') (hxD i ω').1 (hxD i ω').2 (V i ω')
    (T i) (hT i) (o i)

/-! ### The scheme instantiation (forward designated uses, signed paths) -/

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-- The first jet `(w(x), D_x w)` of the signed path `w` from `x`, with the derivative as a
frame (rows). -/
def pathJet (ω : ParamSpace) (w : List (Bool × Bool)) (x : Torus) : Torus × RowFrame :=
  (((Sc.pair ω).signedCM w).torusMap x, frameOf (((Sc.pair ω).signedCM w).derT x))

theorem measurable_pathJet (w : List (Bool × Bool)) (x : Torus) :
    Measurable fun ω => Sc.pathJet ω w x :=
  (Sc.measurable_signedCM_torusMap w x).prodMk
    (continuous_frameOf.measurable.comp (Sc.measurable_signedCM_derT w x))

/-- **Steps 1–2 of `lem:tuple` for the scheme** (L1029–1031), designated uses forward. `S` is
the set of designated factors, one per path, indexed by `S` itself. Path `i` is the signed
word `w i` from the common source `x`, started with the standard frame `I`; its step `t i` is a
forward use of `i`'s generator. On the event `A`, suppose for every `i`: `ω i` lies in the
cube, the positive endpoint `χ` of the designated step lies in the core (distance `≤ s` from
the centre), and every other chosen-factor occurrence satisfies `LetterFarChi`. If
`2s ≤ ρ₀`, `C a_s < s`, `a_s ≤ ρ₀`, `d_s ≤ d₀`, then for every product test
`∏ T_i ⊆ ∏ (Torus × RowFrame)` the probability that `A` holds and every jet
`(w_i(x), D_x w_i)` lies in `T_i` is `≤ ∏_i C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)` (computed on unit
cells anchored anywhere). No lower bound on the input frame is needed (`|det| = 1`). -/
theorem tuple_scheme_bound :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, 2 * i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
      ∀ (x : Torus) (w : S → List (Bool × Bool)) (t : S → ℕ)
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
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw (A ∩ {ω | ∀ i : S, Sc.pathJet ω (w i) x ∈ T i}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          torusFrameMass (o i) (T i) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := tuple_product_bound_torus
  -- shrink the threshold so that `2s ≤ 1/16`, i.e. `l ≥ 5` (`factor_affine`)
  refine ⟨C, d₀, min ρ₀ (1 / 16), hd₀, lt_min hρ₀ (by norm_num),
    fun Sc S hS0 x w t ht hti A hAm hA T hT o => ?_⟩
  have hS : ∀ i ∈ S, 2 * i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
      ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ := fun i hi =>
    ⟨(hS0 i hi).1.trans (min_le_left _ _), (hS0 i hi).2.1,
      (hS0 i hi).2.2.1.trans (min_le_left _ _), (hS0 i hi).2.2.2⟩
  have hl5 : ∀ i ∈ S, 5 ≤ i.l := fun i hi =>
    FactorIndex.five_le_l_of_size_le i
      (by linarith [(hS0 i hi).1, min_le_right ρ₀ (1 / 16 : ℝ)])
  let Upt : S → ParamSpace → Torus := fun i ω => (Sc.multiU S ω (w i) (t i) i true).torusMap x
  let xin : S → ParamSpace → R2 := fun i ω =>
    if dist (tproj (i : FactorIndex).centre) (Upt i ω) < 2 * (i : FactorIndex).size then
      nearLift (i : FactorIndex).centre (Upt i ω) else (i : FactorIndex).centre
  let Din : S → ParamSpace → PlaneOp := fun i ω => (Sc.multiU S ω (w i) (t i) i true).derT x
  let Vf : S → ParamSpace → ConservativeMap := fun i ω => Sc.multiV S ω (w i) (t i) i true
  let Φ : ParamSpace → S → Torus × RowFrame := fun ω i => Sc.pathJet ω (w i) x
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => Sc.measurable_pathJet (w i) x
  have hS' : ∀ i ∈ S, 0 < ampA Sc.ε Sc.κ i.size ∧ ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧
      0 < ampD Sc.ε Sc.κ i.size ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ := fun i hi =>
    ⟨Sc.ampA_pos i, (hS i hi).2.2.1, div_pos (Sc.ampA_pos i) (size_pos i), (hS i hi).2.2.2⟩
  have hbd : ∀ i ω, ‖xin i ω - (i : FactorIndex).centre‖ ≤ ρ₀ ∧
      |LinearMap.det (Din i ω : R2 →ₗ[ℝ] R2)| = 1 := by
    intro i ω
    refine ⟨?_, (Sc.multiU S ω (w i) (t i) i true).abs_det_derT x⟩
    have hs := (hS i i.2).1
    simp only [xin]
    split_ifs with h
    · rw [← dist_eq_norm, dist_comm, dist_nearLift]
      linarith
    · simp [hρ₀.le]
  have hfz : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
      xin i ω = xin i ω' ∧ Din i ω = Din i ω' ∧ Vf i ω = Vf i ω' := by
    intro i ω ω' h
    simp [xin, Din, Vf, Upt, Sc.multiU_eq S h, Sc.multiV_eq S h]
  have hset : {ω | ∀ i : S, Sc.pathJet ω (w i) x ∈ T i} = {ω | ∀ i, Φ ω i ∈ T i} := rfl
  rw [hset]
  refine H Sc.ε Sc.κ S hS' (fun _ => true) hAm hΦ xin Din Vf hbd hfz (fun ω hω i => ?_) T hT o
  obtain ⟨hθ, hcore, hfar, hfart⟩ := hA ω hω i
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
  have key := Sc.delete_pointwise_multi_of_far S i i.2 ω (w i) (t i) true (ht i) (hti i)
    ⟨x, id⟩ hfar hfart
  have hpos : ((Sc.pair ω).signedCM (w i)).torusMap x =
      (Vf i ω).torusMap ((Sc.factorS i ω true).torusMap (Upt i ω)) := congrArg Sigma.fst key
  have hder : ((Sc.pair ω).signedCM (w i)).derT x =
      ((Vf i ω).derT ((Sc.factorS i ω true).torusMap (Upt i ω))).comp
        (((Sc.factorS i ω true).derT (Upt i ω)).comp (Din i ω)) :=
    ContinuousLinearMap.ext fun v => congrArg (fun J : TJet => J.2 v) key
  have hK : Sc.factorS i ω true = Sc.factor i (ω i) := rfl
  set a := ampA Sc.ε Sc.κ (i : FactorIndex).size
  set d := ampD Sc.ε Sc.κ (i : FactorIndex).size
  set c := (i : FactorIndex).centre
  have hKpt : (Sc.factorS i ω true).torusMap (Upt i ω) =
      tproj (c + (NormedSpace.exp (d • traceless (toEB (ω i)).1) (xin i ω - c) +
        a • (toEB (ω i)).2)) := by
    rw [hK, ← hx, Sc.factor_torusMap_affine i (ω i) (hl5 i i.2) hθ' _ hxn, factorAffine,
      exp_tracelessMat_mulVec, add_assoc]
    rfl
  have hKder : (Sc.factorS i ω true).derT (Upt i ω) =
      NormedSpace.exp (d • traceless (toEB (ω i)).1) := by
    ext1 v
    rw [hK, ← hx, Sc.factor_derT_affine i (ω i) (hl5 i i.2) hθ' _ hxn, exp_tracelessMat_mulVec]
  simp only [Φ, pathJet, factorJetOut, affPre_true, liftAct_frameOf]
  rw [hpos, hder, hKpt, hKder]
  rfl

end FactorScheme

/-! ### Inverse designated uses -/

theorem exp_comp_exp_neg (X : PlaneOp) (v : R2) :
    NormedSpace.exp X (NormedSpace.exp (-X) v) = v := by
  have h : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.neg_right (Commute.refl X))
      ((NormedSpace.expSeries_radius_eq_top ℝ PlaneOp).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ PlaneOp).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  have := congrArg (fun M : PlaneOp => M v) h
  simpa using this

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-- **The inverse factor on the image of the core.** If `u` lies in the open `2s`-disk and the
parameter is in the cube, then `K⁻¹` sends `tproj (factorAffine u)` to `tproj u`, with
derivative `exp(−d E(e))`. -/
theorem factor_inv_affine (i : FactorIndex) (θ : FactorParam) (hl : 5 ≤ i.l)
    (hθ : ∀ k, θ k ∈ Set.Icc (-1 : ℝ) 1) (u : R2) (hu : ‖u - i.centre‖ < 2 * i.size) :
    (Sc.factor i θ).inv.torusMap (tproj (factorAffine Sc.ε Sc.κ i θ u)) = tproj u ∧
    (Sc.factor i θ).inv.derT (tproj (factorAffine Sc.ε Sc.κ i θ u)) =
      NormedSpace.exp ((-ampD Sc.ε Sc.κ i.size) • traceless (toEB θ).1) := by
  set K := Sc.factor i θ
  have hK : K.torusMap (tproj u) = tproj (factorAffine Sc.ε Sc.κ i θ u) :=
    Sc.factor_torusMap_affine i θ hl hθ u hu
  rw [← hK]
  refine ⟨?_, ?_⟩
  · show tproj (K.invFun (K.toFun u)) = tproj u
    rw [K.left_inv]
  · ext1 v
    set X := ampD Sc.ε Sc.κ i.size • traceless (toEB θ).1
    have hd : K.derT (tproj u) (NormedSpace.exp (-X) v) = v := by
      rw [Sc.factor_derT_affine i θ hl hθ u hu, exp_tracelessMat_mulVec, exp_comp_exp_neg]
    have h := derT_inv_comp_derT K (tproj u) (NormedSpace.exp (-X) v)
    rw [hd] at h
    rw [h, show (-ampD Sc.ε Sc.κ i.size) • traceless (toEB θ).1 = -X from
      neg_smul (ampD Sc.ε Sc.κ i.size) (traceless (toEB θ).1)]

/-- The part of the expansion of `i`'s generator after `K_i` (pieces and other chosen
factors); its inverse is the actual path to the input of `K_i⁻¹` in an inverse use. -/
noncomputable def sufIn (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) :
    ConservativeMap :=
  composeList (expMaps (Sc.pc S ω i.gen) (Sc.kf ω) ((Sc.ord S i.gen).drop (Sc.pos S i + 1))
    (Sc.pos S i + 1) ++ [Sc.pc S ω i.gen (Sc.ord S i.gen).length])

/-- **The frozen prefix `U` of an inverse designated use is the actual path up to the input of
`K_i⁻¹`**, value and derivative, when all other chosen-factor occurrences are far. -/
theorem multiU_act_eq_inv (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap j.1))
    (hfart : Sc.LetterFarChi S ω (i.gen, false) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap j.1)) :
    (Sc.multiU S ω w t i false).toStep.act j =
      (Sc.sufIn S ω i).inv.toStep.act (((Sc.pair ω).signedCM (w.take t)).toStep.act j) := by
  rw [multiU, toStep_composeList_append, comp_act]
  have hpre : (composeList (kept (Sc.pathExp S ω (w.take t)))).toStep.act j =
      ((Sc.pair ω).signedCM (w.take t)).toStep.act j := by
    rw [Sc.delete_pointwise_multi_none_of_far S ω (w.take t) j fun k hk => ?_]
    · rfl
    · have hkt : k < t := by simp at hk; omega
      rw [List.take_take, min_eq_left hkt.le, List.getElem_take]
      exact hfar k (by simp at hk; omega) hkt.ne
  rw [hpre]
  set J := ((Sc.pair ω).signedCM (w.take t)).toStep.act j
  have hJ : J.1 = ((Sc.pair ω).signedCM (w.take t)).torusMap j.1 := rfl
  have hsafe := Sc.safe_letterExp S ω (i.gen, false) (fun f => decide (f = i)) J
    (Sc.letterFar_of_chi S ω _ _ _ (hJ ▸ hfart))
  rw [Sc.letterExp_desig S ω i hi false, toMarked_append] at hsafe
  have hs := safe_of_append_left J _ _ hsafe
  have hb : Sc.beforeS S ω i false = invRev (Sc.afterF S ω i) := rfl
  rw [hb] at hs ⊢
  rw [← compareRun_toMarked, ← delete_eq _ _ hs, run_toMarked, invRev_map_snd,
    toStep_composeList_inv_rev]
  congr 3
  simp [afterF, expPre_map_snd, sufIn]

/-- **The input of `K_i⁻¹` is the image under `K_i` of a point within `C a_s` of `χ`**
(L535–539 for an inverse use, as in `letterFar_of_chi`). -/
theorem inv_input_near (S : Finset FactorIndex) (ω : ParamSpace) (i : FactorIndex) (hi : i ∈ S)
    (x' : R2) :
    ∃ u : R2, (Sc.factor i (ω i)).torusMap (tproj u) = (Sc.sufIn S ω i).inv.torusMap (tproj x') ∧
      dist (tproj u) (tproj x') ≤ Sc.motionC * ampA Sc.ε Sc.κ i.size := by
  have hmem := Sc.mem_ord S i hi
  set g := i.gen with hg
  set o := Sc.ord S g with ho
  set r := Sc.pos S i with hrdef
  have hr : r < o.length := List.idxOf_lt_length_of_mem hmem
  have hor : o[r] = i := List.getElem_idxOf hr
  set sel := (Sc.pair ω).sel g
  set x := sel.invFun x'
  have hsel : sel.toFun x = x' := sel.right_inv x'
  set pre := composeList (expMaps (Sc.pc S ω g) (Sc.kf ω) (o.take r) 0 ++ [Sc.pc S ω g r])
  set K := Sc.kf ω o[r]
  set suf := Sc.sufIn S ω i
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
  have hinput : suf.inv.torusMap (tproj x') = tproj z := by
    show tproj (suf.invFun x') = tproj z
    apply suf.tproj_eq_of_tproj_toFun_eq
    rw [suf.right_inv, hz]
  have hmot := Sc.motion_multi S ω g x r hr
  rw [ConservativeMap.torusMap_tproj, hsel, hor] at hmot
  have hK : K = Sc.factor i (ω i) := by
    show Sc.factor o[r] (ω o[r]) = Sc.factor i (ω i)
    rw [hor]
  refine ⟨u, ?_, hmot⟩
  rw [hinput, ← hK]
  rfl

end FactorScheme

/-! ### The scheme instantiation for signed designated uses -/

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-- The frozen (lifted) input point of the designated factor: the lift nearest the centre of
the endpoint of the frozen prefix `U`, if it lies within `3s` of the centre. -/
noncomputable def tupleIn (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (i : FactorIndex) (s : Bool) (x : Torus) : R2 :=
  if dist (tproj i.centre) ((Sc.multiU S ω w t i s).torusMap x) ≤ 3 * i.size then
    nearLift i.centre ((Sc.multiU S ω w t i s).torusMap x) else i.centre

theorem tupleIn_norm_le (S : Finset FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool))
    (t : ℕ) (i : FactorIndex) (s : Bool) (x : Torus) :
    ‖Sc.tupleIn S ω w t i s x - i.centre‖ ≤ 3 * i.size := by
  unfold tupleIn
  split_ifs with h
  · rw [← dist_eq_norm, dist_comm, dist_nearLift]
    exact h
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (size_pos i).le

/-- **The comparison for one path, either sign** (L1029–1031): on the far event, with the
designated parameter in the cube and `χ` in the core, the jet of the path is the projection of
the comparison jet `factorJetOut` with frozen input point `tupleIn`, input frame `D_x U` and
suffix `V`. -/
theorem tuple_cmp {R₀ : ℝ} (hR₀ : 0 < R₀) (hR : ∀ e ∈ matrixBox, ∀ d : ℝ, |d| ≤ 1 →
      ‖NormedSpace.exp (d • traceless e)‖ ≤ R₀)
    (S : Finset FactorIndex) (i : FactorIndex) (hi : i ∈ S) (hl : 5 ≤ i.l)
    (hsz : Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size) (hd1 : ampD Sc.ε Sc.κ i.size ≤ 1)
    (hsmall : (2 * R₀ + 3) * i.size + ampA Sc.ε Sc.κ i.size < 1)
    (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ) (s : Bool) (ht : t < w.length)
    (hti : w[t] = (i.gen, s)) (x : Torus)
    (hθ : ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1))
    (hcore : dist (Sc.chiS ω (i.gen, s) (((Sc.pair ω).signedCM (w.take t)).torusMap x))
      (tproj i.centre) ≤ i.size)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → Sc.LetterFarChi S ω w[k] (fun _ => false)
      (((Sc.pair ω).signedCM (w.take k)).torusMap x))
    (hfart : Sc.LetterFarChi S ω (i.gen, s) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (w.take t)).torusMap x)) :
    Sc.pathJet ω w x =
      (tproj (factorJetOut Sc.ε Sc.κ i s (Sc.tupleIn S ω w t i s x)
          ((Sc.multiU S ω w t i s).derT x) (Sc.multiV S ω w t i s) (ω i)).1,
        (factorJetOut Sc.ε Sc.κ i s (Sc.tupleIn S ω w t i s x)
          ((Sc.multiU S ω w t i s).derT x) (Sc.multiV S ω w t i s) (ω i)).2) := by
  have hθ' : ∀ k, ω i k ∈ Set.Icc (-1 : ℝ) 1 := fun k => ⟨hθ.1 k, hθ.2 k⟩
  have key := Sc.delete_pointwise_multi_of_far S i hi ω w t s ht hti ⟨x, id⟩ hfar hfart
  set Upt := (Sc.multiU S ω w t i s).torusMap x with hUptdef
  set V := Sc.multiV S ω w t i s
  set Din := (Sc.multiU S ω w t i s).derT x
  have hpos : ((Sc.pair ω).signedCM w).torusMap x =
      V.torusMap ((Sc.factorS i ω s).torusMap Upt) := congrArg Sigma.fst key
  have hder : ((Sc.pair ω).signedCM w).derT x =
      (V.derT ((Sc.factorS i ω s).torusMap Upt)).comp (((Sc.factorS i ω s).derT Upt).comp Din) :=
    ContinuousLinearMap.ext fun v => congrArg (fun J : TJet => J.2 v) key
  set a := ampA Sc.ε Sc.κ i.size
  set d := ampD Sc.ε Sc.κ i.size
  set c := i.centre
  set y := ((Sc.pair ω).signedCM (w.take t)).torusMap x
  have hbox : toEB (ω i) ∈ matrixBox ×ˢ coefSquare := by
    rw [← Set.mem_preimage, toEB_preimage_box]
    exact hθ
  obtain ⟨xin, hxin_def⟩ : ∃ z, nearLift c Upt = z := ⟨_, rfl⟩
  have htx : tproj xin = Upt := by rw [← hxin_def]; exact tproj_nearLift _ _
  have hxc : dist (tproj c) Upt = ‖xin - c‖ := by
    rw [← hxin_def, ← dist_eq_norm, dist_comm (nearLift c Upt) c, dist_nearLift]
  have hdpos : 0 < d := div_pos (Sc.ampA_pos i) (size_pos i)
  cases s
  · -- inverse designated use
    have hU := Sc.multiU_act_eq_inv S i hi ω w t ⟨x, id⟩ hfar hfart
    have hUpt : Upt = (Sc.sufIn S ω i).inv.torusMap y := congrArg Sigma.fst hU
    obtain ⟨x', hx'⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨u, hKu, hdu⟩ := Sc.inv_input_near S ω i hi x'
    have hx'' : tproj x' = y := hx'
    rw [hx'', ← hUpt] at hKu
    rw [hx''] at hdu
    have hcore' : dist y (tproj c) ≤ i.size := hcore
    have hKdisp : dist Upt (tproj u) ≤ Sc.motionC * a := by
      rw [← hKu]
      exact Sc.factor_disp i (ω i) u
    have hcu : dist (tproj c) (tproj u) ≤ i.size + Sc.motionC * a := by
      have := dist_triangle (tproj c) y (tproj u)
      rw [dist_comm (tproj c) y, dist_comm y (tproj u)] at this
      linarith
    have hUc : dist (tproj c) Upt ≤ 3 * i.size := by
      have := dist_triangle (tproj c) (tproj u) Upt
      rw [dist_comm (tproj u) Upt] at this
      linarith
    have hxin : Sc.tupleIn S ω w t i false x = xin := by
      unfold tupleIn
      rw [ite_eq_left hUc, hxin_def]
    obtain ⟨u', hu'_def⟩ : ∃ z, nearLift c (tproj u) = z := ⟨_, rfl⟩
    have hu' : ‖u' - c‖ < 2 * i.size := by
      rw [← hu'_def, ← dist_eq_norm, dist_comm, dist_nearLift]
      linarith
    have htu' : tproj u' = tproj u := by rw [← hu'_def]; exact tproj_nearLift _ _
    have hfA : tproj (factorAffine Sc.ε Sc.κ i (ω i) u') = Upt := by
      rw [← Sc.factor_torusMap_affine i (ω i) hl hθ' u' hu', htu']
      exact hKu
    set E := NormedSpace.exp (d • traceless (toEB (ω i)).1)
    have hfAform : factorAffine Sc.ε Sc.κ i (ω i) u' = c + (E (u' - c) + a • (toEB (ω i)).2) := by
      rw [factorAffine, exp_tracelessMat_mulVec, add_assoc]
      rfl
    have hfAeq : factorAffine Sc.ε Sc.κ i (ω i) u' = xin := by
      obtain ⟨n, hn⟩ := (tproj_eq_iff _ _).1 (hfA.trans htx.symm)
      have hEn : ‖E‖ ≤ R₀ := hR _ hbox.1 d (by rw [abs_of_pos hdpos]; exact hd1)
      have hb : ‖a • (toEB (ω i)).2‖ ≤ a := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Sc.ampA_pos i)]
        calc a * ‖(toEB (ω i)).2‖ ≤ a * 1 :=
              mul_le_mul_of_nonneg_left (norm_le_one_of_mem_coefSquare hbox.2) (Sc.ampA_pos i).le
          _ = a := mul_one a
      have hfAc : ‖factorAffine Sc.ε Sc.κ i (ω i) u' - c‖ ≤ R₀ * (2 * i.size) + a := by
        rw [hfAform, add_sub_cancel_left]
        calc ‖E (u' - c) + a • (toEB (ω i)).2‖ ≤ ‖E (u' - c)‖ + ‖a • (toEB (ω i)).2‖ :=
              norm_add_le _ _
          _ ≤ ‖E‖ * ‖u' - c‖ + a := add_le_add (ContinuousLinearMap.le_opNorm _ _) hb
          _ ≤ R₀ * (2 * i.size) + a := by
              gcongr
      have hlat : ‖lat n‖ < 1 := by
        have e : lat n = (xin - c) - (factorAffine Sc.ε Sc.κ i (ω i) u' - c) := by
          rw [hn]; abel
        rw [e]
        calc _ ≤ ‖xin - c‖ + ‖factorAffine Sc.ε Sc.κ i (ω i) u' - c‖ := norm_sub_le _ _
          _ ≤ 3 * i.size + (R₀ * (2 * i.size) + a) := by
              gcongr
              rw [← hxc]
              exact hUc
          _ < 1 := by linarith
      rw [hn, lat_eq_zero_of_norm_lt hlat]
      simp
    have hinvA := Sc.factor_inv_affine i (ω i) hl hθ' u' hu'
    have hKpt : (Sc.factorS i ω false).torusMap Upt = tproj u' := by
      rw [← htx, ← hfAeq]
      exact hinvA.1
    have hKder : (Sc.factorS i ω false).derT Upt =
        NormedSpace.exp ((-d) • traceless (toEB (ω i)).1) := by
      rw [← htx, ← hfAeq]
      exact hinvA.2
    have hu'eq : c + NormedSpace.exp ((-d) • traceless (toEB (ω i)).1)
        (xin - c - a • (toEB (ω i)).2) = u' := by
      have e1 : xin - c - a • (toEB (ω i)).2 = E (u' - c) := by
        rw [← hfAeq, hfAform]; abel
      have e2 : (-d) • traceless (toEB (ω i)).1 = -(d • traceless (toEB (ω i)).1) :=
        neg_smul d (traceless (toEB (ω i)).1)
      rw [e1, e2]
      have := exp_comp_exp_neg (-(d • traceless (toEB (ω i)).1)) (u' - c)
      rw [neg_neg] at this
      rw [this]
      abel
    simp only [pathJet, factorJetOut, affPre_false, liftAct_frameOf, hxin]
    rw [hu'eq, hpos, hder, hKpt, hKder]
    rfl
  · -- forward designated use
    have hU := Sc.multiU_act_eq S i hi ω w t ht ⟨x, id⟩ hfar hfart
    have hUpt : Upt = (Sc.partialIn S ω i).torusMap y := congrArg Sigma.fst hU
    have hin : dist (tproj c) Upt < 2 * i.size := by
      set χ := Sc.chiS ω (i.gen, true) y
      have h1 := Sc.dist_partialIn_chi S i hi ω y
      have h3 := dist_triangle (tproj c) χ Upt
      have e1 : dist (tproj c) χ = dist χ (tproj c) := dist_comm _ _
      have e2 : dist χ Upt = dist ((Sc.partialIn S ω i).torusMap y) χ := by
        rw [dist_comm, hUpt]
      linarith
    have hUc : dist (tproj c) Upt ≤ 3 * i.size := by linarith [size_pos i]
    have hxin : Sc.tupleIn S ω w t i true x = xin := by
      unfold tupleIn
      rw [ite_eq_left hUc, hxin_def]
    have hxn : ‖xin - c‖ < 2 * i.size := by rw [← hxc]; exact hin
    have hK : Sc.factorS i ω true = Sc.factor i (ω i) := rfl
    have hKpt : (Sc.factorS i ω true).torusMap Upt =
        tproj (c + (NormedSpace.exp (d • traceless (toEB (ω i)).1) (xin - c) +
          a • (toEB (ω i)).2)) := by
      rw [hK, ← htx, Sc.factor_torusMap_affine i (ω i) hl hθ' _ hxn, factorAffine,
        exp_tracelessMat_mulVec, add_assoc]
      rfl
    have hKder : (Sc.factorS i ω true).derT Upt =
        NormedSpace.exp (d • traceless (toEB (ω i)).1) := by
      ext1 v
      rw [hK, ← htx, Sc.factor_derT_affine i (ω i) hl hθ' _ hxn, exp_tracelessMat_mulVec]
    simp only [pathJet, factorJetOut, affPre_true, liftAct_frameOf, hxin]
    rw [hpos, hder, hKpt, hKder]
    rfl

/-- **Steps 1–2 of `lem:tuple` for the scheme, signed designated uses** (L1029–1031). `S` is
the set of designated factors, one per path, indexed by `S` itself. Path `i` is the signed
word `w i` from the common source `x`, started with the standard frame `I`; its step `t i` is
a use of `i`'s generator with sign `sgn i` (forward or inverse). On the event `A`, suppose for
every `i`: `ω i` lies in the cube, the positive endpoint `χ` of the designated step lies in the
core (distance `≤ s` from the centre), and every other chosen-factor occurrence satisfies
`LetterFarChi`. If `s ≤ ρ₀`, `C a_s < s`, `a_s ≤ ρ₀`, `d_s ≤ d₀` (`ρ₀`, `d₀`, `C` absolute),
then for every product test `∏ T_i ⊆ ∏ (Torus × RowFrame)` the probability that `A` holds and
every jet `(w_i(x), D_x w_i)` lies in `T_i` is `≤ ∏_i C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`, with
`(m ⊗ H)(T_i)` computed on unit cells anchored anywhere. The input frame `D_x U` has
`|det| = 1`; no lower bound is needed. -/
theorem tuple_scheme_bound_signed :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
      ∀ (x : Torus) (w : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, sgn i)) →
      ∀ (A : Set ParamSpace), MeasurableSet A →
      (∀ ω ∈ A, ∀ i : S,
        ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
        dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
        (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
        Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)) →
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw (A ∩ {ω | ∀ i : S, Sc.pathJet ω (w i) x ∈ T i}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          torusFrameMass (o i) (T i) := by
  obtain ⟨C, d₁, ρ₁, hd₁, hρ₁, H⟩ := tuple_product_bound_torus
  obtain ⟨R₀, hR₀, hR⟩ := exists_exp_bound
  refine ⟨C, min d₁ 1, min (min (ρ₁ / 3) (1 / (4 * (R₀ + 2)))) (1 / 32), lt_min hd₁ one_pos,
    lt_min (lt_min (by positivity) (by positivity)) (by norm_num),
    fun Sc S hS x w t sgn ht hti A hAm hA T hT o => ?_⟩
  set ρ₀ := min (min (ρ₁ / 3) (1 / (4 * (R₀ + 2)))) (1 / 32)
  have hρa : ρ₀ ≤ ρ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hρb : ρ₀ * (4 * (R₀ + 2)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  -- `s ≤ 1/32` gives `l ≥ 5` (`factor_affine`)
  have hρc : ρ₀ ≤ 1 / 32 := min_le_right _ _
  let xin : S → ParamSpace → R2 := fun i ω => Sc.tupleIn S ω (w i) (t i) i (sgn i) x
  let Din : S → ParamSpace → PlaneOp := fun i ω => (Sc.multiU S ω (w i) (t i) i (sgn i)).derT x
  let Vf : S → ParamSpace → ConservativeMap := fun i ω => Sc.multiV S ω (w i) (t i) i (sgn i)
  let Φ : ParamSpace → S → Torus × RowFrame := fun ω i => Sc.pathJet ω (w i) x
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => Sc.measurable_pathJet (w i) x
  have hS' : ∀ i ∈ S, 0 < ampA Sc.ε Sc.κ i.size ∧ ampA Sc.ε Sc.κ i.size ≤ ρ₁ ∧
      0 < ampD Sc.ε Sc.κ i.size ∧ ampD Sc.ε Sc.κ i.size ≤ d₁ := fun i hi =>
    ⟨Sc.ampA_pos i, (hS i hi).2.2.1.trans (hρa.trans (by linarith)),
      div_pos (Sc.ampA_pos i) (size_pos i), (hS i hi).2.2.2.trans (min_le_left _ _)⟩
  have hbd : ∀ i ω, ‖xin i ω - (i : FactorIndex).centre‖ ≤ ρ₁ ∧
      |LinearMap.det (Din i ω : R2 →ₗ[ℝ] R2)| = 1 := by
    intro i ω
    refine ⟨(Sc.tupleIn_norm_le S ω (w i) (t i) i (sgn i) x).trans ?_,
      (Sc.multiU S ω (w i) (t i) i (sgn i)).abs_det_derT x⟩
    have := (hS i i.2).1
    linarith
  have hfz : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
      xin i ω = xin i ω' ∧ Din i ω = Din i ω' ∧ Vf i ω = Vf i ω' := by
    intro i ω ω' h
    simp [xin, Din, Vf, tupleIn, Sc.multiU_eq S h, Sc.multiV_eq S h]
  have hset : {ω | ∀ i : S, Sc.pathJet ω (w i) x ∈ T i} = {ω | ∀ i, Φ ω i ∈ T i} := rfl
  rw [hset]
  refine H Sc.ε Sc.κ S hS' sgn hAm hΦ xin Din Vf hbd hfz (fun ω hω i => ?_) T hT o
  obtain ⟨hθ, hcore, hfar, hfart⟩ := hA ω hω i
  obtain ⟨hs, hsz, ha, hd⟩ := hS i i.2
  have hsmall : (2 * R₀ + 3) * (i : FactorIndex).size + ampA Sc.ε Sc.κ (i : FactorIndex).size
      < 1 := by
    have h1 : R₀ * (i : FactorIndex).size ≤ R₀ * ρ₀ := mul_le_mul_of_nonneg_left hs hR₀.le
    nlinarith
  exact Sc.tuple_cmp hR₀ hR S i i.2 (FactorIndex.five_le_l_of_size_le _ (hs.trans hρc)) hsz
    (hd.trans (min_le_right _ _)) hsmall ω (w i) (t i) (sgn i) (ht i) (hti i) x hθ hcore hfar
    hfart

end FactorScheme

/-! ### Privacy gives the margins for signed paths (L802–804) -/

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-- The `k`-th vertex of the signed path `w` from `x`. -/
noncomputable def vtx (ω : ParamSpace) (w : List (Bool × Bool)) (x : Torus) (k : ℕ) : Torus :=
  ((Sc.pair ω).signedCM (w.take k)).torusMap x

theorem vtx_succ (ω : ParamSpace) (w : List (Bool × Bool)) (x : Torus) (k : ℕ)
    (hk : k < w.length) :
    Sc.vtx ω w x (k + 1) = ((Sc.pair ω).letterCM w[k]).torusMap (Sc.vtx ω w x k) := by
  rw [vtx, vtx, List.take_succ_eq_append_getElem hk, ConservativePair.torusMap_signedCM_append,
    ConservativePair.torusMap_signedCM_cons, ConservativePair.signedCM, torusMap_id_sd]

/-- The positive endpoint of a use of `g` with sign `s'` from `y` is the positive endpoint of a
use with the opposite sign from the next vertex (the `h`-relative site, L802). -/
theorem chiS_flip (ω : ParamSpace) (g s' : Bool) (y : Torus) :
    Sc.chiS ω (g, s') y =
      Sc.chiS ω (g, !s') (((Sc.pair ω).letterCM (g, s')).torusMap y) := by
  cases s'
  · show y = ((Sc.pair ω).sel g).torusMap (((Sc.pair ω).sel g).inv.torusMap y)
    induction y using QuotientAddGroup.induction_on with
    | H p =>
      show tproj p = tproj (((Sc.pair ω).sel g).toFun (((Sc.pair ω).sel g).invFun p))
      rw [((Sc.pair ω).sel g).right_inv]
  · rfl

/-- Privacy separates positive endpoints of uses with the same sign `s` (L802–804). -/
theorem dist_chiS_gt_of_private (ω : ParamSpace) (g s : Bool) (y y' : Torus) {r : ℝ}
    (hr : 0 ≤ r) (h : r < dist y y') :
    r / Sc.L < dist (Sc.chiS ω (g, s) y) (Sc.chiS ω (g, s) y') := by
  cases s
  · have hL : 1 ≤ Sc.L := by linarith [Sc.hL]
    show r / Sc.L < dist y y'
    exact (div_le_self hr hL).trans_lt h
  · exact Sc.dist_chi_gt_of_private ω g y y' h

/-- **Privacy gives the margins for signed paths** (L802–804). Take reduced signed paths `w j`
from `x` and designated steps `t i` (uses of `i`'s generator with sign `sgn i`) whose positive
endpoints lie in the cores of their factors. If every designated vertex is private in the tuple
at radius `τ/2` (farther than `τ/2` from every other vertex occurrence `(j, k)`, `k ≤ |w j|`,
including terminal ones) and `5 s + 2 C a_s ≤ τ / (2L)`, then every other chosen-factor
occurrence satisfies `LetterFarChi`. The `h`-relative site of an occurrence with the opposite
sign is the next vertex; reduction excludes the only collision (an incoming `h⁻¹`). -/
theorem letterFarChi_of_private_signed (S : Finset FactorIndex) (x : Torus)
    (w : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool) (ht : ∀ i, t i < (w i).length)
    (ω : ParamSpace) {τ : ℝ} (hτ : 0 ≤ τ)
    (hred : ∀ (j : S) k (hk : k + 1 < (w j).length),
      (w j)[k + 1] ≠ (((w j)[k]'(by omega)).1, !((w j)[k]'(by omega)).2))
    (hti : ∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, sgn i))
    (hsep : ∀ f ∈ S, 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ τ / 2 / Sc.L)
    (hcore : ∀ i : S, dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i) (Sc.vtx ω (w i) x (t i)))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size)
    (hpriv : ∀ (i j : S) k, k ≤ (w j).length → (j, k) ≠ (i, t i) →
      τ / 2 < dist (Sc.vtx ω (w i) x (t i)) (Sc.vtx ω (w j) x k)) :
    (∀ (j : S) k (hk : k < (w j).length), k ≠ t j → Sc.LetterFarChi S ω (w j)[k]
        (fun _ => false) (Sc.vtx ω (w j) x k)) ∧
    (∀ i : S, Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
        (Sc.vtx ω (w i) x (t i))) := by
  -- the common step: an occurrence at `(j, k)` of a chosen factor `f`, other than `f`'s own
  -- designated occurrence
  have key : ∀ (j : S) k (hk : k < (w j).length) (f : FactorIndex) (hf : f ∈ S),
      f.gen = ((w j)[k]).1 → (j, k) ≠ (⟨f, hf⟩, t ⟨f, hf⟩) →
      4 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size <
        dist (Sc.chiS ω (w j)[k] (Sc.vtx ω (w j) x k)) (tproj f.centre) := by
    intro j k hk f hf hg hne
    set F : S := ⟨f, hf⟩
    have hc := hcore F
    have hsF := hsep f hf
    generalize ha : (w j)[k] = a at hg ⊢
    obtain ⟨g, s'⟩ := a
    simp only at hg
    -- the relative site
    obtain ⟨k', hk', hne', hchi⟩ : ∃ k', k' ≤ (w j).length ∧ (j, k') ≠ (F, t F) ∧
        Sc.chiS ω (g, s') (Sc.vtx ω (w j) x k) = Sc.chiS ω (g, sgn F) (Sc.vtx ω (w j) x k') := by
      by_cases hs : s' = sgn F
      · exact ⟨k, hk.le, hne, by rw [hs]⟩
      · refine ⟨k + 1, hk, fun h => ?_, ?_⟩
        · have hj : j = F := congrArg Prod.fst h
          have hkt : k + 1 = t F := congrArg Prod.snd h
          subst hj
          have hk1 : k + 1 < (w F).length := hkt ▸ ht F
          have hr := hred F k hk1
          have h1 : (w F)[k + 1] = ((F : FactorIndex).gen, sgn F) := by
            have := hti F
            simp only [← hkt] at this
            exact this
          rw [h1, ha] at hr
          apply hr
          have hgF : (F : FactorIndex).gen = g := hg
          rw [hgF]
          cases s' <;> cases h : sgn F <;> simp_all
        · rw [Sc.vtx_succ ω (w j) x k hk, ha, Sc.chiS_flip ω g s']
          congr 2
          cases s' <;> cases h : sgn F <;> simp_all
    have hp := hpriv F j k' hk' hne'
    have hsepd := Sc.dist_chiS_gt_of_private ω g (sgn F) _ _ (by linarith) hp
    rw [hchi]
    have hcF : dist (Sc.chiS ω (g, sgn F) (Sc.vtx ω (w F) x (t F))) (tproj f.centre) ≤ f.size := by
      have := hc
      simp only [F] at this
      rw [hg] at this
      exact this
    have h3 := dist_triangle (Sc.chiS ω (g, sgn F) (Sc.vtx ω (w F) x (t F))) (tproj f.centre)
      (Sc.chiS ω (g, sgn F) (Sc.vtx ω (w j) x k'))
    rw [dist_comm (tproj f.centre)] at h3
    linarith
  refine ⟨fun j k hk hkt => ?_, fun i => ?_⟩
  · intro r hr hm
    obtain ⟨hfS, hfg⟩ := Sc.mem_S_of_mem_ord S _ _ (List.getElem_mem hr)
    refine key j k hk _ hfS hfg fun h => hkt ?_
    have hj : j = ⟨_, hfS⟩ := congrArg Prod.fst h
    have hk' : k = t ⟨_, hfS⟩ := congrArg Prod.snd h
    rw [hk', ← hj]
  · intro r hr hm
    obtain ⟨hfS, hfg⟩ := Sc.mem_S_of_mem_ord S _ _ (List.getElem_mem hr)
    have := key i (t i) (ht i) _ hfS (by rw [hti i]; exact hfg) fun h => by
      have h1 := congrArg Prod.fst h
      simp only at h1
      have : (Sc.ord S ((i : FactorIndex).gen, sgn i).1)[r] = (i : FactorIndex) :=
        (congrArg Subtype.val h1).symm
      simp [this] at hm
    rw [hti i] at this
    exact this

end FactorScheme

/-! ### `lem:tuple` steps 1–2 on the privacy event -/

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-- **The event of `lem:tuple` for a list of signed designated uses** (cube, core, margins). -/
def tupleEvent (S : Finset FactorIndex) (x : Torus) (w : S → List (Bool × Bool)) (t : S → ℕ)
    (sgn : S → Bool) : Set ParamSpace :=
  {ω | ∀ i : S,
    ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
    dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i)
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
    (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
      (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
    Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)}

theorem measurableSet_tupleEvent (S : Finset FactorIndex) (x : Torus)
    (w : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool) :
    MeasurableSet (Sc.tupleEvent S x w t sgn) := by
  have h : Sc.tupleEvent S x w t sgn = ⋂ i : S,
      ((fun ω : ParamSpace => ω i) ⁻¹' Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∩
        {ω | dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size}) ∩
      ((⋂ k, ⋂ hk : k < (w i).length, ⋂ _ : k ≠ t i,
        {ω | Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)}) ∩
        {ω | Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap x)}) := by
    ext ω
    simp only [tupleEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, and_assoc]
  rw [h]
  refine MeasurableSet.iInter fun i => ((measurable_pi_apply _ measurableSet_Icc).inter
    (measurableSet_le ((Sc.measurable_chiS_word _ _ x).dist measurable_const)
      measurable_const)).inter ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        MeasurableSet.iInter fun _ => Sc.measurableSet_letterFarChi S _ _ _ x).inter
      (Sc.measurableSet_letterFarChi S _ _ _ x))

/-- **Steps 1–2 of `lem:tuple` on the privacy event** (L1029–1031 with L802–804). Reduced
signed paths `w i` from `x`, started with the standard frame `I`; designated steps `t i` are
uses of `i`'s generator with sign `sgn i`. On the event that every designated parameter lies in
the cube, every designated positive endpoint lies in the core of its factor, and every
designated vertex is private in the tuple at radius `τ/2` (all vertex occurrences, terminal
ones included), the probability that every jet `(w_i(x), D_x w_i)` lies in `T_i` is at most
`∏_i C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`, provided `s ≤ ρ₀`, `C a_s < s`, `a_s ≤ ρ₀`, `d_s ≤ d₀` and
`5 s + 2 C a_s ≤ τ/(2L)` for the designated sizes. -/
theorem tuple_private_bound :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex)
      {τ : ℝ}, 0 ≤ τ →
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ ∧
        5 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size ≤ τ / 2 / Sc.L) →
      ∀ (x : Torus) (w : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool)
        (ht : ∀ i, t i < (w i).length),
      (∀ (j : S) k (hk : k + 1 < (w j).length),
        (w j)[k + 1] ≠ (((w j)[k]'(by omega)).1, !((w j)[k]'(by omega)).2)) →
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, sgn i)) →
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw ({ω | ∀ i : S,
          ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i) (Sc.vtx ω (w i) x (t i)))
            (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
          ∀ (j : S) k, k ≤ (w j).length → (j, k) ≠ (i, t i) →
            τ / 2 < dist (Sc.vtx ω (w i) x (t i)) (Sc.vtx ω (w j) x k)} ∩
          {ω | ∀ i : S, Sc.pathJet ω (w i) x ∈ T i}) ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          torusFrameMass (o i) (T i) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := tuple_scheme_bound_signed
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc S τ hτ hS x w t sgn ht hred hti T hT o => ?_⟩
  refine (measure_mono (Set.inter_subset_inter_left _ fun ω hω => ?_)).trans
    (H Sc S (fun i hi => ⟨(hS i hi).1, (hS i hi).2.1, (hS i hi).2.2.1, (hS i hi).2.2.2.1⟩)
      x w t sgn ht hti _ (Sc.measurableSet_tupleEvent S x w t sgn) (fun ω hω => hω) T hT o)
  have hfar := Sc.letterFarChi_of_private_signed S x w t sgn ht ω hτ hred hti
    (fun f hf => (hS f hf).2.2.2.2) (fun i => (hω i).2.1) (fun i j k hk hne => (hω i).2.2 j k hk hne)
  exact fun i => ⟨(hω i).1, (hω i).2.1, hfar.1 i, hfar.2 i⟩

end FactorScheme

/-! ### The volume of the box `3D` (L1025–1027) -/

/-- **The `m ⊗ H` volume of a box.** A box whose position is a square of side `δₚ` and whose
matrix (rows `[c₁, c₁ + δ]`, `[c₂, c₂ + δ]`) has second-row entries bounded by `M` has
`m ⊗ H` volume `≤ δₚ² · 4 M δ³`. -/
theorem frameBox_volume_le (p c₁ c₂ : R2) {δₚ δ M : ℝ} (hδₚ : 0 ≤ δₚ) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hbound : ∀ w ∈ Icc c₂ (c₂ + fun _ => δ), ∀ j, |w j| ≤ M) :
    ((volume : Measure R2).prod frameHaar)
        (Icc p (p + fun _ => δₚ) ×ˢ (Icc c₁ (c₁ + fun _ => δ) ×ˢ Icc c₂ (c₂ + fun _ => δ))) ≤
      ENNReal.ofReal (δₚ ^ 2) * ENNReal.ofReal (4 * M * δ ^ 3) := by
  rw [Measure.prod_prod]
  have hp : volume (Icc p (p + fun _ => δₚ)) = ENNReal.ofReal (δₚ ^ 2) := by
    rw [Real.volume_Icc_pi]
    simp [← ENNReal.ofReal_mul hδₚ, sq]
  rw [hp]
  gcongr
  exact frameHaar_box_le c₁ c₂ hδ hM hbound

/-- **The box `3D` of `lem:tuple`** (L1025–1027): position cell of side `3e^{−6T}`, matrix
entries in intervals of width `3e^{−2T}`, entries of the second row bounded by `M`. Its
`m ⊗ H` volume is at most `972 M e^{−18T}`. -/
theorem tuple_box_volume (p c₁ c₂ : R2) {T M : ℝ} (hM : 0 < M)
    (hbound : ∀ w ∈ Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * T)), ∀ j, |w j| ≤ M) :
    ((volume : Measure R2).prod frameHaar)
        (Icc p (p + fun _ => 3 * Real.exp (-6 * T)) ×ˢ
          (Icc c₁ (c₁ + fun _ => 3 * Real.exp (-2 * T)) ×ˢ
            Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * T)))) ≤
      ENNReal.ofReal (972 * M * Real.exp (-18 * T)) := by
  refine (frameBox_volume_le p c₁ c₂ (by positivity) (by positivity) hM hbound).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : Real.exp (-6 * T) ^ 2 = Real.exp (-12 * T) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp (-2 * T) ^ 3 = Real.exp (-6 * T) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e3 : Real.exp (-12 * T) * Real.exp (-6 * T) = Real.exp (-18 * T) := by
    rw [← Real.exp_add]; ring_nf
  calc (3 * Real.exp (-6 * T)) ^ 2 * (4 * M * (3 * Real.exp (-2 * T)) ^ 3)
      = 972 * M * (Real.exp (-6 * T) ^ 2 * Real.exp (-2 * T) ^ 3) := by ring
    _ = 972 * M * Real.exp (-18 * T) := by rw [e1, e2, e3]

/-- **A box on the torus.** If the positions of `T` lie in the projection of the square
`[q, q + δₚ]²` with `δₚ < 1` and its frames lie in `M`, then the unit-cell mass of `T`
anchored at `q` is at most the `m ⊗ H` volume of the lifted box. -/
theorem torusFrameMass_le_box (q : R2) {δₚ : ℝ} (hδ : δₚ < 1) (M : Set RowFrame)
    (T : Set (Torus × RowFrame))
    (hT : ∀ y D, (y, D) ∈ T → (∃ p ∈ Icc q (q + fun _ => δₚ), tproj p = y) ∧ D ∈ M) :
    torusFrameMass q T ≤
      ((volume : Measure R2).prod frameHaar) (Icc q (q + fun _ => δₚ) ×ˢ M) := by
  refine measure_mono fun z hz => ?_
  obtain ⟨⟨p, hp, hpz⟩, hD⟩ := hT _ _ hz.2
  refine ⟨?_, hD⟩
  obtain ⟨n, hn⟩ := (tproj_eq_iff p z.1).1 hpz
  have hn0 : n = 0 := by
    apply lat_eq_zero_of_norm_lt
    have e : lat n = z.1 - p := by rw [hn]; abel
    rw [e, pi_norm_lt_iff (by norm_num)]
    intro k
    have h1 := hz.1 k
    have h2 : q k ≤ p k := hp.1 k
    have h3 : p k ≤ q k + δₚ := by simpa using hp.2 k
    rw [Real.norm_eq_abs, abs_lt]
    simp only [Pi.sub_apply]
    constructor <;> linarith [h1.1, h1.2]
  rw [hn, hn0]
  simpa [lat] using hp

/-- **The box `3D` on the torus** (L1025–1027): if the positions of `T` lie in the projection
of a square of side `3e^{−6T} < 1` and its frames in a matrix box of width `3e^{−2T}` whose
second-row entries are bounded by `M`, then `torusFrameMass q T ≤ 972 M e^{−18T}`. -/
theorem tuple_box_torus_mass (q c₁ c₂ : R2) {T M : ℝ} (hM : 0 < M)
    (hT1 : 3 * Real.exp (-6 * T) < 1)
    (hbound : ∀ w ∈ Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * T)), ∀ j, |w j| ≤ M)
    (B : Set (Torus × RowFrame))
    (hB : ∀ y D, (y, D) ∈ B → (∃ p ∈ Icc q (q + fun _ => 3 * Real.exp (-6 * T)), tproj p = y) ∧
      D ∈ Icc c₁ (c₁ + fun _ => 3 * Real.exp (-2 * T)) ×ˢ
        Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * T))) :
    torusFrameMass q B ≤ ENNReal.ofReal (972 * M * Real.exp (-18 * T)) :=
  (torusFrameMass_le_box q hT1 _ B hB).trans (tuple_box_volume q c₁ c₂ hM hbound)

end TorusEoA

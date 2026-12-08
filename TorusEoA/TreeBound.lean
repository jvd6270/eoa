import TorusEoA.TreeAE
import TorusEoA.TupleLemma

/-!
# Point-only scheme bound (`lem:affine` (1) through `lem:delete`)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L700–733
(proof of `prop:tree`) with `lem:affine` (1) (L545–556) and `lem:delete` (L503–525).

Each designated factor contributes density `C a_s⁻²` for the terminal **point** only (no frame,
hence no `d_s⁻³`), uniformly in a frozen comparison target.

* `vol_le_cell`, `vol_cell_ball_le`, `vol_inj_ball_le`: fundamental-domain comparison for
  points; a set on which `tproj` is injective meets the preimage of a torus ball of radius `r`
  (`2r < 1`) in Lebesgue measure `≤ (2r)²`.
* `affPoint_law_le`: the endpoint of the affine factor (either sign), with `E` random or
  frozen, has law `≤ (1/4) a⁻² • volume` (`point_density_exp_forward/inverse`, integrated
  over `e`).
* `factorPoint_ball_le`: after a frozen conservative suffix, the probability that the torus
  endpoint lies within `r` of a fixed point is `≤ (1/4) a_s⁻² (2r)²`.
* `FactorScheme.point_scheme_bound`: **the scheme instantiation**, several designated factors
  (one per path, either sign, per-path sources), on the event of `tuple_scheme_bound_signed`
  (cube, `χ` in the core, `LetterFarChi` margins), with targets `q i ω` frozen off the
  designated factors: `P(A ∧ ∀ i, dist(w_i(x_i), q_i) ≤ r_i) ≤ ∏ (1/4) a_i⁻² (2 r_i)²`.
* `FactorScheme.point_scheme_bound_comp`: the same with the targets the endpoints of competitor
  words whose chosen-factor occurrences are all far (frozen by `multiW`).

## Not yet formalized (item 2 of the probabilistic half of `prop:tree`)

* The per-test bound for `relaxedEvent` (`TreeAE.lean`): the sum over the two size-`s`
  disks of the generator of `h` (`C s⁻⁴` choices) with `χ_h(y_b)` in the cores; the
  `LetterFarChi` margins from the `δ/10` site separation (via `chiS_flip` and
  `letterFarChi_of_private_signed`-style arguments, translating `IsSiteRel` on head-last tree
  words to `signedCM` paths); then `point_scheme_bound_comp` with `r_i = 2u`, giving
  `C s⁻⁴ (u/a_s)⁴`.
* The bookkeeping to the hypothesis of `FactorScheme.treeLossBound_ae_of_bound` and the final
  `FactorScheme.treeLossBound_ae` under `B > 2(κ+1)`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-! ### Fundamental domains for points -/

/-- **Fundamental-domain comparison for points.** -/
theorem vol_le_cell {P : Set R2} (hP : MeasurableSet P)
    (hinv : ∀ (n : Fin 2 → ℤ) (z : R2), z + lat n ∈ P ↔ z ∈ P)
    {E : Set R2} (hE : MeasurableSet E) (hinj : InjOn tproj E) (o : R2) :
    volume (P ∩ E) ≤ volume (P ∩ cellAt o) := by
  let G : (Fin 2 → ℤ) → Set R2 := fun n => cellAt o ∩ (· + lat n) ⁻¹' E
  have hσ : ∀ n : Fin 2 → ℤ, MeasurePreserving (fun z : R2 => z - lat n) volume volume :=
    fun n => measurePreserving_sub_right volume (lat n)
  have hG : ∀ n, MeasurableSet (G n) := fun n =>
    (measurableSet_cellAt o).inter (hE.preimage (measurable_add_const (lat n)))
  have hPG : ∀ n, MeasurableSet (P ∩ G n) := fun n => hP.inter (hG n)
  have hcover : P ∩ E ⊆ ⋃ n, (fun z : R2 => z - lat n) ⁻¹' (P ∩ G n) := by
    rintro z ⟨hzP, hzE⟩
    let n : Fin 2 → ℤ := fun k => ⌊z k - o k⌋
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_, ?_⟩
    · have := (hinv n (z - lat n)).1
      simp only [sub_add_cancel] at this
      exact this hzP
    · intro k
      have h1 := Int.floor_le (z k - o k)
      have h2 := Int.lt_floor_add_one (z k - o k)
      simp only [Pi.sub_apply, lat, n]
      constructor <;> linarith
    · simp only [Set.mem_preimage, sub_add_cancel]
      exact hzE
  have hdisj : Pairwise (Function.onFun Disjoint fun n => P ∩ G n) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun z hz hz' => hnm ?_
    have e1 : z + lat n ∈ E := hz.2.2
    have e2 : z + lat m ∈ E := hz'.2.2
    have ht : tproj (z + lat n) = tproj (z + lat m) := by
      rw [tproj_add_lat, tproj_add_lat]
    exact lat_injective (add_left_cancel (hinj e1 e2 ht))
  calc volume (P ∩ E) ≤ volume (⋃ n, (fun z : R2 => z - lat n) ⁻¹' (P ∩ G n)) :=
        measure_mono hcover
    _ ≤ ∑' n, volume ((fun z : R2 => z - lat n) ⁻¹' (P ∩ G n)) := measure_iUnion_le _
    _ = ∑' n, volume (P ∩ G n) := by
        congr 1; funext n
        exact (hσ n).measure_preimage (hPG n).nullMeasurableSet
    _ = volume (⋃ n, P ∩ G n) := (measure_iUnion hdisj hPG).symm
    _ ≤ volume (P ∩ cellAt o) := by
        refine measure_mono (Set.iUnion_subset fun n => ?_)
        exact Set.inter_subset_inter_right _ Set.inter_subset_left

/-- The unit cell anchored at `p₀ − r` meets the preimage of the torus ball `B(tproj p₀, r)`
(`2r < 1`) in measure `≤ (2r)²`. -/
theorem vol_cell_ball_le (p₀ : R2) {r : ℝ} (hr : 0 ≤ r) (hr1 : 2 * r < 1) :
    volume (tproj ⁻¹' closedBall (tproj p₀) r ∩ cellAt (p₀ - fun _ => r)) ≤
      ENNReal.ofReal ((2 * r) ^ 2) := by
  have hsub : tproj ⁻¹' closedBall (tproj p₀) r ∩ cellAt (p₀ - fun _ => r) ⊆
      Icc (p₀ - fun _ => r) (p₀ - (fun _ => r) + fun _ => 2 * r) := by
    rintro z ⟨hz, hzc⟩
    set p := nearLift p₀ (tproj z)
    have hpd : dist p₀ p ≤ r := by
      rw [dist_nearLift, dist_comm]; exact hz
    have hpk : ∀ k, |p k - p₀ k| ≤ r := fun k => by
      have := (dist_le_pi_dist p₀ p k).trans hpd
      rwa [Real.dist_eq, abs_sub_comm] at this
    obtain ⟨n, hn⟩ := (tproj_eq_iff p z).1 (tproj_nearLift p₀ (tproj z))
    have hn0 : n = 0 := by
      apply lat_eq_zero_of_norm_lt
      have e : lat n = z - p := by rw [hn]; abel
      rw [e, pi_norm_lt_iff (by norm_num)]
      intro k
      have h1 := hzc k
      have h2 := abs_le.1 (hpk k)
      simp only [Pi.sub_apply] at h1
      rw [Real.norm_eq_abs, abs_lt]
      simp only [Pi.sub_apply]
      constructor <;> linarith [h1.1, h1.2]
    have hl : lat 0 = 0 := by funext k; simp [lat]
    rw [hn, hn0, hl, add_zero]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · have h2 := abs_le.1 (hpk k)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc_pi]
  simp only [Fin.prod_univ_two, Pi.add_apply, Pi.sub_apply]
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- A set on which `tproj` is injective meets the preimage of a torus ball of radius `r`
(`2r < 1`) in measure `≤ (2r)²`. -/
theorem vol_inj_ball_le {E : Set R2} (hE : MeasurableSet E) (hinj : InjOn tproj E) (y : Torus)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : 2 * r < 1) :
    volume (tproj ⁻¹' closedBall y r ∩ E) ≤ ENNReal.ofReal ((2 * r) ^ 2) := by
  obtain ⟨p₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hP : MeasurableSet (tproj ⁻¹' closedBall (tproj p₀) r) :=
    measurableSet_closedBall.preimage continuous_tproj.measurable
  refine (vol_le_cell hP (fun n z => by simp only [Set.mem_preimage, tproj_add_lat]) hE hinj
    (p₀ - fun _ => r)).trans (vol_cell_ball_le p₀ hr hr1)

/-! ### One designated factor: the endpoint law -/

/-- **`lem:affine` (1) for either sign**: the endpoint of the affine factor has law
`≤ (1/4) a⁻² • volume` under the coefficient law (`E` random, integrated out). -/
theorem affPoint_law_le (a d : ℝ) (ha : 0 < a) (s : Bool) (u : R2) (Din : PlaneOp) :
    (matrixLaw.prod translationLaw).map (fun z => (affPre a d s u Din z).1) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) := by
  have hm : Measurable fun z => (affPre a d s u Din z).1 :=
    measurable_fst.comp (measurable_affPre a d s u Din)
  have hsec : ∀ e : Params, translationLaw.map (fun b => (affPre a d s u Din (e, b)).1) ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) := by
    intro e
    cases s
    · simp only [affPre_false]
      exact point_density_exp_inverse d e u ha
    · simp only [affPre_true]
      exact point_density_exp_forward d e u ha
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  calc ∫⁻ e, translationLaw (Prod.mk e ⁻¹' ((fun z => (affPre a d s u Din z).1) ⁻¹' B))
        ∂matrixLaw
      ≤ ∫⁻ _e, (((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2)) B
          ∂matrixLaw := by
        refine lintegral_mono fun e => ?_
        have hme : Measurable fun b => (affPre a d s u Din (e, b)).1 :=
          hm.comp measurable_prodMk_left
        calc translationLaw (Prod.mk e ⁻¹' ((fun z => (affPre a d s u Din z).1) ⁻¹' B))
            = (translationLaw.map fun b => (affPre a d s u Din (e, b)).1) B := by
              rw [Measure.map_apply hme hB]; rfl
          _ ≤ _ := hsec e B
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **One designated factor followed by a frozen suffix, point test** (`lem:affine` (1)):
the probability that the torus endpoint lies within `r` of a fixed point `y` is
`≤ (1/4) a_s⁻² (2r)²`, for input points within `ρ₀` of the centre, `a_s ≤ ρ₀` and
`d_s ≤ 1` (`ρ₀` absolute). -/
theorem factorPoint_ball_le : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ε κ : ℝ) (i : FactorIndex),
    0 < ampA ε κ i.size → ampA ε κ i.size ≤ ρ₀ → |ampD ε κ i.size| ≤ 1 →
    ∀ (s : Bool) (x : R2) (Din : PlaneOp), ‖x - i.centre‖ ≤ ρ₀ →
    ∀ (V : ConservativeMap) (y : Torus) {r : ℝ}, 0 ≤ r → 2 * r < 1 →
    factorLaw {θ | dist (tproj (factorJetOut ε κ i s x Din V θ).1) y ≤ r} ≤
      (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA ε κ i.size ^ 2)⁻¹) * ENNReal.ofReal ((2 * r) ^ 2) := by
  obtain ⟨ρ₀, hρ₀, hsmall⟩ := exists_affPre_small
  refine ⟨ρ₀, hρ₀, fun ε κ i ha haρ hd s x Din hx V y r hr hr1 => ?_⟩
  set a := ampA ε κ i.size
  set d := ampD ε κ i.size
  set c := i.centre
  set P : Params × R2 → R2 := fun z => (affPre a d s (x - c) Din z).1
  have hP : Measurable P := measurable_fst.comp (measurable_affPre a d s _ Din)
  set W : R2 → R2 := fun p => V.toFun (c + p)
  have hWmp : MeasurePreserving W volume volume :=
    (measurePreserving_toFun V).comp (measurePreserving_add_left volume c)
  set Ψ : Params × R2 → R2 := W ∘ P
  have hΨ : Measurable Ψ := hWmp.measurable.comp hP
  set Q : Set R2 := tproj ⁻¹' closedBall y r
  have hQ : MeasurableSet Q := measurableSet_closedBall.preimage continuous_tproj.measurable
  set E : Set R2 := {q : R2 | ‖V.invFun q - c‖ ≤ 1 / 4}
  have hE : MeasurableSet E := measurableSet_le
    ((V.contDiff_invFun.continuous.sub continuous_const).norm.measurable) measurable_const
  have hsub : Ψ ⁻¹' Q ⊆ Ψ ⁻¹' (Q ∩ E) ∪ (matrixBox ×ˢ coefSquare)ᶜ := by
    intro z hz
    by_cases hzb : z ∈ matrixBox ×ˢ coefSquare
    · left
      refine ⟨hz, ?_⟩
      have h := hsmall a d ha haρ hd s (x - c) Din hx z hzb
      show ‖V.invFun (V.toFun (c + (affPre a d s (x - c) Din z).1)) - c‖ ≤ 1 / 4
      rw [V.left_inv, add_sub_cancel_left]
      exact h
    · right; exact hzb
  have hpre : {θ | dist (tproj (factorJetOut ε κ i s x Din V θ).1) y ≤ r} =
      toEB ⁻¹' (Ψ ⁻¹' Q) := rfl
  rw [hpre]
  refine (Measure.le_map_apply measurable_toEB.aemeasurable _).trans ?_
  rw [factorLaw_map_toEB]
  have hlaw : (matrixLaw.prod translationLaw).map Ψ ≤
      ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2) := by
    rw [← Measure.map_map hWmp.measurable hP]
    refine (Measure.map_mono (affPoint_law_le a d ha s (x - c) Din) hWmp.measurable).trans ?_
    rw [Measure.map_smul _ hWmp.measurable.aemeasurable, hWmp.map_eq]
  calc (matrixLaw.prod translationLaw) (Ψ ⁻¹' Q)
      ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' (Q ∩ E) ∪ (matrixBox ×ˢ coefSquare)ᶜ) :=
        measure_mono hsub
    _ ≤ (matrixLaw.prod translationLaw) (Ψ ⁻¹' (Q ∩ E)) +
          (matrixLaw.prod translationLaw) (matrixBox ×ˢ coefSquare)ᶜ := measure_union_le _ _
    _ = ((matrixLaw.prod translationLaw).map Ψ) (Q ∩ E) := by
        rw [prod_law_compl_box_square, add_zero, Measure.map_apply hΨ (hQ.inter hE)]
    _ ≤ (((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a ^ 2)⁻¹)) • (volume : Measure R2)) (Q ∩ E) :=
        hlaw _
    _ ≤ _ := by
        rw [smul_apply, smul_eq_mul]
        gcongr
        exact vol_inj_ball_le hE (injOn_tproj_image V c) y hr hr1

/-! ### The scheme instantiation -/

namespace FactorScheme

open Deletion ConservativeMap

/-- **The point-only scheme bound** (`lem:delete` with `lem:affine` (1)). `S` is the set of
designated factors, one per path, indexed by `S` itself. Path `i` is the signed word `w i` from
its own source `x i`; its step `t i` is a use of `i`'s generator with sign `sgn i`. On the
event `A`, suppose for every `i`: `ω i` lies in the cube, the positive endpoint `χ` of the
designated step lies in the core, and every other chosen-factor occurrence satisfies
`LetterFarChi` (the hypotheses of `tuple_scheme_bound_signed`). The targets `q i ω` are
measurable and agree on `A` with targets `q' i ω` frozen off `S` (for `prop:tree`: `q` is the
competitor's actual endpoint, `q'` its frozen comparison `multiW`, equal on the far event by
`delete_pointwise_multi_none_of_far`; no measurability of `q'` is needed). If `s ≤ ρ₀`, `C a_s < s`, `a_s ≤ ρ₀`, `d_s ≤ 1`
(`ρ₀` absolute), then
`P(A ∧ ∀ i, dist(w_i(x_i), q_i) ≤ r_i) ≤ ∏_i (1/4) a_i⁻² (2 r_i)²` for `0 ≤ r_i < 1/2`. -/
theorem point_scheme_bound :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ 1) →
      ∀ (x : S → Torus) (w : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, sgn i)) →
      ∀ (A : Set ParamSpace), MeasurableSet A →
      (∀ ω ∈ A, ∀ i : S,
        ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
        dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap (x i)))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
        (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap (x i))) ∧
        Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap (x i))) →
      ∀ (q q' : S → ParamSpace → Torus), (∀ i, Measurable (q i)) →
      (∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → q' i ω = q' i ω') →
      (∀ ω ∈ A, ∀ i, q i ω = q' i ω) →
      ∀ (r : S → ℝ), (∀ i, 0 ≤ r i ∧ 2 * r i < 1) →
      paramLaw (A ∩ {ω | ∀ i : S,
          dist (((Sc.pair ω).signedCM (w i)).torusMap (x i)) (q i ω) ≤ r i}) ≤
        ∏ i : S, (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * r i) ^ 2) := by
  obtain ⟨ρ₁, hρ₁, Hpt⟩ := factorPoint_ball_le
  obtain ⟨R₀, hR₀, hR⟩ := exists_exp_bound
  refine ⟨min (min (ρ₁ / 3) (1 / (4 * (R₀ + 2)))) (1 / 32),
    lt_min (lt_min (by positivity) (by positivity)) (by norm_num),
    fun Sc S hS x w t sgn ht hti A hAm hA q q' hq hqf hqq r hr => ?_⟩
  set ρ₀ := min (min (ρ₁ / 3) (1 / (4 * (R₀ + 2)))) (1 / 32)
  have hρa : ρ₀ ≤ ρ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hρb : ρ₀ * (4 * (R₀ + 2)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  -- `s ≤ 1/32` gives `l ≥ 5` (`factor_affine`)
  have hρc : ρ₀ ≤ 1 / 32 := min_le_right _ _
  let xin : S → ParamSpace → R2 := fun i ω => Sc.tupleIn S ω (w i) (t i) i (sgn i) (x i)
  let Din : S → ParamSpace → PlaneOp := fun i ω =>
    (Sc.multiU S ω (w i) (t i) i (sgn i)).derT (x i)
  let Vf : S → ParamSpace → ConservativeMap := fun i ω => Sc.multiV S ω (w i) (t i) i (sgn i)
  let Φ : ParamSpace → S → Torus × Torus := fun ω i =>
    (((Sc.pair ω).signedCM (w i)).torusMap (x i), q i ω)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i =>
    (Sc.measurable_signedCM_torusMap (w i) (x i)).prodMk (hq i)
  let G : ∀ i : S, ParamSpace → FactorParam → Torus × Torus := fun i ω θ =>
    (tproj (factorJetOut Sc.ε Sc.κ i (sgn i) (xin i ω) (Din i ω) (Vf i ω) θ).1, q' i ω)
  have hG : ∀ i ω, Measurable (G i ω) := fun i ω =>
    (continuous_tproj.measurable.comp (measurable_fst.comp
      (measurable_factorJetOut _ _ _ _ _ _ _))).prodMk measurable_const
  have hfz : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → G i ω = G i ω' := by
    intro i ω ω' h
    have h1 : xin i ω = xin i ω' := by simp [xin, tupleIn, Sc.multiU_eq S h]
    have h2 : Din i ω = Din i ω' := by simp [Din, Sc.multiU_eq S h]
    have h3 : Vf i ω = Vf i ω' := by simp [Vf, Sc.multiV_eq S h]
    simp only [G, h1, h2, h3, hqf i ω ω' h]
  let T : ∀ i : S, Set (Torus × Torus) := fun i => {p | dist p.1 p.2 ≤ r i}
  have hT : ∀ i, MeasurableSet (T i) := fun i =>
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hcomp : ∀ ω ∈ A, ∀ i : S, ω i ∈ (univ : Set FactorParam) ∧ Φ ω i = G i ω (ω i) := by
    intro ω hω i
    obtain ⟨hθ, hcore, hfar, hfart⟩ := hA ω hω i
    obtain ⟨hs, hsz, ha, hd⟩ := hS i i.2
    have hsmall : (2 * R₀ + 3) * (i : FactorIndex).size +
        ampA Sc.ε Sc.κ (i : FactorIndex).size < 1 := by
      have h1 : R₀ * (i : FactorIndex).size ≤ R₀ * ρ₀ := mul_le_mul_of_nonneg_left hs hR₀.le
      nlinarith
    have key := Sc.tuple_cmp hR₀ hR S i i.2 (FactorIndex.five_le_l_of_size_le _ (hs.trans hρc))
      hsz hd hsmall ω (w i) (t i) (sgn i) (ht i) (hti i) (x i) hθ hcore hfar hfart
    refine ⟨mem_univ _, ?_⟩
    have := congrArg Prod.fst key
    simp only [Φ, G, Prod.mk.injEq]
    exact ⟨this, hqq ω hω i⟩
  have hset : A ∩ {ω | ∀ i : S,
      dist (((Sc.pair ω).signedCM (w i)).torusMap (x i)) (q i ω) ≤ r i} =
      A ∩ Φ ⁻¹' Set.pi univ T := by
    ext ω; simp [Φ, T]
  rw [hset]
  refine delete_prob_pi_test S hAm hΦ (fun _ => univ) G hG hfz hcomp T hT _ fun i ω' => ?_
  rw [Measure.restrict_univ]
  obtain ⟨hs, hsz, ha, hd⟩ := hS i i.2
  have hd0 : 0 < ampD Sc.ε Sc.κ (i : FactorIndex).size :=
    div_pos (Sc.ampA_pos i) (size_pos i)
  have hx : ‖xin i ω' - (i : FactorIndex).centre‖ ≤ ρ₁ := by
    refine (Sc.tupleIn_norm_le S ω' (w i) (t i) i (sgn i) (x i)).trans ?_
    linarith
  exact Hpt Sc.ε Sc.κ i (Sc.ampA_pos i) (ha.trans (hρa.trans (by linarith)))
    (by rw [abs_of_pos hd0]; exact hd) (sgn i) (xin i ω') (Din i ω') hx (Vf i ω') (q' i ω')
    (hr i).1 (hr i).2

/-- **Candidates against frozen competitors** (L716–719 of `prop:tree`). As
`point_scheme_bound`, with the target of path `i` the endpoint of a competitor word `e i` from
the same source, all of whose chosen-factor occurrences satisfy `LetterFarChi` on `A`. On `A`
the competitor agrees with its frozen comparison `multiW` (`delete_pointwise_multi_none_of_far`),
so `P(A ∧ ∀ i, dist(w_i(x_i), e_i(x_i)) ≤ r_i) ≤ ∏_i (1/4) a_i⁻² (2 r_i)²`. -/
theorem point_scheme_bound_comp :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ 1) →
      ∀ (x : S → Torus) (w e : S → List (Bool × Bool)) (t : S → ℕ) (sgn : S → Bool)
        (ht : ∀ i, t i < (w i).length),
      (∀ i, (w i)[t i]'(ht i) = ((i : FactorIndex).gen, sgn i)) →
      ∀ (A : Set ParamSpace), MeasurableSet A →
      (∀ ω ∈ A, ∀ i : S,
        ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
        dist (Sc.chiS ω ((i : FactorIndex).gen, sgn i)
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap (x i)))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
        (∀ k (hk : k < (w i).length), k ≠ t i → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((w i).take k)).torusMap (x i))) ∧
        Sc.LetterFarChi S ω ((i : FactorIndex).gen, sgn i) (fun f => decide (f = i))
          (((Sc.pair ω).signedCM ((w i).take (t i))).torusMap (x i)) ∧
        (∀ k (hk : k < (e i).length), Sc.LetterFarChi S ω (e i)[k] (fun _ => false)
          (((Sc.pair ω).signedCM ((e i).take k)).torusMap (x i)))) →
      ∀ (r : S → ℝ), (∀ i, 0 ≤ r i ∧ 2 * r i < 1) →
      paramLaw (A ∩ {ω | ∀ i : S, dist (((Sc.pair ω).signedCM (w i)).torusMap (x i))
          (((Sc.pair ω).signedCM (e i)).torusMap (x i)) ≤ r i}) ≤
        ∏ i : S, (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * r i) ^ 2) := by
  obtain ⟨ρ₀, hρ₀, H⟩ := point_scheme_bound
  refine ⟨ρ₀, hρ₀, fun Sc S hS x w e t sgn ht hti A hAm hA r hr => ?_⟩
  refine H Sc S hS x w t sgn ht hti A hAm
    (fun ω hω i => ⟨(hA ω hω i).1, (hA ω hω i).2.1, (hA ω hω i).2.2.1, (hA ω hω i).2.2.2.1⟩)
    (fun i ω => ((Sc.pair ω).signedCM (e i)).torusMap (x i))
    (fun i ω => (Sc.multiW S ω (e i)).torusMap (x i))
    (fun i => Sc.measurable_signedCM_torusMap (e i) (x i))
    (fun i ω ω' h => by simp only [Sc.multiW_eq S h]) (fun ω hω i => ?_) r hr
  have := Sc.delete_pointwise_multi_none_of_far S ω (e i) ⟨x i, id⟩ (hA ω hω i).2.2.2.2
  exact congrArg Sigma.fst this

end FactorScheme

end TorusEoA

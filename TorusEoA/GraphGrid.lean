import TorusEoA.TupleLemma
import TorusEoA.ShortLemmaMain
import TorusEoA.OrbitGraph
import TorusEoA.ContractNet

/-!
# Rounded orbit equations on a grid (`lem:graph`, probabilistic part)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:graph`, L565–622, paragraph "Rounding the equations" (L578–598).

## Main results

* `FactorScheme.tuple_scheme_bound_multi`: `tuple_scheme_bound_signed` with one source per path
  (`x : S → Torus`). The proof is the same, path by path.
* `FactorScheme.onestep_scheme_bound`, `FactorScheme.onestep_edge_bound`: one-step forward paths
  from sources that are `τ`-separated for equal labels, with images in the cores of distinct
  selected factors. Separation gives the `LetterFarChi` margins; the cube is almost sure.
* `FactorScheme.torusFrameMass_ball_le`: `(m ⊗ H)(B(y, r) × Z) ≤ (2r)² H(Z)`.
* `FactorScheme.gridjets_fixed`: **(eq:gridjets) for one grid tuple and one disk list**, for a
  pattern graph `σ : Bool → V → Option V` (edges `edgeSet σ`, as in `OrbitGraph.lean`):
  probability `≤ ∏_p C a_s⁻² d_s⁻³ (2r)² H(Z p)`.
* `FactorScheme.gridjets_union`: **the union over `ζ/2`-separated level-`n` grid tuples and disk
  lists distinct for equal labels**: `≤ (4^n)^v (4^l)^e ∏_p C a_s⁻² d_s⁻³ (2r)² H(Z p)`.
* `FactorScheme.exactSol_subset_gridUnion`: **rounding** (L580–590): an exact `ζ`-separated
  solution lies in the grid union with `r = (L+1) 2^{-n}`, for `4 · 2^{-n} < ζ` and
  `2 · 2^{-l} < ζ/(2L)`.

## Not yet formalized

* The `e > v` conclusion: a fixed `l` meeting the size conditions, a compact frame set `M`
  containing all `D h` (entries `≤ L`) with `H(M) < ∞` (`frameHaar_box_le`), and the limit
  `(4^n)^v · (4^{-n})^e → 0`, giving `paramLaw {ExactSol σ ζ} = 0`.
* The `e = v` resonance conclusion (needs (eq:gridjets) for general Borel `Z ⊆ M^e`, not only
  product tests).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

namespace FactorScheme

open Deletion ConservativeMap

/-- **`tuple_scheme_bound_signed` with one source per path.** As `tuple_scheme_bound_signed`,
but path `i` starts at its own source `x i`. -/
theorem tuple_scheme_bound_multi :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex),
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀) →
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
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw (A ∩ {ω | ∀ i : S, Sc.pathJet ω (w i) (x i) ∈ T i}) ≤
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
  let xin : S → ParamSpace → R2 := fun i ω => Sc.tupleIn S ω (w i) (t i) i (sgn i) (x i)
  let Din : S → ParamSpace → PlaneOp := fun i ω =>
    (Sc.multiU S ω (w i) (t i) i (sgn i)).derT (x i)
  let Vf : S → ParamSpace → ConservativeMap := fun i ω => Sc.multiV S ω (w i) (t i) i (sgn i)
  let Φ : ParamSpace → S → Torus × RowFrame := fun ω i => Sc.pathJet ω (w i) (x i)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => Sc.measurable_pathJet (w i) (x i)
  have hS' : ∀ i ∈ S, 0 < ampA Sc.ε Sc.κ i.size ∧ ampA Sc.ε Sc.κ i.size ≤ ρ₁ ∧
      0 < ampD Sc.ε Sc.κ i.size ∧ ampD Sc.ε Sc.κ i.size ≤ d₁ := fun i hi =>
    ⟨Sc.ampA_pos i, (hS i hi).2.2.1.trans (hρa.trans (by linarith)),
      div_pos (Sc.ampA_pos i) (size_pos i), (hS i hi).2.2.2.trans (min_le_left _ _)⟩
  have hbd : ∀ i ω, ‖xin i ω - (i : FactorIndex).centre‖ ≤ ρ₁ ∧
      |LinearMap.det (Din i ω : R2 →ₗ[ℝ] R2)| = 1 := by
    intro i ω
    refine ⟨(Sc.tupleIn_norm_le S ω (w i) (t i) i (sgn i) (x i)).trans ?_,
      (Sc.multiU S ω (w i) (t i) i (sgn i)).abs_det_derT (x i)⟩
    have := (hS i i.2).1
    linarith
  have hfz : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' →
      xin i ω = xin i ω' ∧ Din i ω = Din i ω' ∧ Vf i ω = Vf i ω' := by
    intro i ω ω' h
    simp [xin, Din, Vf, tupleIn, Sc.multiU_eq S h, Sc.multiV_eq S h]
  have hset : {ω | ∀ i : S, Sc.pathJet ω (w i) (x i) ∈ T i} = {ω | ∀ i, Φ ω i ∈ T i} := rfl
  rw [hset]
  refine H Sc.ε Sc.κ S hS' sgn hAm hΦ xin Din Vf hbd hfz (fun ω hω i => ?_) T hT o
  obtain ⟨hθ, hcore, hfar, hfart⟩ := hA ω hω i
  obtain ⟨hs, hsz, ha, hd⟩ := hS i i.2
  have hsmall : (2 * R₀ + 3) * (i : FactorIndex).size + ampA Sc.ε Sc.κ (i : FactorIndex).size
      < 1 := by
    have h1 : R₀ * (i : FactorIndex).size ≤ R₀ * ρ₀ := mul_le_mul_of_nonneg_left hs hR₀.le
    nlinarith
  exact Sc.tuple_cmp hR₀ hR S i i.2 (FactorIndex.five_le_l_of_size_le _ (hs.trans hρc)) hsz
    (hd.trans (min_le_right _ _)) hsmall ω (w i) (t i) (sgn i) (ht i) (hti i) (x i) hθ hcore
    hfar hfart

variable (Sc : FactorScheme)

/-- The jet of a one-letter forward path is the jet of the generator. -/
theorem pathJet_single (ω : ParamSpace) (g : Bool) (y : Torus) :
    Sc.pathJet ω [(g, true)] y =
      (((Sc.pair ω).sel g).torusMap y, frameOf (((Sc.pair ω).sel g).derT y)) := by
  have hl : (Sc.pair ω).letterCM (g, true) = (Sc.pair ω).sel g := by
    simp [ConservativePair.letterCM]
  have h1 : ((Sc.pair ω).signedCM [(g, true)]).torusMap y = ((Sc.pair ω).sel g).torusMap y := by
    rw [ConservativePair.torusMap_signedCM_cons, ConservativePair.signedCM, torusMap_id_sd, hl]
  have h2 : ((Sc.pair ω).signedCM [(g, true)]).derT y = ((Sc.pair ω).sel g).derT y := by
    rw [ConservativePair.signedCM, ConservativePair.signedCM, derT_comp_sd, derT_id_sd, hl]
    rfl
  simp only [pathJet, h1, h2]

/-- **One-step forward paths from separated sources** (L589–593). `S` is the set of selected
factors, one per edge, indexed by `S` itself; edge `i` is the forward use of `i`'s generator at
the source `x i`. Sources of edges with the same generator are `τ`-separated, and the sizes
satisfy `5 s + 2 C a_s ≤ τ / L`. Then on the event that every image `h(x i)` lies in the core
of its factor, the probability that every jet `(h(x i), D_{x i} h)` lies in `T i` is at most
`∏_i C a_i⁻² d_i⁻³ (m ⊗ H)(T_i)`. The selected factors are distinct and each misses all other
uses, which gives the margins of `lem:delete`; the cube condition is almost sure. -/
theorem onestep_scheme_bound :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (S : Finset FactorIndex)
      {τ : ℝ}, 0 ≤ τ →
      (∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
        ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ ∧
        5 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size ≤ τ / Sc.L) →
      ∀ x : S → Torus, (∀ i j : S, i ≠ j → (i : FactorIndex).gen = (j : FactorIndex).gen →
        τ < dist (x i) (x j)) →
      ∀ T : S → Set (Torus × RowFrame), (∀ i, MeasurableSet (T i)) → ∀ o : S → R2,
      paramLaw {ω | ∀ i : S,
          dist (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i))
            (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
          (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i),
            frameOf (((Sc.pair ω).sel (i : FactorIndex).gen).derT (x i))) ∈ T i} ≤
        ∏ i : S, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (i : FactorIndex).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (i : FactorIndex).size ^ 3)⁻¹ *
          torusFrameMass (o i) (T i) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := tuple_scheme_bound_multi
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc S τ hτ hS x hsep T hT o => ?_⟩
  set cube := Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)
  let A : Set ParamSpace := {ω | ∀ i : S, ω i ∈ cube ∧
    dist (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size}
  have hAm : MeasurableSet A := by
    have : A = ⋂ i : S, ((fun ω : ParamSpace => ω i) ⁻¹' cube ∩
        {ω | dist (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i))
          (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size}) := by
      ext ω; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply _ measurableSet_Icc).inter
      (measurableSet_le ((Sc.measurable_sel_torusMap _ _).dist measurable_const)
        measurable_const)
  have hBad : paramLaw (⋃ i : S, {ω : ParamSpace | ω i ∉ cube}) = 0 :=
    measure_iUnion_null fun i => paramLaw_not_cube i
  have hsub : {ω : ParamSpace | ∀ i : S,
      dist (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i))
        (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
      (((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x i),
        frameOf (((Sc.pair ω).sel (i : FactorIndex).gen).derT (x i))) ∈ T i} ⊆
      (A ∩ {ω | ∀ i : S, Sc.pathJet ω [((i : FactorIndex).gen, true)] (x i) ∈ T i}) ∪
        ⋃ i : S, {ω : ParamSpace | ω i ∉ cube} := by
    intro ω hω
    by_cases hc : ∀ i : S, ω i ∈ cube
    · left
      refine ⟨fun i => ⟨hc i, (hω i).1⟩, fun i => ?_⟩
      rw [Sc.pathJet_single]
      exact (hω i).2
    · right
      obtain ⟨i, hi⟩ := not_forall.1 hc
      exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hBad, add_zero]
  refine H Sc S (fun i hi => ⟨(hS i hi).1, (hS i hi).2.1, (hS i hi).2.2.1, (hS i hi).2.2.2.1⟩)
    x (fun i => [((i : FactorIndex).gen, true)]) (fun _ => 0) (fun _ => true)
    (fun _ => by simp) (fun _ => rfl) A hAm (fun ω hω i => ?_) T hT o
  have hchi : ∀ (g : Bool) (y : Torus), Sc.chiS ω (g, true)
      (((Sc.pair ω).signedCM ([(g, true)].take 0)).torusMap y) =
        ((Sc.pair ω).sel g).torusMap y := by
    intro g y
    simp only [List.take_zero, ConservativePair.signedCM, torusMap_id_sd]
    rfl
  refine ⟨(hω i).1, ?_, fun k hk hk0 => absurd (by simpa using hk) hk0, ?_⟩
  · rw [hchi]; exact (hω i).2
  · simp only [List.take_zero, ConservativePair.signedCM, torusMap_id_sd]
    intro r hr hm
    set f := (Sc.ord S (i : FactorIndex).gen)[r]
    obtain ⟨hfS, hfg⟩ := Sc.mem_S_of_mem_ord S _ f (List.getElem_mem hr)
    have hfi : (⟨f, hfS⟩ : S) ≠ i := by
      intro h
      have : f = (i : FactorIndex) := congrArg Subtype.val h
      simp [f, this] at hm
    have hcore := (hω ⟨f, hfS⟩).2
    simp only at hcore
    rw [hfg] at hcore
    have hp := Sc.dist_chi_gt_of_private ω (i : FactorIndex).gen _ _
      (hsep i ⟨f, hfS⟩ hfi.symm hfg.symm)
    have hsf := (hS f hfS).2.2.2.2
    have h3 := dist_triangle (Sc.chiS ω ((i : FactorIndex).gen, true) (x i))
      (tproj f.centre) (Sc.chiS ω ((i : FactorIndex).gen, true) (x ⟨f, hfS⟩))
    have e1 : Sc.chiS ω ((i : FactorIndex).gen, true) (x ⟨f, hfS⟩) =
      ((Sc.pair ω).sel (i : FactorIndex).gen).torusMap (x ⟨f, hfS⟩) := rfl
    rw [dist_comm (tproj f.centre), e1] at h3
    rw [e1] at hp
    linarith

/-- **One-step forward paths, indexed by edges.** As `onestep_scheme_bound`, with the edges
indexed by a finite type `E` and the selected factors given by an injective map `φ`
(distinct factors for distinct edges, in particular for equal labels). -/
theorem onestep_edge_bound :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {E : Type*} [Fintype E]
      (φ : E → FactorIndex), Function.Injective φ → ∀ {τ : ℝ}, 0 ≤ τ →
      (∀ e, (φ e).size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ (φ e).size < (φ e).size ∧
        ampA Sc.ε Sc.κ (φ e).size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ (φ e).size ≤ d₀ ∧
        5 * (φ e).size + 2 * Sc.motionC * ampA Sc.ε Sc.κ (φ e).size ≤ τ / Sc.L) →
      ∀ x : E → Torus, (∀ e e', e ≠ e' → (φ e).gen = (φ e').gen → τ < dist (x e) (x e')) →
      ∀ T : E → Set (Torus × RowFrame), (∀ e, MeasurableSet (T e)) → ∀ o : E → R2,
      paramLaw {ω | ∀ e,
          dist (((Sc.pair ω).sel (φ e).gen).torusMap (x e)) (tproj (φ e).centre) ≤ (φ e).size ∧
          (((Sc.pair ω).sel (φ e).gen).torusMap (x e),
            frameOf (((Sc.pair ω).sel (φ e).gen).derT (x e))) ∈ T e} ≤
        ∏ e, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (φ e).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (φ e).size ^ 3)⁻¹ * torusFrameMass (o e) (T e) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := onestep_scheme_bound
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc E _ φ hφ τ hτ hS x hsep T hT o => ?_⟩
  classical
  set S : Finset FactorIndex := Finset.univ.image φ
  have hmem : ∀ i : S, ∃ e, φ e = (i : FactorIndex) := fun i => by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 i.2
    exact ⟨e, he⟩
  let ψ : S → E := fun i => (hmem i).choose
  have hψ : ∀ i, φ (ψ i) = (i : FactorIndex) := fun i => (hmem i).choose_spec
  have hbij : Function.Bijective ψ := by
    refine ⟨fun i j h => Subtype.ext ?_, fun e => ?_⟩
    · rw [← hψ i, ← hψ j, h]
    · refine ⟨⟨φ e, Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩⟩, hφ ?_⟩
      rw [hψ]
  have hS' : ∀ i ∈ S, i.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ i.size < i.size ∧
      ampA Sc.ε Sc.κ i.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ i.size ≤ d₀ ∧
      5 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size ≤ τ / Sc.L := by
    intro i hi
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hi
    exact hS e
  have hsep' : ∀ i j : S, i ≠ j → (i : FactorIndex).gen = (j : FactorIndex).gen →
      τ < dist (x (ψ i)) (x (ψ j)) := by
    intro i j hij hg
    refine hsep _ _ (fun h => hij (hbij.1 h)) ?_
    rw [hψ, hψ]; exact hg
  have key := H Sc S hτ hS' (fun i => x (ψ i)) hsep' (fun i => T (ψ i)) (fun i => hT _)
    (fun i => o (ψ i))
  refine (measure_mono ?_).trans (key.trans_eq ?_)
  · intro ω hω i
    have h := hω (ψ i)
    rw [hψ] at h
    exact h
  · refine Fintype.prod_bijective ψ hbij _ _ fun i => ?_
    rw [hψ]

/-- **The `m ⊗ H` mass of a ball times a frame set.** For `2r < 1`, the unit-cell mass of
`closedBall (tproj p₀) r ×ˢ Z`, anchored at `p₀ − r`, is at most `(2r)² H(Z)`. -/
theorem torusFrameMass_ball_le (p₀ : R2) {r : ℝ} (hr : 0 ≤ r) (hr1 : 2 * r < 1)
    (Z : Set RowFrame) :
    torusFrameMass (p₀ - fun _ => r) (closedBall (tproj p₀) r ×ˢ Z) ≤
      ENNReal.ofReal ((2 * r) ^ 2) * frameHaar Z := by
  refine (torusFrameMass_le_box _ hr1 Z (closedBall (tproj p₀) r ×ˢ Z)
    fun z D (hz : (z, D) ∈ closedBall (tproj p₀) r ×ˢ Z) => ⟨?_, hz.2⟩).trans ?_
  · refine ⟨nearLift p₀ z, ⟨fun k => ?_, fun k => ?_⟩, tproj_nearLift _ _⟩ <;>
    · have h1 : dist p₀ (nearLift p₀ z) ≤ r := by
        rw [dist_nearLift, dist_comm]; exact hz.1
      have h2 := (dist_le_pi_dist p₀ (nearLift p₀ z) k).trans h1
      rw [Real.dist_eq, abs_le] at h2
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
  · rw [Measure.prod_prod, Real.volume_Icc_pi]
    gcongr
    simp only [Fin.prod_univ_two, Pi.add_apply, Pi.sub_apply]
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-! ### (eq:gridjets) for one grid tuple and one disk list -/

open OrbitGraph

/-- The target of an edge `p = (b, i)` of the pattern graph `σ` (`σ b i = some (edgeTgt σ p)`
for edges; the source itself for non-edges). -/
def edgeTgt {V : Type*} (σ : Bool → V → Option V) (p : Bool × V) : V :=
  (σ p.1 p.2).getD p.2

/-- **(eq:gridjets) for one fixed grid tuple and one fixed disk list** (L585–598). The pattern
graph `σ` has vertices `V` and edges `p = (b, i)` (`σ b i = some j`, the equation
`h_b(x_i) = x_j`). Fix a `τ`-separated tuple `y`, a dyadic size `s = 2^{-l}` with
`5 s + 2 C a_s ≤ τ / L`, and one size-`s` factor `(b, l, c p)` per edge `p = (b, i)`, distinct
for equal labels. The probability that every edge has its image `h_b(y_i)` in the core of its
factor, within `r` of `y_j`, and its frame `D_{y_i} h_b` in `Z p`, is at most
`∏_p C a_s⁻² d_s⁻³ (2r)² H(Z p)`. -/
theorem gridjets_fixed :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {V : Type*} [Fintype V]
      [DecidableEq V] (σ : Bool → V → Option V) (l : ℕ) {τ : ℝ}, 0 ≤ τ →
      ((2 : ℝ)⁻¹ ^ l ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l ∧
        ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ ∧ ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ d₀ ∧
        5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ τ / Sc.L) →
      ∀ y : V → Torus, (∀ i j, i ≠ j → τ < dist (y i) (y j)) →
      ∀ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
      (∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q) →
      ∀ {r : ℝ}, 0 ≤ r → 2 * r < 1 →
      ∀ Z : edgeSet σ → Set RowFrame, (∀ p, MeasurableSet (Z p)) →
      paramLaw {ω | ∀ p : edgeSet σ,
          dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
            (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre) ≤ (2 : ℝ)⁻¹ ^ l ∧
          dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
            (y (edgeTgt σ p)) ≤ r ∧
          frameOf (((Sc.pair ω).sel (p : Bool × V).1).derT (y (p : Bool × V).2)) ∈ Z p} ≤
        ∏ p : edgeSet σ, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          (ENNReal.ofReal ((2 * r) ^ 2) * frameHaar (Z p)) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := onestep_edge_bound
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc V _ _ σ l τ hτ hs y hsep c hc r hr hr1 Z hZ => ?_⟩
  let φ : edgeSet σ → FactorIndex := fun p => FactorIndex.mk (p : Bool × V).1 l (c p)
  have hφ : Function.Injective φ := by
    intro p q h
    simp only [φ, FactorIndex.mk.injEq, heq_eq_eq, true_and] at h
    exact hc p q h.1 h.2
  let lift : V → R2 := fun j => nearLift 0 (y j)
  have hlift : ∀ j, tproj (lift j) = y j := fun j => tproj_nearLift _ _
  let T : edgeSet σ → Set (Torus × RowFrame) := fun p =>
    closedBall (tproj (lift (edgeTgt σ p))) r ×ˢ Z p
  have hT : ∀ p, MeasurableSet (T p) := fun p => measurableSet_closedBall.prod (hZ p)
  have key := H Sc φ hφ hτ (fun _ => hs) (fun p => y (p : Bool × V).2)
    (fun p q hpq hg => hsep _ _ fun h => hpq (Subtype.ext (Prod.ext hg h))) T hT
    (fun p => lift (edgeTgt σ p) - fun _ => r)
  refine (measure_mono ?_).trans (key.trans (Finset.prod_le_prod fun p _ => ?_))
  · intro ω hω p
    refine ⟨(hω p).1, ?_, (hω p).2.2⟩
    show dist _ _ ≤ r
    rw [hlift]
    exact (hω p).2.1
  · exact mul_le_mul_right (torusFrameMass_ball_le _ hr hr1 (Z p)) _

/-! ### The union over grid tuples and disk lists -/

/-- The level-`n` grid: the centres of the size-`2^{-n}` factors (a `2^{-n}`-net of `4^n`
points, `exists_core_centre`). -/
def gridPoint (n : ℕ) (k : Fin (2 ^ n) × Fin (2 ^ n)) : Torus :=
  tproj (FactorIndex.mk true n k).centre

/-- The event of (eq:gridjets) for the grid tuple `k`, the disk list `c`, radius `r` and frame
tests `Z`. -/
def gridEvent (Sc : FactorScheme) {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) (n l : ℕ) (r : ℝ) (Z : edgeSet σ → Set RowFrame)
    (k : V → Fin (2 ^ n) × Fin (2 ^ n)) (c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l)) :
    Set ParamSpace :=
  {ω | ∀ p : edgeSet σ,
    dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (gridPoint n (k (p : Bool × V).2)))
      (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre) ≤ (2 : ℝ)⁻¹ ^ l ∧
    dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (gridPoint n (k (p : Bool × V).2)))
      (gridPoint n (k (edgeTgt σ p))) ≤ r ∧
    frameOf (((Sc.pair ω).sel (p : Bool × V).1).derT (gridPoint n (k (p : Bool × V).2))) ∈ Z p}

/-- **(eq:gridjets), the union over separated grid tuples and disk lists** (L590–598). The
probability that some `τ`-separated level-`n` grid tuple, with some disk list distinct for
equal labels, satisfies the rounded equations with frames in `Z`, is at most
`(4^n)^v (4^l)^e ∏_p C a_s⁻² d_s⁻³ (2r)² H(Z p)`. For `r = (L+2) 2^{-n}` this is
`C_{ζ,graph} u^{2e − 2v} ∏_p H(Z p)` with `u = 2^{-n}`. -/
theorem gridjets_union :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {V : Type*} [Fintype V]
      [DecidableEq V] (σ : Bool → V → Option V) (l : ℕ) {τ : ℝ}, 0 ≤ τ →
      ((2 : ℝ)⁻¹ ^ l ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l ∧
        ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ ∧ ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ d₀ ∧
        5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ τ / Sc.L) →
      ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → 2 * r < 1 →
      ∀ Z : edgeSet σ → Set RowFrame, (∀ p, MeasurableSet (Z p)) →
      paramLaw (⋃ k : V → Fin (2 ^ n) × Fin (2 ^ n), ⋃ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
          ⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
            ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r Z k c) ≤
        ((4 : ℝ≥0∞) ^ n) ^ Fintype.card V * ((4 : ℝ≥0∞) ^ l) ^ (edgeSet σ).card *
        ∏ p : edgeSet σ, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          (ENNReal.ofReal ((2 * r) ^ 2) * frameHaar (Z p)) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := gridjets_fixed
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc V _ _ σ l τ hτ hs n r hr hr1 Z hZ => ?_⟩
  set B := ∏ p : edgeSet σ, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
    ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
    (ENNReal.ofReal ((2 * r) ^ 2) * frameHaar (Z p))
  have hone : ∀ (k : V → Fin (2 ^ n) × Fin (2 ^ n)) (c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l)),
      paramLaw (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
        ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
        Sc.gridEvent σ n l r Z k c) ≤ B := by
    intro k c
    by_cases h : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
        ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q
    · rw [show (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r Z k c) = Sc.gridEvent σ n l r Z k c from iSup_pos h]
      exact H Sc σ l hτ hs (fun i => gridPoint n (k i)) h.1 c h.2 hr hr1 Z hZ
    · rw [show (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r Z k c) = ∅ from iSup_neg h, measure_empty]
      exact bot_le
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => (measure_iUnion_le _).trans
    ((tsum_fintype _).trans_le (Finset.sum_le_sum fun c _ => hone k c))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  push_cast
  rw [mul_assoc]
  apply le_of_eq
  congr 2 <;> rw [← mul_pow] <;> norm_num

/-! ### Rounding an exact solution (L580–585) -/

/-- An exact `ζ`-separated solution of the pattern graph `σ` for the pair at `ω`. -/
def ExactSol (Sc : FactorScheme) {V : Type*} (σ : Bool → V → Option V) (ζ : ℝ)
    (ω : ParamSpace) : Prop :=
  ∃ x : V → Torus, (∀ i j, i ≠ j → ζ ≤ dist (x i) (x j)) ∧
    ∀ b i j, σ b i = some j → ((Sc.pair ω).sel b).torusMap (x i) = x j

/-- **Rounding** (L580–590). An exact `ζ`-separated solution rounds to a `ζ/2`-separated
level-`n` grid tuple satisfying the rounded equations with `r = (L+1) 2^{-n}`, with one
size-`2^{-l}` disk per edge, distinct for equal labels, provided `4 · 2^{-n} < ζ` and
`2 · 2^{-l} < ζ / 2 / L`. The frames are tested by any `Z` containing all derivatives. -/
theorem exactSol_subset_gridUnion {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (l n : ℕ) (hu : 4 * (2 : ℝ)⁻¹ ^ n < ζ)
    (hl : 2 * (2 : ℝ)⁻¹ ^ l < ζ / 2 / Sc.L) (Z : edgeSet σ → Set RowFrame)
    (hZ : ∀ ω (p : edgeSet σ) y, frameOf (((Sc.pair ω).sel (p : Bool × V).1).derT y) ∈ Z p) :
    {ω | Sc.ExactSol σ ζ ω} ⊆
      ⋃ k : V → Fin (2 ^ n) × Fin (2 ^ n), ⋃ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
        ⋃ (_ : (∀ i j, i ≠ j → ζ / 2 < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
        Sc.gridEvent σ n l ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n) Z k c := by
  rintro ω ⟨x, hsep, heq⟩
  set u : ℝ := (2 : ℝ)⁻¹ ^ n
  have hk : ∀ i, ∃ k, dist (x i) (gridPoint n k) ≤ u := fun i =>
    exists_core_centre (x i) true n
  choose k hk using hk
  set y : V → Torus := fun i => gridPoint n (k i)
  have hc : ∀ p : edgeSet σ, ∃ c, dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap
      (y (p : Bool × V).2)) (tproj (FactorIndex.mk (p : Bool × V).1 l c).centre) ≤
      (FactorIndex.mk (p : Bool × V).1 l c).size := fun p =>
    exists_core_centre _ _ l
  choose c hc using hc
  have hsepy : ∀ i j, i ≠ j → ζ / 2 < dist (y i) (y j) := by
    intro i j hij
    have h1 := hsep i j hij
    have h2 := dist_triangle4 (x i) (y i) (y j) (x j)
    have h3 := hk i
    have h4 := hk j
    rw [dist_comm (y j)] at h2
    show ζ / 2 < dist (gridPoint n (k i)) (gridPoint n (k j))
    have : 0 < u := by positivity
    linarith
  refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨⟨hsepy, ?_⟩, ?_⟩⟩⟩
  · intro p q hpq hcpq
    by_contra hne
    have hi : (p : Bool × V).2 ≠ (q : Bool × V).2 := fun h => hne (Subtype.ext (Prod.ext hpq h))
    have hd := Sc.dist_chi_gt_of_private ω (p : Bool × V).1 _ _ (hsepy _ _ hi)
    have h1 := hc p
    have h2 := hc q
    have e : FactorIndex.mk (q : Bool × V).1 l (c q) = FactorIndex.mk (p : Bool × V).1 l (c p) := by
      rw [hpq, hcpq]
    rw [e] at h2
    rw [← hpq] at h2
    have h3 := dist_triangle_right (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
      (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (q : Bool × V).2))
      (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre)
    have e1 : ∀ z, Sc.chiS ω ((p : Bool × V).1, true) z = ((Sc.pair ω).sel (p : Bool × V).1).torusMap z :=
      fun z => rfl
    rw [e1, e1] at hd
    simp only [FactorIndex.size] at h1 h2
    linarith
  · intro p
    refine ⟨hc p, ?_, hZ ω p _⟩
    obtain ⟨⟨b, i⟩, hp⟩ := p
    have hsome : (σ b i).isSome := by
      simpa [edgeSet] using hp
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hsome
    have ht : edgeTgt σ (b, i) = j := by simp [edgeTgt, hj]
    show dist (((Sc.pair ω).sel b).torusMap (y i)) (y (edgeTgt σ (b, i))) ≤ (Sc.L + 1) * u
    rw [ht]
    have h1 := Sc.dist_sel_torusMap_le ω b (y i) (x i)
    have h2 := heq b i j hj
    have h3 := dist_triangle (((Sc.pair ω).sel b).torusMap (y i))
      (((Sc.pair ω).sel b).torusMap (x i)) (y j)
    rw [h2] at h1 h3
    have h4 := hk i
    have h5 := hk j
    rw [dist_comm] at h4
    have hL : 0 ≤ Sc.L := by linarith [Sc.hL]
    have : Sc.L * dist (y i) (x i) ≤ Sc.L * u := mul_le_mul_of_nonneg_left h4 hL
    show _ ≤ (Sc.L + 1) * u
    linarith

end FactorScheme

end TorusEoA

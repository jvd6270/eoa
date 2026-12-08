import TorusEoA.GraphGrid
import TorusEoA.Freeness

/-!
# No exact solution of a graph with `e > v` (`lem:graph`, L599–600)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:graph`, L565–622.

## Main results

* `boundedFrames`, `frameOf_mem_boundedFrames`, `frameHaar_boundedFrames_le`: the compact frame
  set `M` (entries in `[-L, L]`) contains every derivative of the generators, and
  `H(M) ≤ 4 L (2L)³`.
* `FactorScheme.exists_graph_scale`: a fixed dyadic size `s = 2^{-l} ≪ ζ/L` meeting the size
  conditions of `gridjets_union` and `exactSol_subset_gridUnion`.
* `FactorScheme.paramLaw_exactSol_eq_zero`, `FactorScheme.ae_not_exactSol`: **for a fixed
  pattern graph with `e > v` and a fixed separation `ζ > 0`, almost surely there is no exact
  solution** (L599–600). The grid probabilities are `O(u^{2e−2v}) → 0`.
* `exists_sep_finset`, `FactorScheme.exists_exactSol_of_hasFiniteJointOrbit`: a finite joint
  orbit is an exact `1/(m+1)`-separated solution of a total graph on `Fin v`, which has
  `e = 2v > v` edges (`card_edgeSet_of_total`).
* `FactorScheme.ae_not_hasFiniteJointOrbit`: **almost surely there is no finite joint orbit**
  (countable union over `v`, the graphs on `Fin v` and `m`).

## Not yet formalized

* The `e = v` resonance case and the nondegeneracy of fixed points (`FixNondegenerate`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-- The compact frame set `M`: both rows in `[-L, L]²`. -/
def boundedFrames (L : ℝ) : Set RowFrame :=
  Icc (fun _ => -L) ((fun _ => -L) + fun _ => 2 * L) ×ˢ
    Icc (fun _ => -L) ((fun _ => -L) + fun _ => 2 * L)

theorem measurableSet_boundedFrames (L : ℝ) : MeasurableSet (boundedFrames L) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem norm_single_one_le (j : Fin 2) : ‖(Pi.single j (1 : ℝ) : R2)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- A plane operator of norm `≤ L` has its frame in `M`. -/
theorem frameOf_mem_boundedFrames {L : ℝ} {X : PlaneOp} (hX : ‖X‖ ≤ L) :
    frameOf X ∈ boundedFrames L := by
  have hb : ∀ j k, |X (Pi.single j 1) k| ≤ L := fun j k =>
    calc |X (Pi.single j 1) k| = ‖X (Pi.single j 1) k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖X (Pi.single j 1)‖ := norm_le_pi_norm _ k
      _ ≤ ‖X‖ * ‖(Pi.single j (1 : ℝ) : R2)‖ := X.le_opNorm _
      _ ≤ L * 1 := mul_le_mul hX (norm_single_one_le j) (norm_nonneg _)
          ((norm_nonneg _).trans hX)
      _ = L := mul_one L
  rw [frameOf_apply]
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ⟨fun j => ?_, fun j => ?_⟩⟩ <;>
    simp only [Pi.add_apply] <;>
    · have h0 := abs_le.1 (hb j 0)
      have h1 := abs_le.1 (hb j 1)
      linarith

/-- `H(M) ≤ 4 L (2L)³`. -/
theorem frameHaar_boundedFrames_le {L : ℝ} (hL : 0 < L) :
    frameHaar (boundedFrames L) ≤ ENNReal.ofReal (4 * L * (2 * L) ^ 3) :=
  frameHaar_box_le _ _ (by linarith) hL fun w hw j => by
    have h1 := hw.1 j
    have h2 := hw.2 j
    simp only [Pi.add_apply] at h1 h2
    rw [abs_le]
    constructor <;> linarith

namespace FactorScheme

open OrbitGraph

variable (Sc : FactorScheme)

/-- **The fixed scale** (L587): a dyadic size `s = 2^{-l}` with `s ≤ ρ₀`, `C a_s < s`,
`a_s ≤ ρ₀`, `d_s ≤ d₀`, `5 s + 2 C a_s ≤ ζ/(2L)` and `2 s < ζ/(2L)`. -/
theorem exists_graph_scale {ζ : ℝ} (hζ : 0 < ζ) {d₀ ρ₀ : ℝ} (hd₀ : 0 < d₀) (hρ₀ : 0 < ρ₀) :
    ∃ l : ℕ, (2 : ℝ)⁻¹ ^ l ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l ∧
      ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ ∧ ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ d₀ ∧
      5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ζ / 2 / Sc.L ∧
      2 * (2 : ℝ)⁻¹ ^ l < ζ / 2 / Sc.L := by
  have hε := Sc.hε
  have hK := Sc.motionC_nonneg
  have hL : 0 < Sc.L := by linarith [Sc.hL]
  set K := Sc.motionC
  set ε := Sc.ε
  set L := Sc.L
  set δ : ℝ := min (min 1 ρ₀) (min (ρ₀ / (ε + 1)) (min (d₀ / (ε + 1))
    (min (1 / (2 * (K * ε + 1))) (ζ / (12 * L)))))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]
    refine ⟨⟨one_pos, hρ₀⟩, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨l, ?_⟩
  set s : ℝ := (2 : ℝ)⁻¹ ^ l
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ δ := hl.le
  have hs1 : s ≤ 1 := hsδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsρ : s ≤ ρ₀ := hsδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsρ' : s * (ε + 1) ≤ ρ₀ := by
    rw [← le_div_iff₀ (by positivity)]
    exact hsδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsd : s * (ε + 1) ≤ d₀ := by
    rw [← le_div_iff₀ (by positivity)]
    exact hsδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsK : s * (2 * (K * ε + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hsδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hsζ : s * (12 * L) ≤ ζ := by
    rw [← le_div_iff₀ (by positivity)]
    exact hsδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hpow : s ^ Sc.κ ≤ s ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith [Sc.hκ])
  have hA : ampA ε Sc.κ s ≤ ε * s ^ 2 := mul_le_mul_of_nonneg_left hpow hε.le
  have hA0 : 0 ≤ ampA ε Sc.κ s := mul_nonneg hε.le (Real.rpow_nonneg hs0.le _)
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hD : ampD ε Sc.κ s ≤ ε * s := by
    rw [ampD, div_le_iff₀ hs0]
    nlinarith
  have hKA : K * ampA ε Sc.κ s ≤ s / 2 := by
    have : K * ampA ε Sc.κ s ≤ K * (ε * s ^ 2) := mul_le_mul_of_nonneg_left hA hK
    have h2 : K * ε * s ≤ 1 / 2 := by nlinarith
    nlinarith
  have hζL : 6 * s ≤ ζ / 2 / L := by
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨hsρ, by linarith, by nlinarith, by nlinarith, by nlinarith, by linarith⟩

/-- **No exact solution of a graph with `e > v`** (L599–600). For a fixed pattern graph `σ`
with more edges than vertices and a fixed separation `ζ > 0`, the set of parameters for which
the pair has an exact `ζ`-separated solution is `paramLaw`-null (as an outer measure; no
measurability is claimed). An exact solution implies success on every sufficiently fine grid,
whose probability is `O(u^{2e−2v}) → 0`. -/
theorem paramLaw_exactSol_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (hζ : 0 < ζ)
    (hev : Fintype.card V < (edgeSet σ).card) :
    paramLaw {ω | Sc.ExactSol σ ζ ω} = 0 := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := gridjets_union
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := Sc.exists_graph_scale hζ hd₀ hρ₀
  have hL : 0 < Sc.L := by linarith [Sc.hL]
  set M := boundedFrames Sc.L
  set Z : edgeSet σ → Set RowFrame := fun _ => M
  have hZ : ∀ ω (p : edgeSet σ) y,
      frameOf (((Sc.pair ω).sel (p : Bool × V).1).derT y) ∈ Z p := fun ω p y =>
    frameOf_mem_boundedFrames (Sc.bound ω _ y).1
  set A : ℝ≥0∞ := (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
    ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹
  set X : ℝ≥0∞ := A * (ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) *
    ENNReal.ofReal (4 * Sc.L * (2 * Sc.L) ^ 3))
  set e := (edgeSet σ).card
  set v := Fintype.card V
  set K : ℝ≥0∞ := ((4 : ℝ≥0∞) ^ l) ^ e * X ^ e
  have hKtop : K ≠ ⊤ := by
    simp only [K, X, A]
    finiteness
  -- the bound at level `n`
  have hbound : ∀ n : ℕ, 4 * (2 : ℝ)⁻¹ ^ n < ζ → 2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n) < 1 →
      paramLaw {ω | Sc.ExactSol σ ζ ω} ≤ K * (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n hn1 hn2
    set q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n
    have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hr0 : 0 ≤ (Sc.L + 1) * (2 : ℝ)⁻¹ ^ n := by positivity
    have hsub := Sc.exactSol_subset_gridUnion σ l n hn1 h6 Z hZ
    have hU := H Sc σ l (τ := ζ / 2) (by positivity) ⟨h1, h2, h3, h4, h5⟩ n hr0 hn2 Z
      (fun _ => measurableSet_boundedFrames _)
    have hofr : ENNReal.ofReal ((2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2) =
        ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) * q ^ 2 := by
      rw [show (2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2 =
          (2 * (Sc.L + 1)) ^ 2 * ((2 : ℝ)⁻¹ ^ n) ^ 2 by ring,
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity) 2,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) n,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hterm : ∀ p : edgeSet σ, A * (ENNReal.ofReal ((2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2) *
        frameHaar (Z p)) ≤ X * q ^ 2 := by
      intro p
      rw [hofr]
      calc A * (ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) * q ^ 2 * frameHaar (Z p))
          ≤ A * (ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) * q ^ 2 *
            ENNReal.ofReal (4 * Sc.L * (2 * Sc.L) ^ 3)) := by
            gcongr
            exact frameHaar_boundedFrames_le hL
        _ = X * q ^ 2 := by simp only [X]; ring
    have h4q : (4 : ℝ≥0∞) ^ n * q ^ 2 = 1 := by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul, ← mul_pow,
        ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_pow]
    have hpow : ((4 : ℝ≥0∞) ^ n) ^ v * (q ^ 2) ^ e ≤ q := by
      obtain ⟨k, hk⟩ : ∃ k, e = v + (k + 1) := ⟨e - v - 1, by omega⟩
      rw [hk, pow_add, ← mul_assoc, ← mul_pow, h4q, one_pow, one_mul, pow_succ]
      calc (q ^ 2) ^ k * q ^ 2 ≤ 1 * q ^ 2 := by
            gcongr
            exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hq1)
        _ = q * q := by ring
        _ ≤ q * 1 := by gcongr
        _ = q := mul_one q
    refine (measure_mono hsub).trans (hU.trans ?_)
    calc ((4 : ℝ≥0∞) ^ n) ^ v * ((4 : ℝ≥0∞) ^ l) ^ e *
          ∏ p : edgeSet σ, A * (ENNReal.ofReal ((2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2) *
            frameHaar (Z p))
        ≤ ((4 : ℝ≥0∞) ^ n) ^ v * ((4 : ℝ≥0∞) ^ l) ^ e * ∏ _p : edgeSet σ, X * q ^ 2 := by
          exact mul_le_mul_right (Finset.prod_le_prod fun p _ => hterm p) _
      _ = K * (((4 : ℝ≥0∞) ^ n) ^ v * (q ^ 2) ^ e) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          simp only [K]
          ring
      _ ≤ K * q := by gcongr
  -- the limit
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < min (ζ / 4) (1 / (2 * (Sc.L + 1))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  have hT : Tendsto (fun n : ℕ => K * (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 (K * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      (Or.inr hKtop)
  rw [mul_zero] at hT
  refine le_antisymm (ge_of_tendsto hT (hsmall.mono fun n hn => hbound n ?_ ?_)) zero_le
  · have := hn.trans_le (min_le_left _ _)
    linarith
  · have := hn.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith

/-- **Almost surely, no exact solution of a graph with `e > v`** (L599–600). -/
theorem ae_not_exactSol {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (hζ : 0 < ζ)
    (hev : Fintype.card V < (edgeSet σ).card) :
    ∀ᵐ ω ∂paramLaw, ¬ Sc.ExactSol σ ζ ω :=
  measure_eq_zero_iff_ae_notMem.1 (Sc.paramLaw_exactSol_eq_zero σ hζ hev)

/-- A finite set of torus points has a positive minimal separation. -/
theorem exists_sep_finset (A : Finset Torus) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b := by
  classical
  set D := (A ×ˢ A).filter fun p => p.1 ≠ p.2
  by_cases hD : D.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := D.exists_min_image (fun p => dist p.1 p.2) hD
    have hp₀' := (Finset.mem_filter.1 hp₀).2
    refine ⟨dist p₀.1 p₀.2, dist_pos.2 hp₀', fun a ha b hb hab => ?_⟩
    exact hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩)
  · refine ⟨1, one_pos, fun a ha b hb hab => absurd ⟨(a, b), ?_⟩ hD⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩

/-- **A finite joint orbit gives an exact solution of a graph with `e = 2v > v`** (L592). The
vertices are the points of the orbit, numbered by `Fin v`; the graph is total, so it has `2v`
edges (`card_edgeSet_of_total`); `ζ = 1/(m+1)` is below the minimal separation. -/
theorem exists_exactSol_of_hasFiniteJointOrbit (ω : ParamSpace)
    (h : (Sc.pair ω).HasFiniteJointOrbit) :
    ∃ (v : ℕ) (σ : Bool → Fin v → Option (Fin v)) (m : ℕ),
      Fintype.card (Fin v) < (edgeSet σ).card ∧ Sc.ExactSol σ (1 / ((m : ℝ) + 1)) ω := by
  classical
  obtain ⟨A, hne, h1, h2⟩ := h
  have hinv : ∀ (b : Bool), ∀ y ∈ A, ((Sc.pair ω).sel b).torusMap y ∈ A := by
    intro b y hy
    cases b
    · exact h2 y hy
    · exact h1 y hy
  set v := Fintype.card A
  let eqv : Fin v ≃ A := (Fintype.equivFin A).symm
  let x : Fin v → Torus := fun i => (eqv i : Torus)
  let σ : Bool → Fin v → Option (Fin v) := fun b i =>
    some (eqv.symm ⟨((Sc.pair ω).sel b).torusMap (x i), hinv b _ (eqv i).2⟩)
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_finset A
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨v, σ, m, ?_, x, fun i j hij => ?_, fun b i j hj => ?_⟩
  · rw [card_edgeSet_of_total σ (fun b i => rfl), Fintype.card_fin]
    have : 0 < v := Fintype.card_pos_iff.2 ⟨⟨_, hne.choose_spec⟩⟩
    omega
  · have hxij : x i ≠ x j := fun h => hij (eqv.injective (Subtype.ext h))
    exact hm.le.trans (hsep _ (eqv i).2 _ (eqv j).2 hxij)
  · simp only [σ, Option.some.injEq] at hj
    rw [← hj]
    simp [x]

/-- **No finite joint orbit, almost surely** (`lem:graph`, first claim, L592 and L599–600). -/
theorem ae_not_hasFiniteJointOrbit :
    ∀ᵐ ω ∂paramLaw, ¬ (Sc.pair ω).HasFiniteJointOrbit := by
  classical
  set B : Set ParamSpace := ⋃ v : ℕ, ⋃ σ : Bool → Fin v → Option (Fin v), ⋃ m : ℕ,
    {ω | Fintype.card (Fin v) < (edgeSet σ).card ∧ Sc.ExactSol σ (1 / ((m : ℝ) + 1)) ω}
  have hB : paramLaw B = 0 := by
    refine measure_iUnion_null fun v => measure_iUnion_null fun σ =>
      measure_iUnion_null fun m => ?_
    by_cases hc : Fintype.card (Fin v) < (edgeSet σ).card
    · exact measure_mono_null (t := {ω | Sc.ExactSol σ (1 / ((m : ℝ) + 1)) ω})
        (fun ω hω => hω.2) (Sc.paramLaw_exactSol_eq_zero σ (by positivity) hc)
    · refine measure_mono_null (fun ω hω => absurd hω.1 hc) (measure_empty)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with ω hω hfo
  obtain ⟨v, σ, m, hc, hx⟩ := Sc.exists_exactSol_of_hasFiniteJointOrbit ω hfo
  exact hω (Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨σ, Set.mem_iUnion.2 ⟨m, hc, hx⟩⟩⟩)

end FactorScheme

end TorusEoA

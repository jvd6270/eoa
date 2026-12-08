import TorusEoA.GraphAE
import TorusEoA.Resonance

/-!
# Resonant cycles (`lem:graph`, `e = v`, L601–615)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:graph`, L565–622.

## Main results

* `le_const_mul_pi_of_rect`: a measure on a finite product bounded by `c ∏ μ_i` on measurable
  rectangles is bounded by `c · Measure.pi μ` on all measurable sets (`OuterMeasure.le_pi`).
* `FactorScheme.gridjets_fixed_pi`, `FactorScheme.gridjets_union_pi`: **(eq:gridjets) for a
  general Borel set `A` of frame tuples** (`edgeFrames`), with `H^{⊗e}(A)`.
* `dist_frameOf_le`, `FactorScheme.exactSolIn_subset_gridUnion`: **matrix rounding**: the
  rounded frames are within `L 2^{-n}` of the exact ones (`deriv_lip`) and lie in `M^e`.
* `FactorScheme.paramLaw_exactSolIn_eq_zero`, `FactorScheme.ae_not_exactSolIn`: for `e ≥ v`
  and a closed `H^{⊗e}`-null set `R` of frame tuples, almost surely there is no exact
  `ζ`-separated solution with exact frames in `R` (L610–613).
* `useMat`, `cycleMat`, `resCycle`, `isClosed_resCycle`: the resonance set
  `{D | det(C^b − 1) = 0}` of a cycle of (edge, sign) uses is closed.

## Not yet formalized

* `H^{⊗e}(resCycle cyc b) = 0` for a cycle with pairwise distinct edges, `cyc ≠ []`, `b ≥ 1`
  (Fubini in one cycle coordinate, `frameHaar_resonance`, `frameHaar_badDet`).
* The deterministic bridge from a degenerate fixed point of a reduced word to an exact
  solution of its configuration graph with frames in some `resCycle cyc b`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-- **Comparison with a product measure from measurable rectangles.** If a measure `ν` on a
finite product satisfies `ν (∏ s_i) ≤ c ∏ μ_i(s_i)` on measurable rectangles (`0 < c < ∞`),
then `ν A ≤ c (∏ μ_i)(A)` for every measurable `A`. Via `OuterMeasure.le_pi`. -/
theorem le_const_mul_pi_of_rect {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) (ν : Measure (∀ i, α i))
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) →
      ν (Set.pi univ s) ≤ c * ∏ i, μ i (s i))
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) : ν A ≤ c * Measure.pi μ A := by
  have hle : (c⁻¹ • ν).toOuterMeasure ≤ OuterMeasure.pi fun i => (μ i).toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    have h1 : ν (Set.pi univ s) ≤ c * ∏ i, μ i (s i) := by
      refine (measure_mono (Set.pi_mono fun i _ => subset_toMeasurable (μ i) (s i))).trans
        ((h _ fun i => measurableSet_toMeasurable _ _).trans_eq ?_)
      simp only [measure_toMeasurable]
    show c⁻¹ * ν (Set.pi univ s) ≤ ∏ i, μ i (s i)
    calc c⁻¹ * ν (Set.pi univ s) ≤ c⁻¹ * (c * ∏ i, μ i (s i)) := by gcongr
      _ = ∏ i, μ i (s i) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have h2 : c⁻¹ * ν A ≤ Measure.pi μ A := by
    have := hle A
    rw [Measure.pi, toMeasure_apply _ _ hA]
    exact this
  calc ν A = c * (c⁻¹ * ν A) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
    _ ≤ c * Measure.pi μ A := by gcongr

namespace FactorScheme

open OrbitGraph

variable (Sc : FactorScheme)

theorem measurable_sel_derT (g : Bool) (y : Torus) :
    Measurable fun ω => ((Sc.pair ω).sel g).derT y := by
  induction y using QuotientAddGroup.induction_on with
  | H x => exact Sc.measurable_derT g x

/-- The tuple of frames `D_{y_i} h_b` over the edges `p = (b, i)` of `σ`. -/
def edgeFrames {V : Type*} [Fintype V] [DecidableEq V] (σ : Bool → V → Option V)
    (ω : ParamSpace) (y : V → Torus) : edgeSet σ → RowFrame :=
  fun p => frameOf (((Sc.pair ω).sel (p : Bool × V).1).derT (y (p : Bool × V).2))

theorem measurable_edgeFrames {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) (y : V → Torus) : Measurable fun ω => Sc.edgeFrames σ ω y :=
  measurable_pi_iff.2 fun _ => continuous_frameOf.measurable.comp (Sc.measurable_sel_derT _ _)

/-- **(eq:gridjets) for a general Borel set of frame tuples**, one grid tuple and one disk
list (L590–598). As `gridjets_fixed`, with the product test `∏_p Z p` replaced by any
measurable `A ⊆ RowFrame^E`, and `H^{⊗e}(A)` in place of `∏ H(Z p)`. -/
theorem gridjets_fixed_pi :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {V : Type*} [Fintype V]
      [DecidableEq V] (σ : Bool → V → Option V) (l : ℕ) {τ : ℝ}, 0 ≤ τ →
      ((2 : ℝ)⁻¹ ^ l ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l ∧
        ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ ∧ ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ d₀ ∧
        5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ τ / Sc.L) →
      ∀ y : V → Torus, (∀ i j, i ≠ j → τ < dist (y i) (y j)) →
      ∀ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
      (∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q) →
      ∀ {r : ℝ}, 0 < r → 2 * r < 1 →
      ∀ A : Set (edgeSet σ → RowFrame), MeasurableSet A →
      paramLaw {ω | (∀ p : edgeSet σ,
          dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
            (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre) ≤ (2 : ℝ)⁻¹ ^ l ∧
          dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
            (y (edgeTgt σ p)) ≤ r) ∧ Sc.edgeFrames σ ω y ∈ A} ≤
        (((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          ENNReal.ofReal ((2 * r) ^ 2)) ^ (edgeSet σ).card *
          Measure.pi (fun _ : edgeSet σ => frameHaar) A := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := gridjets_fixed
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc V _ _ σ l τ hτ hs y hsep c hc r hr hr1 A hA => ?_⟩
  set G : Set ParamSpace := {ω | ∀ p : edgeSet σ,
    dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
      (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre) ≤ (2 : ℝ)⁻¹ ^ l ∧
    dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
      (y (edgeTgt σ p)) ≤ r}
  set Ψ : ParamSpace → edgeSet σ → RowFrame := fun ω => Sc.edgeFrames σ ω y
  have hΨ : Measurable Ψ := Sc.measurable_edgeFrames σ y
  set κ : ℝ≥0∞ := ((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
    ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ * ENNReal.ofReal ((2 * r) ^ 2)
  have hpos : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
  have ha : 0 < ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) := mul_pos Sc.hε (Real.rpow_pos_of_pos hpos _)
  have hd : 0 < ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) := div_pos ha hpos
  have hκ0 : κ ≠ 0 := by
    simp only [κ, ne_eq, mul_eq_zero, not_or, ENNReal.ofReal_eq_zero, not_le]
    refine ⟨⟨⟨by simp, by positivity⟩, by positivity⟩, by positivity⟩
  have hκt : κ ≠ ⊤ := by simp only [κ]; finiteness
  set ν : Measure (edgeSet σ → RowFrame) := (paramLaw.restrict G).map Ψ
  have hν : ∀ B, MeasurableSet B → ν B = paramLaw (Ψ ⁻¹' B ∩ G) := fun B hB => by
    rw [Measure.map_apply hΨ hB, Measure.restrict_apply (hΨ hB)]
  have hset : {ω | (∀ p : edgeSet σ,
      dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
        (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre) ≤ (2 : ℝ)⁻¹ ^ l ∧
      dist (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
        (y (edgeTgt σ p)) ≤ r) ∧ Sc.edgeFrames σ ω y ∈ A} = Ψ ⁻¹' A ∩ G := by
    ext ω; exact and_comm
  rw [hset, ← hν A hA]
  refine le_const_mul_pi_of_rect (fun _ => frameHaar) ν (pow_ne_zero _ hκ0)
    (ENNReal.pow_ne_top hκt) (fun S hSm => ?_) hA
  rw [hν _ (MeasurableSet.univ_pi hSm)]
  refine (measure_mono fun ω hω => ?_).trans
    ((H Sc σ l hτ hs y hsep c hc hr.le hr1 S hSm).trans ?_)
  · exact fun p => ⟨(hω.2 p).1, (hω.2 p).2, hω.1 p (mem_univ _)⟩
  · rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p _ => ?_
    calc (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          (ENNReal.ofReal ((2 * r) ^ 2) * frameHaar (S p))
        ≤ ((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          (ENNReal.ofReal ((2 * r) ^ 2) * frameHaar (S p)) := by
          gcongr
          exact le_self_add
      _ = κ * frameHaar (S p) := by simp only [κ]; ring

/-- **(eq:gridjets) for a general Borel set of frame tuples, the union over separated grid
tuples and disk lists** (L590–598). -/
theorem gridjets_union_pi :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {V : Type*} [Fintype V]
      [DecidableEq V] (σ : Bool → V → Option V) (l : ℕ) {τ : ℝ}, 0 ≤ τ →
      ((2 : ℝ)⁻¹ ^ l ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l ∧
        ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ ∧ ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ d₀ ∧
        5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ τ / Sc.L) →
      ∀ (n : ℕ) {r : ℝ}, 0 < r → 2 * r < 1 →
      ∀ A : Set (edgeSet σ → RowFrame), MeasurableSet A →
      paramLaw (⋃ k : V → Fin (2 ^ n) × Fin (2 ^ n), ⋃ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
          ⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
            ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r (fun _ => univ) k c ∩
            {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈ A}) ≤
        ((4 : ℝ≥0∞) ^ n) ^ Fintype.card V * ((4 : ℝ≥0∞) ^ l) ^ (edgeSet σ).card *
        ((((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
          ENNReal.ofReal ((2 * r) ^ 2)) ^ (edgeSet σ).card *
          Measure.pi (fun _ : edgeSet σ => frameHaar) A) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := gridjets_fixed_pi
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc V _ _ σ l τ hτ hs n r hr hr1 A hA => ?_⟩
  set B := (((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
    ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
    ENNReal.ofReal ((2 * r) ^ 2)) ^ (edgeSet σ).card *
    Measure.pi (fun _ : edgeSet σ => frameHaar) A
  have hone : ∀ (k : V → Fin (2 ^ n) × Fin (2 ^ n)) (c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l)),
      paramLaw (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
        ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
        Sc.gridEvent σ n l r (fun _ => univ) k c ∩
          {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈ A}) ≤ B := by
    intro k c
    by_cases h : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
        ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q
    · rw [show (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r (fun _ => univ) k c ∩
            {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈ A}) =
          Sc.gridEvent σ n l r (fun _ => univ) k c ∩
            {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈ A} from iSup_pos h]
      refine (measure_mono fun ω hω => ?_).trans
        (H Sc σ l hτ hs (fun i => gridPoint n (k i)) h.1 c h.2 hr hr1 A hA)
      exact ⟨fun p => ⟨(hω.1 p).1, (hω.1 p).2.1⟩, hω.2⟩
    · rw [show (⋃ (_ : (∀ i j, i ≠ j → τ < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
          Sc.gridEvent σ n l r (fun _ => univ) k c ∩
            {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈ A}) = ∅ from iSup_neg h,
        measure_empty]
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

/-! ### Rounding an exact solution, with its frames (L610–612) -/

/-- An exact `ζ`-separated solution of `σ` whose exact edge frames lie in `R`. -/
def ExactSolIn {V : Type*} [Fintype V] [DecidableEq V] (σ : Bool → V → Option V) (ζ : ℝ)
    (R : Set (edgeSet σ → RowFrame)) (ω : ParamSpace) : Prop :=
  ∃ x : V → Torus, (∀ i j, i ≠ j → ζ ≤ dist (x i) (x j)) ∧
    (∀ b i j, σ b i = some j → ((Sc.pair ω).sel b).torusMap (x i) = x j) ∧
    Sc.edgeFrames σ ω x ∈ R

theorem norm_planeOp_apply_single_le (X : PlaneOp) (j k : Fin 2) :
    |X (Pi.single j 1) k| ≤ ‖X‖ :=
  calc |X (Pi.single j 1) k| = ‖X (Pi.single j 1) k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖X (Pi.single j 1)‖ := norm_le_pi_norm _ k
    _ ≤ ‖X‖ * ‖(Pi.single j (1 : ℝ) : R2)‖ := X.le_opNorm _
    _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_one_le j) (norm_nonneg _)
    _ = ‖X‖ := mul_one _

/-- Frames depend `1`-Lipschitz on the operator. -/
theorem dist_frameOf_le (X Y : PlaneOp) : dist (frameOf X) (frameOf Y) ≤ ‖X - Y‖ := by
  rw [frameOf_apply, frameOf_apply, Prod.dist_eq, max_le_iff]
  constructor <;>
  · refine (dist_pi_le_iff (norm_nonneg _)).2 fun j => ?_
    rw [Real.dist_eq]
    exact norm_planeOp_apply_single_le (X - Y) j _

/-- **Rounding with frames** (L580–590, L610–612). An exact `ζ`-separated solution with exact
frames in `R` rounds as in `exactSol_subset_gridUnion`, and the rounded frames lie within
`L · 2^{-n}` of the exact ones (`deriv_lip`) and in `M = boundedFrames L`. -/
theorem exactSolIn_subset_gridUnion {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (l n : ℕ) (hu : 4 * (2 : ℝ)⁻¹ ^ n < ζ)
    (hl : 2 * (2 : ℝ)⁻¹ ^ l < ζ / 2 / Sc.L) (R : Set (edgeSet σ → RowFrame)) :
    {ω | Sc.ExactSolIn σ ζ R ω} ⊆
      ⋃ k : V → Fin (2 ^ n) × Fin (2 ^ n), ⋃ c : edgeSet σ → Fin (2 ^ l) × Fin (2 ^ l),
        ⋃ (_ : (∀ i j, i ≠ j → ζ / 2 < dist (gridPoint n (k i)) (gridPoint n (k j))) ∧
          ∀ p q : edgeSet σ, (p : Bool × V).1 = (q : Bool × V).1 → c p = c q → p = q),
        Sc.gridEvent σ n l ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n) (fun _ => univ) k c ∩
          {ω | Sc.edgeFrames σ ω (fun i => gridPoint n (k i)) ∈
            cthickening (Sc.L * (2 : ℝ)⁻¹ ^ n) R ∩
              Set.pi univ (fun _ => boundedFrames Sc.L)} := by
  rintro ω ⟨x, hsep, heq, hR⟩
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
  have hL : 0 ≤ Sc.L := by linarith [Sc.hL]
  refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨⟨hsepy, ?_⟩, ?_, ?_⟩⟩⟩
  · intro p q hpq hcpq
    by_contra hne
    have hi : (p : Bool × V).2 ≠ (q : Bool × V).2 := fun h => hne (Subtype.ext (Prod.ext hpq h))
    have hd := Sc.dist_chi_gt_of_private ω (p : Bool × V).1 _ _ (hsepy _ _ hi)
    have h1 := hc p
    have h2 := hc q
    have e : FactorIndex.mk (q : Bool × V).1 l (c q) =
        FactorIndex.mk (p : Bool × V).1 l (c p) := by
      rw [hpq, hcpq]
    rw [e] at h2
    rw [← hpq] at h2
    have h3 := dist_triangle_right
      (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (p : Bool × V).2))
      (((Sc.pair ω).sel (p : Bool × V).1).torusMap (y (q : Bool × V).2))
      (tproj (FactorIndex.mk (p : Bool × V).1 l (c p)).centre)
    have e1 : ∀ z, Sc.chiS ω ((p : Bool × V).1, true) z =
        ((Sc.pair ω).sel (p : Bool × V).1).torusMap z := fun z => rfl
    rw [e1, e1] at hd
    simp only [FactorIndex.size] at h1 h2
    linarith
  · intro p
    refine ⟨hc p, ?_, mem_univ _⟩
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
    have : Sc.L * dist (y i) (x i) ≤ Sc.L * u := mul_le_mul_of_nonneg_left h4 hL
    show _ ≤ (Sc.L + 1) * u
    linarith
  · refine ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ hR ?_,
      fun p _ => frameOf_mem_boundedFrames (Sc.bound ω _ _).1⟩
    refine (dist_pi_le_iff (by positivity)).2 fun p => ?_
    refine (dist_frameOf_le _ _).trans ((Sc.deriv_lip ω _ _ _).trans ?_)
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left (hk _) hL

/-- **No exact solution with frames in a closed null set, for `e ≥ v`** (L610–613). For a fixed
pattern graph `σ` with `v ≤ e`, a separation `ζ > 0` and a closed set `R` of frame tuples with
`H^{⊗e}(R) = 0`, the parameters for which the pair has an exact `ζ`-separated solution with
exact frames in `R` form a `paramLaw`-null set. The rounded frames lie in the
`L 2^{-n}`-thickening of `R` intersected with `M^e`, whose measure tends to `H^{⊗e}(R ∩ M^e) = 0`;
for `e ≥ v` the grid factor `u^{2e−2v}` stays bounded. -/
theorem paramLaw_exactSolIn_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (hζ : 0 < ζ)
    (hev : Fintype.card V ≤ (edgeSet σ).card) {R : Set (edgeSet σ → RowFrame)}
    (hR : IsClosed R) (hR0 : Measure.pi (fun _ : edgeSet σ => frameHaar) R = 0) :
    paramLaw {ω | Sc.ExactSolIn σ ζ R ω} = 0 := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := gridjets_union_pi
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := Sc.exists_graph_scale hζ hd₀ hρ₀
  have hL : 0 < Sc.L := by linarith [Sc.hL]
  set μ := Measure.pi (fun _ : edgeSet σ => frameHaar)
  set Bn : ℕ → Set (edgeSet σ → RowFrame) := fun n =>
    cthickening (Sc.L * (2 : ℝ)⁻¹ ^ n) R ∩ Set.pi univ (fun _ => boundedFrames Sc.L)
  have hBm : ∀ n, MeasurableSet (Bn n) := fun n =>
    isClosed_cthickening.measurableSet.inter
      (MeasurableSet.univ_pi fun _ => measurableSet_boundedFrames _)
  set X : ℝ≥0∞ := ((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
    ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
    ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2)
  set K : ℝ≥0∞ := ((4 : ℝ≥0∞) ^ l) ^ (edgeSet σ).card * X ^ (edgeSet σ).card
  have hKtop : K ≠ ⊤ := by
    simp only [K, X]
    finiteness
  have hbound : ∀ n : ℕ, 4 * (2 : ℝ)⁻¹ ^ n < ζ → 2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n) < 1 →
      paramLaw {ω | Sc.ExactSolIn σ ζ R ω} ≤ K * μ (Bn n) := by
    intro n hn1 hn2
    set q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n
    have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hr0 : 0 < (Sc.L + 1) * (2 : ℝ)⁻¹ ^ n := by positivity
    have hsub := Sc.exactSolIn_subset_gridUnion σ l n hn1 h6 R
    have hU := H Sc σ l (τ := ζ / 2) (by positivity) ⟨h1, h2, h3, h4, h5⟩ n hr0 hn2 (Bn n)
      (hBm n)
    have hofr : ENNReal.ofReal ((2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2) =
        ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) * q ^ 2 := by
      rw [show (2 * ((Sc.L + 1) * (2 : ℝ)⁻¹ ^ n)) ^ 2 =
          (2 * (Sc.L + 1)) ^ 2 * ((2 : ℝ)⁻¹ ^ n) ^ 2 by ring,
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity) 2,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) n,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h4q : (4 : ℝ≥0∞) ^ n * q ^ 2 = 1 := by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul, ← mul_pow,
        ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_pow]
    have hpow : ((4 : ℝ≥0∞) ^ n) ^ Fintype.card V * (q ^ 2) ^ (edgeSet σ).card ≤ 1 := by
      obtain ⟨k, hk⟩ : ∃ k, (edgeSet σ).card = Fintype.card V + k :=
        ⟨(edgeSet σ).card - Fintype.card V, by omega⟩
      rw [hk, pow_add, ← mul_assoc, ← mul_pow, h4q, one_pow, one_mul]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hq1)
    refine (measure_mono hsub).trans (hU.trans ?_)
    have hbase : ((C : ℝ≥0∞) + 1) * ENNReal.ofReal (ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹ *
        ENNReal.ofReal (ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 3)⁻¹ *
        (ENNReal.ofReal ((2 * (Sc.L + 1)) ^ 2) * q ^ 2) = X * q ^ 2 := by
      simp only [X]; ring
    rw [hofr, show (Measure.pi fun _ : edgeSet σ => frameHaar) = μ from rfl, hbase, mul_pow]
    calc _ = K * μ (Bn n) * (((4 : ℝ≥0∞) ^ n) ^ Fintype.card V * (q ^ 2) ^ (edgeSet σ).card) := by
          simp only [K, X]; ring
      _ ≤ K * μ (Bn n) * 1 := by gcongr
      _ = K * μ (Bn n) := mul_one _
  have hanti : Antitone Bn := fun n m hnm =>
    Set.inter_subset_inter_left _ (cthickening_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm) hL.le) R)
  have hfin : μ (Bn 0) ≠ ⊤ := by
    have hM : μ (Set.pi univ fun _ => boundedFrames Sc.L) ≤
        ∏ _p : edgeSet σ, frameHaar (boundedFrames Sc.L) := by
      simp only [μ]
      rw [Measure.pi, toMeasure_apply _ _
        (MeasurableSet.univ_pi fun _ => measurableSet_boundedFrames _)]
      exact OuterMeasure.pi_pi_le _ _
    refine ne_top_of_le_ne_top (ne_top_of_le_ne_top ?_ hM) (measure_mono Set.inter_subset_right)
    exact (ENNReal.prod_lt_top fun p _ =>
      (frameHaar_boundedFrames_le hL).trans_lt ENNReal.ofReal_lt_top).ne
  have hinter : ⋂ n, Bn n ⊆ R := by
    intro D hD
    rw [← hR.closure_eq, closure_eq_iInter_cthickening]
    refine Set.mem_iInter₂.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Sc.L * (2 : ℝ)⁻¹ ^ n < δ := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul Sc.L
      rw [mul_zero] at this
      exact (this.eventually (gt_mem_nhds hδ)).exists
    exact cthickening_mono hn.le R (Set.mem_iInter.1 hD n).1
  have hT : Tendsto (fun n => K * μ (Bn n)) atTop (𝓝 (K * 0)) := by
    have h0 : μ (⋂ n, Bn n) = 0 := measure_mono_null hinter hR0
    have := tendsto_measure_iInter_atTop (fun n => (hBm n).nullMeasurableSet) hanti ⟨0, hfin⟩
    rw [h0] at this
    exact ENNReal.Tendsto.const_mul this (Or.inr hKtop)
  rw [mul_zero] at hT
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < min (ζ / 4) (1 / (2 * (Sc.L + 1))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  refine le_antisymm (ge_of_tendsto hT (hsmall.mono fun n hn => hbound n ?_ ?_)) zero_le
  · have := hn.trans_le (min_le_left _ _)
    linarith
  · have := hn.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith

/-- **Almost surely, no exact solution with frames in a closed null set** (`e ≥ v`). -/
theorem ae_not_exactSolIn {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Bool → V → Option V) {ζ : ℝ} (hζ : 0 < ζ)
    (hev : Fintype.card V ≤ (edgeSet σ).card) {R : Set (edgeSet σ → RowFrame)}
    (hR : IsClosed R) (hR0 : Measure.pi (fun _ : edgeSet σ => frameHaar) R = 0) :
    ∀ᵐ ω ∂paramLaw, ¬ Sc.ExactSolIn σ ζ R ω :=
  measure_eq_zero_iff_ae_notMem.1 (Sc.paramLaw_exactSolIn_eq_zero σ hζ hev hR hR0)

end FactorScheme

/-! ### The closed resonance set of a cycle (L604–609) -/

/-- The matrix of one use of an edge with frame `D`: `frameMat D` forward, and
`det • adj (frameMat D)` backward (the inverse when `|det D| = 1`, and continuous everywhere). -/
def useMat (D : RowFrame) (s : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s then frameMat D else (frameMat D).det • (frameMat D).adjugate

/-- The product `C` along a cycle `cyc` of (edge, sign) uses, head on the left (head = last
applied, as for `stepProd`). -/
def cycleMat {E : Type*} (cyc : List (E × Bool)) (D : E → RowFrame) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (cyc.map fun ps => useMat (D ps.1) ps.2).prod

/-- The resonance set `{D | det(C^b − 1) = 0}` of a cycle. -/
def resCycle {E : Type*} (cyc : List (E × Bool)) (b : ℕ) : Set (E → RowFrame) :=
  {D | ((cycleMat cyc D) ^ b - 1).det = 0}

theorem continuous_useMat (s : Bool) : Continuous fun D : RowFrame => useMat D s := by
  cases s
  · exact (continuous_frameMat.matrix_det).smul continuous_frameMat.matrix_adjugate
  · exact continuous_frameMat

theorem continuous_cycleMat {E : Type*} (cyc : List (E × Bool)) :
    Continuous (cycleMat cyc) := by
  induction cyc with
  | nil => exact continuous_const
  | cons ps cyc ih =>
    have : cycleMat (ps :: cyc) = fun D => useMat (D ps.1) ps.2 * cycleMat cyc D := by
      funext D; simp [cycleMat]
    rw [this]
    exact ((continuous_useMat ps.2).comp (continuous_apply ps.1)).mul ih

theorem isClosed_resCycle {E : Type*} (cyc : List (E × Bool)) (b : ℕ) :
    IsClosed (resCycle cyc b) :=
  isClosed_eq ((((continuous_cycleMat cyc).pow b).sub continuous_const).matrix_det)
    continuous_const

end TorusEoA

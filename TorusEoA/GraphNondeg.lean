import TorusEoA.GraphResonance
import TorusEoA.FixFinite

/-!
# Nondegenerate fixed points (`lem:graph`, L601–615)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:graph`, L565–622.

## Main results

* `instance : SigmaFinite frameHaar`: `frameHaar` is σ-finite (the sets
  `boundedFrames (N+1)` have finite measure and exhaust `RowFrame`).
* `invU`, `invU_mul`, `mul_invU`, `abs_det_invU`, `det_pow_sub_one_of_inv`,
  `frameHaar_useMat_res`: the one-coordinate slice of a cycle resonance is `frameHaar`-null.
* `cycleMat_cons`, `cycleMat_congr`, `abs_det_cycleMat`, `pi_resCycle_null`: **the resonance set
  of a cycle with distinct edges is `H^{⊗e}`-null** (L604–609), by Fubini in the first edge.
* `FactorScheme.ae_no_resonant_exactSol`: almost surely, simultaneously for all pattern graphs on
  `Fin v`, separations `1/(m+1)`, cycles and powers, no exact solution with `e > v` and no
  resonant exact solution with `e ≥ v`.
* `FactorScheme.DegenerateBridge`, `FactorScheme.graph_ae_of_bridge`: `lem:graph` (fixed points
  nondegenerate and finite, no finite joint orbit) almost surely, **given** the deterministic
  bridge from a degenerate fixed point to such a solution.

## Not yet formalized

* `DegenerateBridge` itself (the deterministic part, L593–603).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-! ### `frameHaar` is σ-finite -/

theorem mem_boundedFrames_of_norm_le {D : RowFrame} {L : ℝ} (h : ‖D‖ ≤ L) :
    D ∈ boundedFrames L := by
  have h1 : ∀ j, |D.1 j| ≤ L := fun j =>
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm D.1 j)).trans ((norm_fst_le D).trans h)
  have h2 : ∀ j, |D.2 j| ≤ L := fun j =>
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm D.2 j)).trans ((norm_snd_le D).trans h)
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ⟨fun j => ?_, fun j => ?_⟩⟩ <;>
    simp only [Pi.add_apply] <;>
    · have := abs_le.1 (h1 j)
      have := abs_le.1 (h2 j)
      linarith

instance : SigmaFinite frameHaar := by
  refine ⟨⟨{ set := fun N : ℕ => boundedFrames ((N : ℝ) + 1),
              set_mem := fun _ => trivial,
              finite := fun N => (frameHaar_boundedFrames_le (by positivity)).trans_lt
                ENNReal.ofReal_lt_top,
              spanning := ?_ }⟩⟩
  refine Set.eq_univ_of_forall fun D => Set.mem_iUnion.2 ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ‖D‖
  exact ⟨N, mem_boundedFrames_of_norm_le (by linarith)⟩

/-! ### Inverses of unimodular `2 × 2` matrices -/

/-- `det A • adj A`, the inverse of `A` when `|det A| = 1`. -/
def invU (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := A.det • A.adjugate

theorem det_sq_of_abs {A : Matrix (Fin 2) (Fin 2) ℝ} (h : |A.det| = 1) : A.det * A.det = 1 := by
  rcases abs_eq (zero_le_one) |>.1 h with h' | h' <;> rw [h'] <;> norm_num

theorem invU_mul {A : Matrix (Fin 2) (Fin 2) ℝ} (h : |A.det| = 1) : invU A * A = 1 := by
  rw [invU, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, det_sq_of_abs h, one_smul]

theorem mul_invU {A : Matrix (Fin 2) (Fin 2) ℝ} (h : |A.det| = 1) : A * invU A = 1 := by
  rw [invU, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, det_sq_of_abs h, one_smul]

theorem abs_det_invU {A : Matrix (Fin 2) (Fin 2) ℝ} (h : |A.det| = 1) : |(invU A).det| = 1 := by
  rw [invU, Matrix.det_smul, Matrix.det_adjugate, Fintype.card_fin, abs_mul, abs_pow, abs_pow, h]
  norm_num

theorem abs_det_useMat {D : RowFrame} (h : |(frameMat D).det| = 1) (s : Bool) :
    |(useMat D s).det| = 1 := by
  cases s
  · exact abs_det_invU h
  · exact h

/-- If `XY = YX = 1`, then `det(X^b − 1) = 0` implies `det(Y^b − 1) = 0`. -/
theorem det_pow_sub_one_of_inv {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hXY : X * Y = 1)
    (hYX : Y * X = 1) (b : ℕ) (h : (X ^ b - 1).det = 0) : (Y ^ b - 1).det = 0 := by
  have hc : Commute X Y := hXY.trans hYX.symm
  have hb : X ^ b * Y ^ b = 1 := by rw [← hc.mul_pow, hXY, one_pow]
  have e : X ^ b - 1 = X ^ b * -(Y ^ b - 1) := by
    rw [mul_neg, mul_sub, hb, mul_one]; abel
  have hdX : (X ^ b).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hb
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [e, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hdX
  · simpa using h

/-- **The slice of a cycle resonance in one coordinate is null.** -/
theorem frameHaar_useMat_res (s : Bool) {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : |Q.det| = 1)
    {b : ℕ} (hb : 1 ≤ b) :
    frameHaar {D | |(frameMat D).det| = 1 ∧ (((useMat D s) * Q) ^ b - 1).det = 0} = 0 := by
  cases s
  · refine measure_mono_null (fun D hD => ?_)
      (frameHaar_resonance b hb (invU Q) 1 (abs_det_invU hQ) (by simp))
    obtain ⟨h1, h2⟩ := hD
    simp only [Set.mem_ofPred_eq, mul_one]
    refine det_pow_sub_one_of_inv (X := useMat D false * Q) ?_ ?_ b h2
    · show invU (frameMat D) * Q * (invU Q * frameMat D) = 1
      rw [mul_assoc, ← mul_assoc Q, mul_invU hQ, one_mul, invU_mul h1]
    · show invU Q * frameMat D * (invU (frameMat D) * Q) = 1
      rw [mul_assoc, ← mul_assoc (frameMat D), mul_invU h1, one_mul, invU_mul hQ]
  · refine measure_mono_null (fun D hD => ?_)
      (frameHaar_resonance b hb 1 Q (by simp) hQ)
    simp only [Set.mem_ofPred_eq, one_mul]
    exact hD.2

/-! ### The resonance set of a cycle is null (L604–609) -/

theorem cycleMat_cons {E : Type*} (ps : E × Bool) (cyc : List (E × Bool)) (D : E → RowFrame) :
    cycleMat (ps :: cyc) D = useMat (D ps.1) ps.2 * cycleMat cyc D := by
  simp [cycleMat]

theorem cycleMat_congr {E : Type*} (cyc : List (E × Bool)) {D D' : E → RowFrame}
    (h : ∀ ps ∈ cyc, D ps.1 = D' ps.1) : cycleMat cyc D = cycleMat cyc D' := by
  induction cyc with
  | nil => simp [cycleMat]
  | cons ps cyc ih =>
    rw [cycleMat_cons, cycleMat_cons, h ps List.mem_cons_self,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem abs_det_cycleMat {E : Type*} (cyc : List (E × Bool)) {D : E → RowFrame}
    (h : ∀ p, |(frameMat (D p)).det| = 1) : |(cycleMat cyc D).det| = 1 := by
  induction cyc with
  | nil => simp [cycleMat]
  | cons ps cyc ih =>
    rw [cycleMat_cons, Matrix.det_mul, abs_mul, abs_det_useMat (h _), ih, one_mul]

/-- **The resonance set of a cycle with distinct edges is null** (L604–609): Fubini in the
coordinate of the first edge, `frameHaar_resonance`, and `frameHaar_badDet` for the frames
with `|det| ≠ 1`. -/
theorem pi_resCycle_null {E : Type*} [Fintype E] [DecidableEq E] (cyc : List (E × Bool))
    (hne : cyc ≠ []) (hnd : (cyc.map Prod.fst).Nodup) {b : ℕ} (hb : 1 ≤ b) :
    Measure.pi (fun _ : E => frameHaar) (resCycle cyc b) = 0 := by
  obtain ⟨⟨p₁, s₁⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hp₁ : ∀ q ∈ rest, q.1 ≠ p₁ := by
    intro q hq h
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_map.2 ⟨q, hq, h⟩)
  set G : Set (E → RowFrame) := {D | ∀ p, |(frameMat (D p)).det| = 1}
  have hGc : Measure.pi (fun _ : E => frameHaar) Gᶜ = 0 := by
    have : Gᶜ ⊆ ⋃ p, Function.eval p ⁻¹' badDet := by
      intro D hD
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hD
      obtain ⟨p, hp⟩ := hD
      refine Set.mem_iUnion.2 ⟨p, ?_⟩
      show rowCross (D p).1 (D p).2 ≠ 1 ∧ rowCross (D p).1 (D p).2 ≠ -1
      rw [← det_frameMat]
      constructor <;> intro h <;> exact hp (by rw [h]; norm_num)
    exact measure_mono_null this
      (measure_iUnion_null fun p => Measure.pi_eval_preimage_null _ frameHaar_badDet)
  have hGm : MeasurableSet G := by
    have : G = ⋂ p, (fun D : E → RowFrame => |(frameMat (D p)).det|) ⁻¹' {1} := by
      ext D; simp [G]
    rw [this]
    exact MeasurableSet.iInter fun p =>
      ((continuous_frameMat.matrix_det.abs.comp (continuous_apply p)).measurable)
        (measurableSet_singleton 1)
  set N := resCycle ((p₁, s₁) :: rest) b ∩ G
  have hNm : MeasurableSet N := (isClosed_resCycle _ _).measurableSet.inter hGm
  have hN : Measure.pi (fun _ : E => frameHaar) N = 0 := by
    set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => RowFrame) (fun i => i = p₁)
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : E => frameHaar)
      (fun i => i = p₁)
    have hT : MeasurableSet (e.symm ⁻¹' N) := e.symm.measurable hNm
    rw [← hmp.symm.measure_preimage hNm.nullMeasurableSet, Measure.prod_apply_symm hT]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    by_cases hex : ∃ x, (x, y) ∈ e.symm ⁻¹' N
    · obtain ⟨x₀, hx₀⟩ := hex
      have hsymm : ∀ x j, e.symm (x, y) j = if h : j = p₁ then x ⟨j, h⟩ else y ⟨j, h⟩ := by
        intro x j
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      set Q := cycleMat rest (e.symm (x₀, y))
      have hQ : |Q.det| = 1 := abs_det_cycleMat rest hx₀.2
      have hQx : ∀ x, cycleMat rest (e.symm (x, y)) = Q := fun x =>
        cycleMat_congr rest fun q hq => by
          rw [hsymm, hsymm]
          simp [hp₁ q hq]
      set S : Set RowFrame :=
        {D | |(frameMat D).det| = 1 ∧ (((useMat D s₁) * Q) ^ b - 1).det = 0}
      have hsub : (fun x => (x, y)) ⁻¹' (e.symm ⁻¹' N) ⊆
          Function.eval (⟨p₁, rfl⟩ : {i // i = p₁}) ⁻¹' S := by
        intro x hx
        have h1 : e.symm (x, y) p₁ = x ⟨p₁, rfl⟩ := by rw [hsymm]; simp
        obtain ⟨hres, hgood⟩ := hx
        have hres' : ((cycleMat ((p₁, s₁) :: rest) (e.symm (x, y))) ^ b - 1).det = 0 := hres
        rw [cycleMat_cons, hQx, h1] at hres'
        have hg := hgood p₁
        rw [h1] at hg
        exact ⟨hg, hres'⟩
      refine measure_mono_null hsub ?_
      let _ : Fintype {i // i = p₁} := Subtype.fintype _
      exact Measure.pi_eval_preimage_null _ (frameHaar_useMat_res s₁ hQ hb)
    · exact measure_mono_null (fun x hx => absurd ⟨x, hx⟩ hex) measure_empty
  refine measure_mono_null (fun D hD => ?_) (measure_union_null hN hGc)
  by_cases hG : D ∈ G
  · exact Or.inl ⟨hD, hG⟩
  · exact Or.inr hG

namespace FactorScheme

open OrbitGraph

variable (Sc : FactorScheme)

/-- **Almost surely, no exact solution of a graph with `e > v`, and no resonant exact solution
of a graph with `e ≥ v`** (L599–613), simultaneously for all pattern graphs on `Fin v`, all
separations `1/(m+1)`, all cycles of distinct edges and all powers `b ≥ 1`. -/
theorem ae_no_resonant_exactSol :
    ∀ᵐ ω ∂paramLaw, ∀ (v : ℕ) (σ : Bool → Fin v → Option (Fin v)) (m : ℕ),
      (Fintype.card (Fin v) < (edgeSet σ).card → ¬ Sc.ExactSol σ (1 / ((m : ℝ) + 1)) ω) ∧
      ∀ (cyc : List (edgeSet σ × Bool)) (b : ℕ), Fintype.card (Fin v) ≤ (edgeSet σ).card →
        cyc ≠ [] → (cyc.map Prod.fst).Nodup → 1 ≤ b →
        ¬ Sc.ExactSolIn σ (1 / ((m : ℝ) + 1)) (resCycle cyc b) ω := by
  refine ae_all_iff.2 fun v => ae_all_iff.2 fun σ => ae_all_iff.2 fun m => ?_
  refine Filter.Eventually.and ?_ (ae_all_iff.2 fun cyc => ae_all_iff.2 fun b => ?_)
  · by_cases h : Fintype.card (Fin v) < (edgeSet σ).card
    · exact (Sc.ae_not_exactSol σ (by positivity) h).mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  · by_cases h : Fintype.card (Fin v) ≤ (edgeSet σ).card ∧ cyc ≠ [] ∧
        (cyc.map Prod.fst).Nodup ∧ 1 ≤ b
    · exact (Sc.ae_not_exactSolIn σ (by positivity) h.1 (isClosed_resCycle cyc b)
        (pi_resCycle_null cyc h.2.1 h.2.2.1 h.2.2.2)).mono fun ω hω _ _ _ _ => hω
    · exact Filter.Eventually.of_forall fun ω h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h

/-- **The deterministic bridge of `lem:graph`** (L593–603), as a hypothesis: a degenerate fixed
point of a nonempty reduced word yields either an exact `1/(m+1)`-separated solution of a
pattern graph on `Fin v` with `e > v`, or one with `e ≥ v` whose exact frames lie in the
resonance set of a cycle of distinct edges, for some power `b ≥ 1`. -/
def DegenerateBridge : Prop :=
  ∀ ω (w : List (Bool × Bool)) (x : Torus), w ≠ [] → IsReducedWord w →
    (Sc.pair ω).wordLoc w x = x →
    ¬ Function.Injective (((Sc.pair ω).signedCM w.reverse).derT x -
      ContinuousLinearMap.id ℝ R2) →
    ∃ (v : ℕ) (σ : Bool → Fin v → Option (Fin v)) (m : ℕ),
      (Fintype.card (Fin v) < (edgeSet σ).card ∧ Sc.ExactSol σ (1 / ((m : ℝ) + 1)) ω) ∨
      ∃ (cyc : List (edgeSet σ × Bool)) (b : ℕ), Fintype.card (Fin v) ≤ (edgeSet σ).card ∧
        cyc ≠ [] ∧ (cyc.map Prod.fst).Nodup ∧ 1 ≤ b ∧
        Sc.ExactSolIn σ (1 / ((m : ℝ) + 1)) (resCycle cyc b) ω

/-- **`lem:graph`, first two claims, given the deterministic bridge.** -/
theorem graph_ae_of_bridge (hB : Sc.DegenerateBridge) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).FixNondegenerate ∧ ¬ (Sc.pair ω).HasFiniteJointOrbit := by
  filter_upwards [Sc.ae_no_resonant_exactSol, Sc.ae_not_hasFiniteJointOrbit] with ω hω hfo
  refine ⟨(Sc.pair ω).fixNondegenerate_of_injective fun w hw hred x hx => ?_, hfo⟩
  by_contra hinj
  obtain ⟨v, σ, m, h | ⟨cyc, b, hc, hne, hnd, hb, hsol⟩⟩ := hB ω w x hw hred hx hinj
  · exact (hω v σ m).1 h.1 h.2
  · exact (hω v σ m).2 cyc b hc hne hnd hb hsol

end FactorScheme

end TorusEoA

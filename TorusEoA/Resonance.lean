import TorusEoA.FrameDensity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Ruling out resonances (`lem:graph`, L604–609)

* `frameHaar_trace_eq`: every trace level `{tr D = c}` is `frameHaar`-null. In the row chart
  `frameChart σ (r, s)` the trace is `r₀ + σ r₀/|r|² + s r₁`, affine in `s` with slope `r₁ ≠ 0`
  for a.e. `r`; Fubini.
* `frameHaar_resonance`: for `b ≥ 1` and `|det P| = |det Q| = 1`, the frames `D` with
  `det((P D Q)^b − I) = 0` form a `frameHaar`-null set. By left/right invariance it suffices to
  take `P = Q = I`. For `det X = σ = ±1`, Cayley–Hamilton gives `tr (X^b) = τ_b(tr X)` with
  `τ₀ = 2`, `τ₁ = t`, `τ_{n+2} = t τ_{n+1} − σ τ_n` (`trPowPoly`), and
  `det (X^b − I) = σ^b − tr (X^b) + 1`. So a resonance forces `tr X` to be a root of
  `resPoly σ b = τ_b − (σ^b + 1)`, which is nonzero for `b ≥ 1` (at `t = 3`, `τ_b(3) ≥ 3`).
  Hence the resonant set lies in a finite union of trace levels, up to the null set of
  frames with `det ≠ ±1`.
-/

noncomputable section
open Set MeasureTheory Filter Function Polynomial
open scoped Topology NNReal ENNReal Matrix

namespace TorusEoA

/-- The matrix of a row frame. -/
def frameMat (D : RowFrame) : Matrix (Fin 2) (Fin 2) ℝ := !![D.1 0, D.1 1; D.2 0, D.2 1]

theorem trace_frameMat (D : RowFrame) : (frameMat D).trace = D.1 0 + D.2 1 := by
  simp [frameMat, Matrix.trace_fin_two]

theorem det_frameMat (D : RowFrame) : (frameMat D).det = rowCross D.1 D.2 := by
  simp [frameMat, Matrix.det_fin_two, rowCross]

theorem frameMat_frameRmul (M : Matrix (Fin 2) (Fin 2) ℝ) (D : RowFrame) :
    frameMat (frameRmul M D) = frameMat D * M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frameMat, frameRmul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

theorem frameMat_frameLmul (A : Matrix (Fin 2) (Fin 2) ℝ) (D : RowFrame) :
    frameMat (frameLmul A D) = A * frameMat D := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frameMat, frameLmul, Fin.sum_univ_two, Matrix.mul_apply]

theorem continuous_frameMat : Continuous frameMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [frameMat] <;> fun_prop

theorem ae_second_ne_zero : ∀ᵐ r ∂(volume : Measure R2), r 1 ≠ 0 := by
  have h : (volume : Measure R2) {r | r 1 = 0} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 0
  exact measure_eq_zero_iff_ae_notMem.mp h |>.mono fun r hr => hr

theorem measurableSet_trace_eq (c : ℝ) : MeasurableSet {D : RowFrame | (frameMat D).trace = c} := by
  simp only [trace_frameMat]
  exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- In each row chart, a trace level is null. -/
theorem frameChart_trace_eq_null (σ c : ℝ) :
    (volume : Measure (R2 × ℝ)) (frameChart σ ⁻¹' {D | (frameMat D).trace = c}) = 0 := by
  have hA := (measurableSet_trace_eq c).preimage (measurable_frameChart σ)
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hA]
  filter_upwards [ae_second_ne_zero] with r hr
  refine Set.Subsingleton.measure_zero ?_ _
  intro s hs s' hs'
  simp only [mem_preimage, mem_ofPred_eq, trace_frameMat, frameChart, rowPerp] at hs hs'
  simp at hs hs'
  have : s * r 1 = s' * r 1 := by linarith
  exact mul_right_cancel₀ hr this

/-- **Trace levels are Haar-null** (L607). -/
theorem frameHaar_trace_eq (c : ℝ) : frameHaar {D | (frameMat D).trace = c} = 0 := by
  rw [frameHaar, FunLike.coe_add, Pi.add_apply, Measure.map_apply (measurable_frameChart 1)
    (measurableSet_trace_eq c), Measure.map_apply (measurable_frameChart (-1))
    (measurableSet_trace_eq c), frameChart_trace_eq_null, frameChart_trace_eq_null, add_zero]


/-! ### Traces of powers of a `2 × 2` matrix -/

/-- The trace of `X ^ n` as a polynomial in `t = tr X`, for `det X = σ`:
`τ₀ = 2`, `τ₁ = t`, `τ_{n+2} = t τ_{n+1} - σ τ_n` (Cayley–Hamilton). -/
def trPowPoly (σ : ℝ) : ℕ → ℝ[X]
  | 0 => 2
  | 1 => X
  | (n + 2) => X * trPowPoly σ (n + 1) - C σ * trPowPoly σ n

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem sq_fin_two_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ^ 2 = X.trace • X - X.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

theorem trace_pow_eq_eval (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ n : ℕ, (X ^ n).trace = (trPowPoly X.det n).eval X.trace
  | 0 => by simp [trPowPoly, Matrix.trace_fin_two]
  | 1 => by simp [trPowPoly]
  | (n + 2) => by
      have h : X ^ (n + 2) = X.trace • X ^ (n + 1) - X.det • X ^ n := by
        rw [pow_add, sq_fin_two_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_one, ← pow_succ]
      rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_pow_eq_eval X (n + 1),
        trace_pow_eq_eval X n]
      simp [trPowPoly]

/-- `det (Z - I) = det Z - tr Z + 1` for `2 × 2` matrices. -/
theorem det_sub_one_fin_two (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    (Z - 1).det = Z.det - Z.trace + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring

/-- At `t = 3` the traces of powers grow: `0 ≤ τ_n ≤ τ_{n+1}` and `3 ≤ τ_{n+1}`. -/
theorem trPowPoly_eval_three {σ : ℝ} (hσ : |σ| = 1) : ∀ n : ℕ,
    0 ≤ (trPowPoly σ n).eval 3 ∧ (trPowPoly σ n).eval 3 ≤ (trPowPoly σ (n + 1)).eval 3 ∧
      3 ≤ (trPowPoly σ (n + 1)).eval 3
  | 0 => by simp [trPowPoly]; norm_num
  | (n + 1) => by
      obtain ⟨h0, h1, h2⟩ := trPowPoly_eval_three hσ n
      have hs : σ ≤ 1 := by have := le_abs_self σ; linarith
      have h3 : (trPowPoly σ (n + 2)).eval 3 =
          3 * (trPowPoly σ (n + 1)).eval 3 - σ * (trPowPoly σ n).eval 3 := by
        simp [trPowPoly]
      have h4 : σ * (trPowPoly σ n).eval 3 ≤ (trPowPoly σ n).eval 3 := by nlinarith
      refine ⟨by linarith, ?_, ?_⟩ <;> rw [h3] <;> linarith

/-- The resonance polynomial: `det (X ^ b - I) = -(this polynomial)(tr X)` when `det X = σ`. -/
def resPoly (σ : ℝ) (b : ℕ) : ℝ[X] := trPowPoly σ b - C (σ ^ b + 1)

theorem resPoly_ne_zero {σ : ℝ} (hσ : |σ| = 1) {b : ℕ} (hb : 1 ≤ b) : resPoly σ b ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 3) h
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have h3 := (trPowPoly_eval_three hσ m).2.2
  have hσb : σ ^ (m + 1) ≤ 1 := by
    have : |σ ^ (m + 1)| = 1 := by rw [abs_pow, hσ, one_pow]
    have := le_abs_self (σ ^ (m + 1)); linarith
  simp [resPoly] at he
  linarith

/-- The finite set of traces allowed by a resonance `det (X ^ b - I) = 0` at `det X = σ`. -/
theorem finite_resTraces {σ : ℝ} (hσ : |σ| = 1) {b : ℕ} (hb : 1 ≤ b) :
    {t : ℝ | (resPoly σ b).IsRoot t}.Finite :=
  Polynomial.finite_setOfPred_isRoot (resPoly_ne_zero hσ hb)

theorem resPoly_isRoot (X : Matrix (Fin 2) (Fin 2) ℝ) (b : ℕ) (h : ((X ^ b) - 1).det = 0) :
    (resPoly X.det b).IsRoot X.trace := by
  rw [det_sub_one_fin_two, Matrix.det_pow, trace_pow_eq_eval] at h
  simp [resPoly, Polynomial.IsRoot]
  linarith


/-! ### Resonances are Haar-null -/

/-- Frames whose determinant is not `±1`. -/
def badDet : Set RowFrame := {D | rowCross D.1 D.2 ≠ 1 ∧ rowCross D.1 D.2 ≠ -1}

theorem measurableSet_badDet : MeasurableSet badDet := by
  have hm : Measurable (fun D : RowFrame => rowCross D.1 D.2) := by
    unfold rowCross; fun_prop
  exact ((measurableSet_eq_fun hm measurable_const).compl).inter
    (measurableSet_eq_fun hm measurable_const).compl

theorem rowCross_frameChart (σ : ℝ) (r : R2) (s : ℝ) (hr : r ≠ 0) :
    rowCross (frameChart σ (r, s)).1 (frameChart σ (r, s)).2 = σ := by
  have hN : rowSq r ≠ 0 := by
    intro h; apply hr; unfold rowSq at h
    have h0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    have h1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  unfold rowSq at hN
  simp only [frameChart, rowCross, rowPerp, rowSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- `frameHaar` lives on frames with determinant `±1`. -/
theorem frameHaar_badDet : frameHaar badDet = 0 := by
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (volume : Measure (R2 × ℝ)) (frameChart σ ⁻¹' badDet) = 0 := by
    intro σ hσ
    have hsub : frameChart σ ⁻¹' badDet ⊆ ({0} : Set R2) ×ˢ (univ : Set ℝ) := by
      intro p hp
      simp only [mem_prod, mem_singleton_iff, mem_univ, and_true]
      by_contra hr
      obtain ⟨r, s⟩ := p
      simp only [mem_preimage, badDet, mem_ofPred_eq, rowCross_frameChart σ r s hr] at hp
      rcases hσ with h | h
      · exact hp.1 h
      · exact hp.2 h
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [frameHaar, FunLike.coe_add, Pi.add_apply, Measure.map_apply (measurable_frameChart 1)
    measurableSet_badDet, Measure.map_apply (measurable_frameChart (-1)) measurableSet_badDet,
    key 1 (Or.inl rfl), key (-1) (Or.inr rfl), add_zero]

/-- Resonant frames `det (D ^ b - I) = 0` for `D` itself. -/
def resSet (b : ℕ) : Set RowFrame := {D | (((frameMat D) ^ b) - 1).det = 0}

theorem measurableSet_resSet (b : ℕ) : MeasurableSet (resSet b) := by
  have hc : Continuous (fun D : RowFrame => (((frameMat D) ^ b) - 1).det) :=
    ((continuous_frameMat.pow b).sub continuous_const).matrix_det
  exact (isClosed_eq hc continuous_const).measurableSet

theorem resSet_subset (b : ℕ) :
    resSet b ⊆ badDet ∪ ⋃ t ∈ {t : ℝ | (resPoly 1 b).IsRoot t} ∪ {t | (resPoly (-1) b).IsRoot t},
      {D : RowFrame | (frameMat D).trace = t} := by
  intro D hD
  by_cases hbad : D ∈ badDet
  · exact Or.inl hbad
  right
  have hR := resPoly_isRoot (frameMat D) b hD
  rw [det_frameMat] at hR
  simp only [badDet, mem_ofPred_eq, not_and_or, not_not] at hbad
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  refine ⟨_, ?_, rfl⟩
  rcases hbad with h | h <;> rw [h] at hR
  · exact Or.inl hR
  · exact Or.inr hR

theorem frameHaar_resSet (b : ℕ) (hb : 1 ≤ b) : frameHaar (resSet b) = 0 := by
  refine measure_mono_null (resSet_subset b) (measure_union_null frameHaar_badDet ?_)
  have hT : ({t : ℝ | (resPoly 1 b).IsRoot t} ∪ {t | (resPoly (-1) b).IsRoot t}).Countable :=
    ((finite_resTraces (by norm_num) hb).union (finite_resTraces (by norm_num) hb)).countable
  exact (measure_biUnion_null_iff hT).mpr fun t _ => frameHaar_trace_eq t

/-- **Resonances are Haar-null** (L604–609): for `b ≥ 1` and fixed `P, Q` with `|det| = 1`,
the set of frames `D` with `det((P D Q)^b − I) = 0` has `frameHaar` measure zero. -/
theorem frameHaar_resonance (b : ℕ) (hb : 1 ≤ b) (P Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : |P.det| = 1) (hQ : |Q.det| = 1) :
    frameHaar {D | (((P * frameMat D * Q) ^ b) - 1).det = 0} = 0 := by
  have hmp := (measurePreserving_frameLmul P hP).comp (measurePreserving_frameRmul Q hQ)
  have hpre : {D | (((P * frameMat D * Q) ^ b) - 1).det = 0} =
      (frameLmul P ∘ frameRmul Q) ⁻¹' resSet b := by
    ext D
    simp only [mem_ofPred_eq, mem_preimage, comp_apply, resSet, frameMat_frameLmul,
      frameMat_frameRmul, mul_assoc]
  rw [hpre, hmp.measure_preimage (measurableSet_resSet b).nullMeasurableSet]
  exact frameHaar_resSet b hb

end TorusEoA

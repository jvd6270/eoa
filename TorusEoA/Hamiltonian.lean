import TorusEoA.ShortLemma
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Trace

/-!
# The unit-scale Hamiltonian fields of a factor

`T6_DESIGN.md`, §1 ("The construction in one paragraph", layer 1), §1.3 ("Colour bounds") and
§4, round R1, helper B. The rescaled factor is `K̂_θ = φ^b_1 ∘ φ^E_1`, where `φ^E` and `φ^b` are
the flows of the Hamiltonian fields `d·J∇(ρ h_E)` and `d·J∇(ρ h_b)`. This file builds these fields
and proves everything about them that the flow assumption E4 (`FlowStatement`, `Flow.lean`) and
the construction (`Factor.lean`) need.

## Conventions

* `sqNorm v = v₀² + v₁²` is the squared Euclidean norm. `‖v‖` is Mathlib's sup norm.
* `sgrad ℓ = (−ℓ e₁, ℓ e₀)` is the symplectic gradient of a covector, so that
  `sgrad (DH v) = J∇H(v)` with `J(a, b) = (−b, a)`.
* Coefficients `w : Fin 5 → ℝ` are ordered like `FactorParam`: `w = (b₀, b₁, e₀, e₁, e₂)`.
  The Hamiltonian `hamH w v = b₁ v₀ − b₀ v₁ + ½ e₂ v₀² − e₀ v₀ v₁ − ½ e₁ v₁²` satisfies
  `J∇(hamH w)(v) = b + E(e) v`, where `E(e) = [[e₀, e₁], [e₂, −e₀]]` (`tracelessMat`).
* `cutoff v = smoothTransition ((15 − sqNorm v) / 5)` is `C^∞`, equal to `1` where
  `sqNorm v ≤ 10` (Euclidean radius `√10 > 3`) and to `0` where `sqNorm v ≥ 15`
  (Euclidean radius `√15 < 3.9`).

## Main definitions

* `hamY j = J∇(cutoff · hamH (Pi.single j 1))`, `j : Fin 5`: the five fixed basic fields.
* `hamX w = ∑ⱼ wⱼ • hamY j`: the field with coefficients `w`. Mathematically this is
  `J∇(cutoff · hamH w)` (as `hamH` is linear in `w`); that identity is neither needed nor
  formalized. The sum form makes the bounds visibly linear in `w`.
* `ePart θ = (0, 0, θ₂, θ₃, θ₄)`, `bPart θ = (θ₀, θ₁, 0, 0, 0)`, and the two fields of a factor
  of amplitude `d`: `fieldE d θ = hamX (d • ePart θ)`, `fieldB d θ = hamX (d • bPart θ)`.

## Main results

* `contDiff_hamX`, `hasCompactSupport_hamX`, `trace_fderiv_hamX`: `C^∞`, compact support and zero
  divergence (from the symmetry of second derivatives, `ContDiffAt.isSymmSndFDerivAt`). These are
  the three hypotheses of E4. Same for `fieldE`, `fieldB`.
* `hamX_eq_zero_of_le_norm`, `tsupport_hamX_subset`: the field vanishes where `‖v‖ ≥ 3.9`.
* `hamX_of_sqNorm_lt`: on the core region `sqNorm v < 10` (which contains the sup-ball of
  radius `11/5`, `sqNorm_lt_of_norm_le`), `hamX w v = b + E(e) v`. Hence
  `fieldE_core : fieldE d θ v = (d • traceless (toEB θ).1) v` (the operator of
  `exp_tracelessMat_mulVec`) and `fieldB_core : fieldB d θ v = d • θ.b`.
* `norm_hamX_le`, `norm_fderiv_hamX_le`, `norm_fderiv_fderiv_hamX_le`: the `C⁰`, `C¹`, `C²` norms
  are at most `hamC * ‖w‖` for one absolute constant `hamC`. For a factor parameter in the cube
  this gives `hamC * |d|` (`norm_fieldE_le`, …).
* `hamX_sub`, `hamX_zero`: linearity in the coefficients (continuity in `θ`; `θ = 0` gives the
  zero field, hence the identity flow).
-/

open scoped ContDiff
open Set Filter Topology

namespace TorusEoA

/-! ### The cutoff -/

/-- The squared Euclidean norm `v₀² + v₁²`. -/
def sqNorm (v : R2) : ℝ := v 0 ^ 2 + v 1 ^ 2

theorem continuous_sqNorm : Continuous sqNorm := by unfold sqNorm; fun_prop

theorem sq_le_sqNorm (v : R2) (i : Fin 2) : v i ^ 2 ≤ sqNorm v := by
  unfold sqNorm
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The squared Euclidean norm is at most twice the squared sup norm. -/
theorem sqNorm_le (v : R2) : sqNorm v ≤ 2 * ‖v‖ ^ 2 := by
  have h : ∀ i, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq_abs (v i), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
  unfold sqNorm
  linarith [h 0, h 1]

/-- The sup-ball of radius `11/5` lies in the core region `sqNorm v < 10`. -/
theorem sqNorm_lt_of_norm_le {v : R2} (hv : ‖v‖ ≤ 11 / 5) : sqNorm v < 10 := by
  have h2 : ‖v‖ ^ 2 ≤ (11 / 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  linarith [sqNorm_le v]

/-- Outside the sup-ball of radius `3.9` the squared Euclidean norm exceeds `15`. -/
theorem lt_sqNorm_of_le_norm {v : R2} (hv : 39 / 10 ≤ ‖v‖) : 15 < sqNorm v := by
  have : ∃ i, 39 / 10 ≤ |v i| := by
    by_contra h
    push Not at h
    have : ‖v‖ < 39 / 10 :=
      (pi_norm_lt_iff (by norm_num)).2 fun i => by rw [Real.norm_eq_abs]; exact h i
    linarith
  obtain ⟨i, hi⟩ := this
  have h2 : (39 / 10 : ℝ) ^ 2 ≤ |v i| ^ 2 := pow_le_pow_left₀ (by norm_num) hi 2
  rw [sq_abs] at h2
  linarith [sq_le_sqNorm v i]

/-- The cutoff `ρ = smoothTransition ((15 − sqNorm) / 5)`. -/
noncomputable def cutoff (v : R2) : ℝ := Real.smoothTransition ((15 - sqNorm v) / 5)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by unfold sqNorm; fun_prop)

theorem cutoff_eq_one {v : R2} (hv : sqNorm v ≤ 10) : cutoff v = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem cutoff_eq_zero {v : R2} (hv : 15 ≤ sqNorm v) : cutoff v = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-! ### Hamiltonians and symplectic gradients -/

/-- The quadratic-plus-linear Hamiltonian with coefficients `w = (b₀, b₁, e₀, e₁, e₂)`:
`b₁ v₀ − b₀ v₁ + ½ e₂ v₀² − e₀ v₀ v₁ − ½ e₁ v₁²`. -/
noncomputable def hamH (w : Fin 5 → ℝ) (v : R2) : ℝ :=
  w 1 * v 0 - w 0 * v 1 + w 4 / 2 * v 0 ^ 2 - w 2 * (v 0 * v 1) - w 3 / 2 * v 1 ^ 2

theorem contDiff_hamH (w : Fin 5 → ℝ) : ContDiff ℝ ∞ (hamH w) := by unfold hamH; fun_prop

/-- The explicit derivative of `hamH w`. -/
theorem hasFDerivAt_hamH (w : Fin 5 → ℝ) (v : R2) :
    HasFDerivAt (hamH w) ((w 1 + w 4 * v 0 - w 2 * v 1) • ContinuousLinearMap.proj 0 +
      (-w 0 - w 2 * v 0 - w 3 * v 1) • ContinuousLinearMap.proj 1 : R2 →L[ℝ] ℝ) v := by
  have h0 : HasFDerivAt (fun u : R2 => u 0) (ContinuousLinearMap.proj 0 : R2 →L[ℝ] ℝ) v :=
    hasFDerivAt_apply 0 v
  have h1 : HasFDerivAt (fun u : R2 => u 1) (ContinuousLinearMap.proj 1 : R2 →L[ℝ] ℝ) v :=
    hasFDerivAt_apply 1 v
  have h := ((((h0.const_mul (w 1)).sub (h1.const_mul (w 0))).add
    ((h0.pow 2).const_mul (w 4 / 2))).sub ((h0.mul h1).const_mul (w 2))).sub
      ((h1.pow 2).const_mul (w 3 / 2))
  convert h using 1
  · funext u; simp only [hamH, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · ext u
    simp
    ring

/-- The symplectic gradient of a covector, `ℓ ↦ (−ℓ e₁, ℓ e₀)`. -/
noncomputable def sgrad : (R2 →L[ℝ] ℝ) →L[ℝ] R2 :=
  ContinuousLinearMap.pi ![-(ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1 : R2)),
    ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : R2)]

theorem sgrad_apply (ℓ : R2 →L[ℝ] ℝ) :
    sgrad ℓ = ![-(ℓ (Pi.single 1 1)), ℓ (Pi.single 0 1)] := by
  ext i; fin_cases i <;> simp [sgrad]

/-- `J∇(hamH w) = b + E(e) v`. -/
theorem sgrad_fderiv_hamH (w : Fin 5 → ℝ) (v : R2) :
    sgrad (fderiv ℝ (hamH w) v) = ![w 0 + w 2 * v 0 + w 3 * v 1, w 1 + w 4 * v 0 - w 2 * v 1] := by
  rw [(hasFDerivAt_hamH w v).fderiv, sgrad_apply]
  ext i; fin_cases i <;> simp; ring

/-- **Hamiltonian fields are divergence-free**: for `H ∈ C²`, the field `J∇H` has
`tr D(J∇H) = −∂₀∂₁H + ∂₁∂₀H = 0`, by symmetry of the second derivative. -/
theorem trace_fderiv_sgrad {H : R2 → ℝ} (hH : ContDiff ℝ 2 H) (x : R2) :
    LinearMap.trace ℝ R2 (fderiv ℝ (fun v => sgrad (fderiv ℝ H v)) x : R2 →ₗ[ℝ] R2) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hsymm := hH.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  rw [show (fun v => sgrad (fderiv ℝ H v)) = sgrad ∘ fderiv ℝ H from rfl,
    (sgrad.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace_fin_two, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, sgrad_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsymm (Pi.single 0 1) (Pi.single 1 1)]
  ring

/-! ### The five basic fields -/

/-- The basic field `J∇(ρ h_j)`, where `h_j = hamH (Pi.single j 1)`. -/
noncomputable def hamY (j : Fin 5) (v : R2) : R2 :=
  sgrad (fderiv ℝ (fun u => cutoff u * hamH (Pi.single j 1) u) v)

theorem contDiff_cutoff_mul_hamH (j : Fin 5) :
    ContDiff ℝ ∞ (fun u => cutoff u * hamH (Pi.single j 1) u) :=
  contDiff_cutoff.mul (contDiff_hamH _)

theorem contDiff_hamY (j : Fin 5) : ContDiff ℝ ∞ (hamY j) :=
  sgrad.contDiff.comp (contDiff_infty_iff_fderiv.1 (contDiff_cutoff_mul_hamH j)).2

theorem trace_fderiv_hamY (j : Fin 5) (x : R2) :
    LinearMap.trace ℝ R2 (fderiv ℝ (hamY j) x : R2 →ₗ[ℝ] R2) = 0 :=
  trace_fderiv_sgrad ((contDiff_cutoff_mul_hamH j).of_le (by simp)) x

theorem hamY_eq_zero {j : Fin 5} {v : R2} (hv : 15 < sqNorm v) : hamY j v = 0 := by
  have hev : (fun u => cutoff u * hamH (Pi.single j 1) u) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_sqNorm.isOpen_preimage _ isOpen_Ioi |>.mem_nhds
      (show v ∈ sqNorm ⁻¹' Ioi 15 from hv)] with u hu
    rw [cutoff_eq_zero (le_of_lt hu), zero_mul]
  rw [hamY, hev.fderiv_eq]
  simp

theorem hamY_of_sqNorm_lt {j : Fin 5} {v : R2} (hv : sqNorm v < 10) :
    hamY j v = sgrad (fderiv ℝ (hamH (Pi.single j 1)) v) := by
  have hev : (fun u => cutoff u * hamH (Pi.single j 1) u) =ᶠ[𝓝 v] hamH (Pi.single j 1) := by
    filter_upwards [continuous_sqNorm.isOpen_preimage _ isOpen_Iio |>.mem_nhds
      (show v ∈ sqNorm ⁻¹' Iio 10 from hv)] with u hu
    rw [cutoff_eq_one (le_of_lt hu), one_mul]
  rw [hamY, hev.fderiv_eq]

theorem hasCompactSupport_hamY (j : Fin 5) : HasCompactSupport (hamY j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R2) 4) fun v hv => by
    refine hamY_eq_zero (lt_sqNorm_of_le_norm ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    linarith

/-- One bound for the `C⁰`, `C¹` and `C²` norms of a basic field. -/
theorem exists_bound_hamY (j : Fin 5) : ∃ B, 0 ≤ B ∧ ∀ v, ‖hamY j v‖ ≤ B ∧
    ‖fderiv ℝ (hamY j) v‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (hamY j)) v‖ ≤ B := by
  have hc := hasCompactSupport_hamY j
  have h1 := contDiff_infty_iff_fderiv.1 (contDiff_hamY j)
  have h2 := contDiff_infty_iff_fderiv.1 h1.2
  obtain ⟨B0, hB0⟩ := (contDiff_hamY j).continuous.bounded_above_of_compact_support hc
  obtain ⟨B1, hB1⟩ := h1.2.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨B2, hB2⟩ := h2.2.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
  refine ⟨max (max B0 B1) (max B2 0), le_max_of_le_right (le_max_right _ _), fun v =>
    ⟨(hB0 v).trans ?_, (hB1 v).trans ?_, (hB2 v).trans ?_⟩⟩
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)

/-! ### Weighted sums -/

section WSum

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_wsum (w : Fin 5 → ℝ) {F : Fin 5 → R2 → G} (hF : ∀ j, Differentiable ℝ (F j)) :
    fderiv ℝ (fun v => ∑ j, w j • F j v) = fun v => ∑ j, w j • fderiv ℝ (F j) v := by
  funext v
  rw [fderiv_fun_sum (A := fun j v => w j • F j v) (fun j _ => ((hF j).const_smul (w j)) v)]
  exact Finset.sum_congr rfl fun j _ => fderiv_const_smul ((hF j) v) (w j)

theorem norm_wsum_le (w : Fin 5 → ℝ) (A : Fin 5 → G) {B : Fin 5 → ℝ} (hA : ∀ j, ‖A j‖ ≤ B j) :
    ‖∑ j, w j • A j‖ ≤ (∑ j, B j) * ‖w‖ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm (B j)]
  exact mul_le_mul (norm_le_pi_norm w j) (hA j) (norm_nonneg _) (norm_nonneg w)

end WSum

/-! ### The field with coefficients `w` -/

/-- The field `X_w = ∑ⱼ wⱼ Y_j` with coefficients `w = (b₀, b₁, e₀, e₁, e₂)`. -/
noncomputable def hamX (w : Fin 5 → ℝ) (v : R2) : R2 := ∑ j, w j • hamY j v

theorem contDiff_hamX (w : Fin 5 → ℝ) : ContDiff ℝ ∞ (hamX w) :=
  ContDiff.sum fun j _ => (contDiff_hamY j).const_smul (w j)

theorem contDiff_two_hamX (w : Fin 5 → ℝ) : ContDiff ℝ 2 (hamX w) :=
  (contDiff_hamX w).of_le (by simp)

theorem fderiv_hamX (w : Fin 5 → ℝ) :
    fderiv ℝ (hamX w) = fun v => ∑ j, w j • fderiv ℝ (hamY j) v :=
  fderiv_wsum w fun j => (contDiff_hamY j).differentiable (by simp)

theorem fderiv_fderiv_hamX (w : Fin 5 → ℝ) :
    fderiv ℝ (fderiv ℝ (hamX w)) = fun v => ∑ j, w j • fderiv ℝ (fderiv ℝ (hamY j)) v := by
  rw [fderiv_hamX]
  exact fderiv_wsum w fun j =>
    (contDiff_infty_iff_fderiv.1 (contDiff_hamY j)).2.differentiable (by simp)

/-- **Zero divergence**, in the form required by `FlowStatement`. -/
theorem trace_fderiv_hamX (w : Fin 5 → ℝ) (x : R2) :
    LinearMap.trace ℝ R2 (fderiv ℝ (hamX w) x : R2 →ₗ[ℝ] R2) = 0 := by
  rw [fderiv_hamX]
  simp [map_sum, trace_fderiv_hamY]

theorem hamX_eq_zero_of_lt_sqNorm (w : Fin 5 → ℝ) {v : R2} (hv : 15 < sqNorm v) :
    hamX w v = 0 := by
  simp [hamX, hamY_eq_zero hv]

/-- The field vanishes outside the open sup-ball of radius `3.9`. -/
theorem hamX_eq_zero_of_le_norm (w : Fin 5 → ℝ) {v : R2} (hv : 39 / 10 ≤ ‖v‖) : hamX w v = 0 :=
  hamX_eq_zero_of_lt_sqNorm w (lt_sqNorm_of_le_norm hv)

theorem tsupport_hamX_subset (w : Fin 5 → ℝ) :
    tsupport (hamX w) ⊆ Metric.closedBall 0 (39 / 10) := by
  refine closure_minimal (fun v hv => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hv (hamX_eq_zero_of_le_norm w (not_le.1 h).le)

theorem hasCompactSupport_hamX (w : Fin 5 → ℝ) : HasCompactSupport (hamX w) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (39 / 10))
    ((subset_tsupport _).trans (tsupport_hamX_subset w))

/-- **The field on the core region**: `X_w v = b + E(e) v` where `sqNorm v < 10`. -/
theorem hamX_of_sqNorm_lt (w : Fin 5 → ℝ) {v : R2} (hv : sqNorm v < 10) :
    hamX w v = ![w 0 + w 2 * v 0 + w 3 * v 1, w 1 + w 4 * v 0 - w 2 * v 1] := by
  simp only [hamX, hamY_of_sqNorm_lt hv, sgrad_fderiv_hamH]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_five, Pi.single_apply]; ring

theorem hamX_zero : hamX 0 = 0 := by
  funext v; simp [hamX]

theorem hamX_sub (w w' : Fin 5 → ℝ) (v : R2) : hamX w v - hamX w' v = hamX (w - w') v := by
  simp only [hamX, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_smul]

theorem exists_hamX_bound : ∃ C, 0 ≤ C ∧ ∀ w v, ‖hamX w v‖ ≤ C * ‖w‖ ∧
    ‖fderiv ℝ (hamX w) v‖ ≤ C * ‖w‖ ∧ ‖fderiv ℝ (fderiv ℝ (hamX w)) v‖ ≤ C * ‖w‖ := by
  choose B hB0 hB using exists_bound_hamY
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB0 j, fun w v => ⟨?_, ?_, ?_⟩⟩
  · exact norm_wsum_le w _ fun j => (hB j v).1
  · have h : fderiv ℝ (hamX w) v = ∑ j, w j • fderiv ℝ (hamY j) v := congrFun (fderiv_hamX w) v
    rw [h]
    exact norm_wsum_le (G := R2 →L[ℝ] R2) w (fun j => fderiv ℝ (hamY j) v) fun j => (hB j v).2.1
  · have h : fderiv ℝ (fderiv ℝ (hamX w)) v = ∑ j, w j • fderiv ℝ (fderiv ℝ (hamY j)) v :=
      congrFun (fderiv_fderiv_hamX w) v
    rw [h]
    exact norm_wsum_le (G := R2 →L[ℝ] R2 →L[ℝ] R2) w (fun j => fderiv ℝ (fderiv ℝ (hamY j)) v)
      fun j => (hB j v).2.2

/-- The absolute constant of the `C²` bounds of the Hamiltonian fields. -/
noncomputable def hamC : ℝ := Classical.choose exists_hamX_bound

theorem hamC_nonneg : 0 ≤ hamC := (Classical.choose_spec exists_hamX_bound).1

theorem norm_hamX_le (w : Fin 5 → ℝ) (v : R2) : ‖hamX w v‖ ≤ hamC * ‖w‖ :=
  ((Classical.choose_spec exists_hamX_bound).2 w v).1

theorem norm_fderiv_hamX_le (w : Fin 5 → ℝ) (v : R2) : ‖fderiv ℝ (hamX w) v‖ ≤ hamC * ‖w‖ :=
  ((Classical.choose_spec exists_hamX_bound).2 w v).2.1

theorem norm_fderiv_fderiv_hamX_le (w : Fin 5 → ℝ) (v : R2) :
    ‖fderiv ℝ (fderiv ℝ (hamX w)) v‖ ≤ hamC * ‖w‖ :=
  ((Classical.choose_spec exists_hamX_bound).2 w v).2.2

theorem norm_hamX_sub_le (w w' : Fin 5 → ℝ) (v : R2) :
    ‖hamX w v - hamX w' v‖ ≤ hamC * ‖w - w'‖ := by
  rw [hamX_sub]; exact norm_hamX_le _ v

/-! ### The two fields of a factor -/

/-- The matrix coordinates `(0, 0, e₀, e₁, e₂)` of a factor parameter. -/
def ePart (θ : FactorParam) : Fin 5 → ℝ := ![0, 0, θ 2, θ 3, θ 4]

/-- The translation coordinates `(b₀, b₁, 0, 0, 0)` of a factor parameter. -/
def bPart (θ : FactorParam) : Fin 5 → ℝ := ![θ 0, θ 1, 0, 0, 0]

/-- The unit-scale field of the matrix part of a factor of amplitude `d`: `d·J∇(ρ h_E)`. -/
noncomputable def fieldE (d : ℝ) (θ : FactorParam) : R2 → R2 := hamX (d • ePart θ)

/-- The unit-scale field of the translation part of a factor of amplitude `d`: `d·J∇(ρ h_b)`. -/
noncomputable def fieldB (d : ℝ) (θ : FactorParam) : R2 → R2 := hamX (d • bPart θ)

theorem FactorParam.e_zero (θ : FactorParam) : θ.e 0 = θ 2 := rfl
theorem FactorParam.e_one (θ : FactorParam) : θ.e 1 = θ 3 := rfl
theorem FactorParam.e_two (θ : FactorParam) : θ.e 2 = θ 4 := rfl
theorem FactorParam.b_zero (θ : FactorParam) : θ.b 0 = θ 0 := rfl
theorem FactorParam.b_one (θ : FactorParam) : θ.b 1 = θ 1 := rfl

/-- **The matrix field on the core region** is the linear field `v ↦ d E(e) v`, written with
the plane operator `traceless` of `exp_tracelessMat_mulVec` (`ShortLemma.lean`). -/
theorem fieldE_core (d : ℝ) (θ : FactorParam) {v : R2} (hv : sqNorm v < 10) :
    fieldE d θ v = (d • traceless (toEB θ).1) v := by
  rw [fieldE, hamX_of_sqNorm_lt _ hv]
  ext i
  fin_cases i <;>
    simp [traceless_apply, ePart, toEB, FactorParam.e_zero, FactorParam.e_one,
      FactorParam.e_two] <;> ring

/-- The matrix field on the core region, in the matrix form of `factorAffine`. -/
theorem fieldE_core_mulVec (d : ℝ) (θ : FactorParam) {v : R2} (hv : sqNorm v < 10) :
    fieldE d θ v = (d • tracelessMat θ.e).mulVec v := by
  rw [fieldE, hamX_of_sqNorm_lt _ hv]
  ext i
  fin_cases i <;>
    simp [ePart, tracelessMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      FactorParam.e_zero, FactorParam.e_one, FactorParam.e_two]
  ring

/-- **The translation field on the core region** is the constant field `d b`. -/
theorem fieldB_core (d : ℝ) (θ : FactorParam) {v : R2} (hv : sqNorm v < 10) :
    fieldB d θ v = d • θ.b := by
  rw [fieldB, hamX_of_sqNorm_lt _ hv]
  ext i
  fin_cases i <;> simp [bPart, FactorParam.b_zero, FactorParam.b_one]

theorem contDiff_fieldE (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (fieldE d θ) :=
  contDiff_two_hamX _

theorem contDiff_fieldB (d : ℝ) (θ : FactorParam) : ContDiff ℝ 2 (fieldB d θ) :=
  contDiff_two_hamX _

theorem hasCompactSupport_fieldE (d : ℝ) (θ : FactorParam) : HasCompactSupport (fieldE d θ) :=
  hasCompactSupport_hamX _

theorem hasCompactSupport_fieldB (d : ℝ) (θ : FactorParam) : HasCompactSupport (fieldB d θ) :=
  hasCompactSupport_hamX _

theorem trace_fderiv_fieldE (d : ℝ) (θ : FactorParam) (x : R2) :
    LinearMap.trace ℝ R2 (fderiv ℝ (fieldE d θ) x : R2 →ₗ[ℝ] R2) = 0 :=
  trace_fderiv_hamX _ x

theorem trace_fderiv_fieldB (d : ℝ) (θ : FactorParam) (x : R2) :
    LinearMap.trace ℝ R2 (fderiv ℝ (fieldB d θ) x : R2 →ₗ[ℝ] R2) = 0 :=
  trace_fderiv_hamX _ x

theorem fieldE_eq_zero_of_le_norm (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    fieldE d θ v = 0 :=
  hamX_eq_zero_of_le_norm _ hv

theorem fieldB_eq_zero_of_le_norm (d : ℝ) (θ : FactorParam) {v : R2} (hv : 39 / 10 ≤ ‖v‖) :
    fieldB d θ v = 0 :=
  hamX_eq_zero_of_le_norm _ hv

theorem ePart_zero : ePart 0 = 0 := by ext j; fin_cases j <;> simp [ePart]

theorem bPart_zero : bPart 0 = 0 := by ext j; fin_cases j <;> simp [bPart]

/-- The zero parameter gives the zero field. -/
theorem fieldE_zero (d : ℝ) : fieldE d 0 = 0 := by rw [fieldE, ePart_zero, smul_zero, hamX_zero]

theorem fieldB_zero (d : ℝ) : fieldB d 0 = 0 := by rw [fieldB, bPart_zero, smul_zero, hamX_zero]

theorem ePart_sub (θ θ' : FactorParam) : ePart (θ - θ') = ePart θ - ePart θ' := by
  ext j; fin_cases j <;> simp [ePart]

theorem bPart_sub (θ θ' : FactorParam) : bPart (θ - θ') = bPart θ - bPart θ' := by
  ext j; fin_cases j <;> simp [bPart]

theorem norm_ePart_le (θ : FactorParam) : ‖ePart θ‖ ≤ ‖θ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).2 fun j => by
    fin_cases j
    · simp [ePart]
    · simp [ePart]
    · exact norm_le_pi_norm θ 2
    · exact norm_le_pi_norm θ 3
    · exact norm_le_pi_norm θ 4

theorem norm_bPart_le (θ : FactorParam) : ‖bPart θ‖ ≤ ‖θ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).2 fun j => by
    fin_cases j
    · exact norm_le_pi_norm θ 0
    · exact norm_le_pi_norm θ 1
    · simp [bPart]
    · simp [bPart]
    · simp [bPart]

/-- A parameter in the cube `[−1, 1]⁵` has sup norm at most `1`. -/
theorem norm_le_one_of_mem_cube {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) :
    ‖θ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    rw [Real.norm_eq_abs, abs_le]; exact hθ k

/-- **Uniform `C²` bounds for the matrix field**, linear in the amplitude. -/
theorem fieldE_bounds (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (v : R2) :
    ‖fieldE d θ v‖ ≤ hamC * |d| ∧ ‖fderiv ℝ (fieldE d θ) v‖ ≤ hamC * |d| ∧
      ‖fderiv ℝ (fderiv ℝ (fieldE d θ)) v‖ ≤ hamC * |d| := by
  have hw : hamC * ‖d • ePart θ‖ ≤ hamC * |d| := by
    refine mul_le_mul_of_nonneg_left ?_ hamC_nonneg
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg d) ((norm_ePart_le θ).trans (norm_le_one_of_mem_cube hθ))
  exact ⟨(norm_hamX_le _ v).trans hw, (norm_fderiv_hamX_le _ v).trans hw,
    (norm_fderiv_fderiv_hamX_le _ v).trans hw⟩

/-- **Uniform `C²` bounds for the translation field**, linear in the amplitude. -/
theorem fieldB_bounds (d : ℝ) {θ : FactorParam} (hθ : ∀ k, θ k ∈ Icc (-1 : ℝ) 1) (v : R2) :
    ‖fieldB d θ v‖ ≤ hamC * |d| ∧ ‖fderiv ℝ (fieldB d θ) v‖ ≤ hamC * |d| ∧
      ‖fderiv ℝ (fderiv ℝ (fieldB d θ)) v‖ ≤ hamC * |d| := by
  have hw : hamC * ‖d • bPart θ‖ ≤ hamC * |d| := by
    refine mul_le_mul_of_nonneg_left ?_ hamC_nonneg
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg d) ((norm_bPart_le θ).trans (norm_le_one_of_mem_cube hθ))
  exact ⟨(norm_hamX_le _ v).trans hw, (norm_fderiv_hamX_le _ v).trans hw,
    (norm_fderiv_fderiv_hamX_le _ v).trans hw⟩

/-- **Lipschitz dependence on the parameter** (for continuity of the flow in `θ`). -/
theorem norm_fieldE_sub_le (d : ℝ) (θ θ' : FactorParam) (v : R2) :
    ‖fieldE d θ v - fieldE d θ' v‖ ≤ hamC * |d| * ‖θ - θ'‖ := by
  refine (norm_hamX_sub_le _ _ v).trans ?_
  rw [← smul_sub, ← ePart_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_ePart_le _) (abs_nonneg d))
    hamC_nonneg

theorem norm_fieldB_sub_le (d : ℝ) (θ θ' : FactorParam) (v : R2) :
    ‖fieldB d θ v - fieldB d θ' v‖ ≤ hamC * |d| * ‖θ - θ'‖ := by
  refine (norm_hamX_sub_le _ _ v).trans ?_
  rw [← smul_sub, ← bPart_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_bPart_le _) (abs_nonneg d))
    hamC_nonneg

end TorusEoA

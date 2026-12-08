import TorusEoA.Hamiltonian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generating-function factors, part 1: near-identity maps with parameters

Removing the flow assumptions E4 and E4∞: the unit-scale factor is built from generating
functions (`GenFactorDef.lean`) as `Ψ ∘ Φ⁻¹`, where `Φ` and `Ψ` are near-identity maps
`v ↦ v + g p v`. This file inverts such maps, jointly smoothly in the parameter `p`.

## Main definitions

* `NearId g`: `(p, v) ↦ g p v` is `C^∞` and `‖D_v g p‖ ≤ 1/2` everywhere.
* `nearFwd g p v = v + g p v` and `nearInv g p` (its inverse, `Function.invFun`).

## Main results

* `NearId.fwd_inv`, `NearId.inv_fwd`: mutually inverse.
* `NearId.continuous_inv`: `(p, y) ↦ nearInv g p y` is jointly continuous.
* `NearId.contDiff_inv`: it is jointly `C^∞` (`Homeomorph.contDiff_symm`).
-/

open Set Filter Topology
open scoped ContDiff NNReal

set_option linter.unusedSectionVars false

namespace TorusEoA

namespace GenFactor

/-- The near-identity map `v ↦ v + g p v`. -/
def nearFwd {P : Type*} (g : P → R2 → R2) (p : P) (v : R2) : R2 := v + g p v

/-- Its inverse (well defined under `NearId`). -/
noncomputable def nearInv {P : Type*} (g : P → R2 → R2) (p : P) (y : R2) : R2 :=
  Function.invFun (nearFwd g p) y

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Near-identity family.** -/
structure NearId (g : P → R2 → R2) : Prop where
  smooth : ContDiff ℝ ∞ (fun q : P × R2 => g q.1 q.2)
  lip : ∀ p v, ‖fderiv ℝ (g p) v‖ ≤ 1 / 2

namespace NearId

variable {g : P → R2 → R2} (h : NearId g)
include h

theorem contDiff_slice (p : P) : ContDiff ℝ ∞ (g p) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_fwd (p : P) : ContDiff ℝ ∞ (nearFwd g p) :=
  contDiff_id.add (h.contDiff_slice p)

theorem continuous_fwd : Continuous (fun q : P × R2 => nearFwd g q.1 q.2) :=
  continuous_snd.add h.smooth.continuous

theorem norm_sub_le (p : P) (v w : R2) : ‖g p v - g p w‖ ≤ 1 / 2 * ‖v - w‖ := by
  have hL : LipschitzWith (1 / 2 : ℝ≥0) (g p) :=
    lipschitzWith_of_nnNorm_fderiv_le ((h.contDiff_slice p).differentiable (by simp))
      fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        simpa using h.lip p x
  have := hL.dist_le_mul v w
  simpa [dist_eq_norm] using this

/-- The lower Lipschitz bound `‖v − w‖ ≤ 2 ‖Φ v − Φ w‖`. -/
theorem norm_sub_le_two_mul (p : P) (v w : R2) :
    ‖v - w‖ ≤ 2 * ‖nearFwd g p v - nearFwd g p w‖ := by
  have h1 := h.norm_sub_le p v w
  have h2 : v - w = (nearFwd g p v - nearFwd g p w) - (g p v - g p w) := by
    simp only [nearFwd]; abel
  have h3 := _root_.norm_sub_le (nearFwd g p v - nearFwd g p w) (g p v - g p w)
  rw [← h2] at h3
  linarith

theorem injective_fwd (p : P) : Function.Injective (nearFwd g p) := fun v w hvw => by
  have := h.norm_sub_le_two_mul p v w
  rw [hvw, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem approx (p : P) :
    ApproximatesLinearOn (nearFwd g p) ((ContinuousLinearEquiv.refl ℝ R2 : R2 ≃L[ℝ] R2) :
      R2 →L[ℝ] R2) univ (1 / 2 : ℝ≥0) := fun x _ y _ => by
  have := h.norm_sub_le p x y
  simp only [nearFwd, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
  have he : x + g p x - (y + g p y) - (x - y) = g p x - g p y := by abel
  rw [he]
  simpa using this

theorem surjective_fwd (p : P) : Function.Surjective (nearFwd g p) := by
  refine (h.approx p).surjective (Or.inr ?_)
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.nnNorm_id, inv_one]
  rw [← NNReal.coe_lt_coe]
  norm_num

theorem fwd_inv (p : P) (y : R2) : nearFwd g p (nearInv g p y) = y :=
  Function.invFun_eq (h.surjective_fwd p y)

theorem inv_fwd (p : P) (v : R2) : nearInv g p (nearFwd g p v) = v :=
  Function.leftInverse_invFun (h.injective_fwd p) v

theorem inv_eq_iff (p : P) (y v : R2) : nearInv g p y = v ↔ nearFwd g p v = y :=
  ⟨fun hv => hv ▸ h.fwd_inv p y, fun hv => hv ▸ h.inv_fwd p v⟩

/-- **Joint continuity of the inverse.** -/
theorem continuous_inv : Continuous (fun q : P × R2 => nearInv g q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, y₀⟩
  set v₀ := nearInv g p₀ y₀
  have hy₀ : y₀ = v₀ + g p₀ v₀ := (h.fwd_inv p₀ y₀).symm
  have key : ∀ q : P × R2, ‖nearInv g q.1 q.2 - v₀‖ ≤
      2 * (‖q.2 - y₀‖ + ‖g p₀ v₀ - g q.1 v₀‖) := fun q => by
    have h1 := h.norm_sub_le_two_mul q.1 (nearInv g q.1 q.2) v₀
    rw [h.fwd_inv] at h1
    have h2 : q.2 - nearFwd g q.1 v₀ = (q.2 - y₀) + (g p₀ v₀ - g q.1 v₀) := by
      rw [hy₀, nearFwd]; abel
    rw [h2] at h1
    exact h1.trans (by gcongr; exact norm_add_le _ _)
  have hc : Continuous fun q : P × R2 => 2 * (‖q.2 - y₀‖ + ‖g p₀ v₀ - g q.1 v₀‖) :=
    continuous_const.mul ((continuous_snd.sub continuous_const).norm.add
      (continuous_const.sub (h.smooth.continuous.comp
        (continuous_fst.prodMk continuous_const))).norm)
  have hlim : Tendsto (fun q : P × R2 => 2 * (‖q.2 - y₀‖ + ‖g p₀ v₀ - g q.1 v₀‖))
      (𝓝 (p₀, y₀)) (𝓝 0) := by
    have := hc.tendsto (p₀, y₀)
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) key hlim

theorem continuous_fwd_comp {X : Type*} [TopologicalSpace X] {a : X → P} {b : X → R2}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => nearFwd g (a x) (b x) :=
  h.continuous_fwd.comp (ha.prodMk hb)

theorem continuous_inv_comp {X : Type*} [TopologicalSpace X] {a : X → P} {b : X → R2}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => nearInv g (a x) (b x) :=
  h.continuous_inv.comp (ha.prodMk hb)

/-- The joint map `(p, v) ↦ (p, v + g p v)` as a homeomorphism. -/
noncomputable def jointHomeo : (P × R2) ≃ₜ (P × R2) where
  toFun q := (q.1, nearFwd g q.1 q.2)
  invFun q := (q.1, nearInv g q.1 q.2)
  left_inv q := by simp [h.inv_fwd]
  right_inv q := by simp [h.fwd_inv]
  continuous_toFun := continuous_fst.prodMk h.continuous_fwd
  continuous_invFun := continuous_fst.prodMk h.continuous_inv

/-- The partial derivative in `v` is the derivative restricted to the second factor. -/
theorem fderiv_slice (p : P) (v : R2) :
    fderiv ℝ (g p) v = (fderiv ℝ (fun q : P × R2 => g q.1 q.2) (p, v)).comp
      (ContinuousLinearMap.inr ℝ P R2) := by
  have hG : DifferentiableAt ℝ (fun q : P × R2 => g q.1 q.2) (p, v) :=
    (h.smooth.differentiable (by simp)) _
  exact (hG.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv

/-- The derivative of the joint map. -/
noncomputable def jointDeriv (q : P × R2) : (P × R2) →L[ℝ] (P × R2) :=
  (ContinuousLinearMap.fst ℝ P R2).prod
    (ContinuousLinearMap.snd ℝ P R2 + fderiv ℝ (fun q : P × R2 => g q.1 q.2) q)

omit h in
theorem hasFDerivAt_joint (hs : ContDiff ℝ ∞ (fun q : P × R2 => g q.1 q.2)) (q : P × R2) :
    HasFDerivAt (fun q : P × R2 => (q.1, nearFwd g q.1 q.2)) (jointDeriv (g := g) q) q := by
  have hG : DifferentiableAt ℝ (fun q : P × R2 => g q.1 q.2) q :=
    (hs.differentiable (by simp)) _
  exact (hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).add hG.hasFDerivAt)

theorem injective_jointDeriv (q : P × R2) : Function.Injective (jointDeriv (g := g) q) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have h1 : a = 0 := by
    have := congrArg Prod.fst hab
    simpa [jointDeriv] using this
  subst h1
  have h2 : b + fderiv ℝ (fun q : P × R2 => g q.1 q.2) q (0, b) = 0 := by
    have := congrArg Prod.snd hab
    simpa [jointDeriv] using this
  have h3 : fderiv ℝ (fun q : P × R2 => g q.1 q.2) q (0, b) = fderiv ℝ (g q.1) q.2 b := by
    rw [h.fderiv_slice q.1 q.2]
    rfl
  rw [h3] at h2
  have h4 : ‖fderiv ℝ (g q.1) q.2 b‖ ≤ 1 / 2 * ‖b‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h.lip _ _)
  have h5 : ‖b‖ = ‖fderiv ℝ (g q.1) q.2 b‖ := by
    calc ‖b‖ = ‖-(fderiv ℝ (g q.1) q.2 b)‖ := by rw [← eq_neg_of_add_eq_zero_left h2]
      _ = _ := norm_neg _
  have h6 : b = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg b])
  rw [h6]
  rfl

/-- The derivative of the joint map, as a continuous linear equivalence. -/
noncomputable def jointDerivEquiv (q : P × R2) : (P × R2) ≃L[ℝ] (P × R2) :=
  (LinearEquiv.ofInjectiveEndo (jointDeriv (g := g) q : (P × R2) →ₗ[ℝ] (P × R2))
    (h.injective_jointDeriv q)).toContinuousLinearEquiv

theorem coe_jointDerivEquiv (q : P × R2) :
    (h.jointDerivEquiv q : (P × R2) →L[ℝ] (P × R2)) = jointDeriv (g := g) q := by
  ext x <;> rfl

/-- **The inverse is jointly `C^∞`.** -/
theorem contDiff_joint_symm :
    ContDiff ℝ ∞ (fun q : P × R2 => (q.1, nearInv g q.1 q.2)) :=
  h.jointHomeo.contDiff_symm (f₀' := h.jointDerivEquiv)
    (fun a => by rw [coe_jointDerivEquiv]; exact hasFDerivAt_joint h.smooth a)
    (contDiff_fst.prodMk (contDiff_snd.add h.smooth))

theorem contDiff_inv : ContDiff ℝ ∞ (fun q : P × R2 => nearInv g q.1 q.2) :=
  contDiff_snd.comp h.contDiff_joint_symm

theorem contDiff_inv_slice (p : P) : ContDiff ℝ ∞ (nearInv g p) :=
  h.contDiff_inv.comp (contDiff_const.prodMk contDiff_id)

/-- `det DΦ(Φ⁻¹ y) · det DΦ⁻¹(y) = 1`. -/
theorem det_fderiv_fwd_mul_det_fderiv_inv (p : P) (y : R2) :
    (fderiv ℝ (nearFwd g p) (nearInv g p y)).det * (fderiv ℝ (nearInv g p) y).det = 1 := by
  have hc : nearFwd g p ∘ nearInv g p = id := funext fun y => h.fwd_inv p y
  have hd := fderiv_comp y ((h.contDiff_fwd p).differentiable (by simp) _)
    ((h.contDiff_inv_slice p).differentiable (by simp) y)
  rw [hc, fderiv_id] at hd
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  have : ((fderiv ℝ (nearFwd g p) (nearInv g p y) : R2 →ₗ[ℝ] R2) ∘ₗ
      (fderiv ℝ (nearInv g p) y : R2 →ₗ[ℝ] R2)) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun L : R2 →L[ℝ] R2 => L v) hd
    simpa using this.symm
  rw [this, LinearMap.det_id]

end NearId

end GenFactor

end TorusEoA

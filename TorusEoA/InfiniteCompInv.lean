import TorusEoA.InfiniteComp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Infinite forward compositions, part 2: inverse, determinant, equivariance, packaging

Milestone T6, round R3, helper B (`T6_DESIGN.md`, §1.3 items 2–3 and §4). Continues
`InfiniteComp.lean`, whose forward products `fwd k N = k (N-1) ∘ ⋯ ∘ k 0` converge to
`fwdLim k` under `NearIdSeq k c ℓ`.

Let `g n` be the inverse of `k n` (`NearIdInv k g c`, which also asks `c n ≤ 1/2`).

* **Backward products** `bwd g N = g 0 ∘ ⋯ ∘ g (N-1)` (the inverse of `fwd k N`, finer factors
  acting *first*). `k n - id` is `c n`-Lipschitz, so `g n` is `(1 + 2 c n)`-Lipschitz and `bwd g N`
  is `exp (∑' 2 c)`-Lipschitz (`dist_bwd_le_exp`). The increments are at most
  `c N · exp (∑' 2 c)`, so `bwd g N → bwdLim g` uniformly (`tendstoUniformly_bwd`), and the limit
  is Lipschitz (`dist_bwdLim_le`).
* `fwdLim_bwdLim`, `bwdLim_fwdLim`: the limits are inverse to each other (uniform convergence
  plus continuity of the limit, `TendstoUniformly.tendsto_comp`); `fwdLimHomeomorph`.
* `abs_det_fderiv_fwdLim`: `det D (fwdLim k) = lim det D (fwd k N)` (`tendsto_det_fderiv_fwd`), so
  `|det| = 1` passes to the limit (finite-dimensional `E`).
* `contDiff_bwdLim`: the inverse is `C²`, by `Homeomorph.contDiff_symm`, with the derivative
  inverted through `toContinuousLinearEquivOfDetNeZero`. No `C³` and no tail-first estimate.
* `continuous_fwdLim_param`, `continuous_bwdLim_param`: for factors `K ω n` jointly continuous in
  `(ω, x)` with `c`, `ℓ` uniform in `ω`, both limits are jointly continuous in `(ω, x)`
  (`continuous_inv_param` derives the continuity of the inverse factors).
* On `R2`: lattice equivariance `fwdLim_add_lat`, `bwdLim_add_lat`, and the packaging
  `fwdLimCM : ConservativeMap` of `fwdLim k ∘ h₀` with inverse `h₀⁻¹ ∘ bwdLim g`.
-/

open Filter Topology Set Finset

noncomputable section

namespace TorusEoA

namespace InfiniteComp

section Bwd

variable {E : Type*}

/-- The backward product `bwd g N = g 0 ∘ ⋯ ∘ g (N-1)`: `g (N-1)` acts first. -/
def bwd (g : ℕ → E → E) : ℕ → E → E
  | 0 => id
  | N + 1 => bwd g N ∘ g N

@[simp] lemma bwd_zero (g : ℕ → E → E) : bwd g 0 = id := rfl

lemma bwd_succ (g : ℕ → E → E) (N : ℕ) : bwd g (N + 1) = bwd g N ∘ g N := rfl

lemma fwd_bwd {k g : ℕ → E → E} (hkg : ∀ n y, k n (g n y) = y) (N : ℕ) (y : E) :
    fwd k N (bwd g N y) = y := by
  induction N generalizing y with
  | zero => rfl
  | succ N ih =>
    simp only [fwd_succ, bwd_succ, Function.comp_apply]
    rw [ih, hkg]

lemma bwd_fwd {k g : ℕ → E → E} (hgk : ∀ n x, g n (k n x) = x) (N : ℕ) (x : E) :
    bwd g N (fwd k N x) = x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    simp only [fwd_succ, bwd_succ, Function.comp_apply]
    rw [hgk, ih]

end Bwd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infinite backward composition `Q = lim_N bwd g N`. -/
def bwdLim (g : ℕ → E → E) : E → E := seqLim (bwd g)

/-- `g n` inverts `k n`, and the deviations are at most `1/2` (so `g n` is
`(1 + 2 c n)`-Lipschitz). -/
structure NearIdInv (k g : ℕ → E → E) (c : ℕ → ℝ) : Prop where
  left_inv : ∀ n x, g n (k n x) = x
  right_inv : ∀ n y, k n (g n y) = y
  c_le : ∀ n, c n ≤ 1 / 2

namespace NearIdSeq

variable {k g : ℕ → E → E} {c ℓ : ℕ → ℝ}

/-- `k n - id` is `c n`-Lipschitz (mean value inequality). -/
lemma norm_sub_sub_le (h : NearIdSeq k c ℓ) (n : ℕ) (x y : E) :
    ‖(k n x - x) - (k n y - y)‖ ≤ c n * dist x y := by
  have hd : Differentiable ℝ (k n - id) := (h.differentiable n).sub differentiable_id
  have hA : ∀ z, ‖fderiv ℝ (k n - id) z‖ ≤ c n := fun z => by
    rw [fderiv_sub (h.differentiable n z) differentiableAt_id, fderiv_id]
    exact h.dev n z
  have := dist_le_of_norm_fderiv_le hd hA x y
  rwa [dist_eq_norm, Pi.sub_apply, Pi.sub_apply, id, id] at this

/-- The inverse factor `g n` is `(1 + 2 c n)`-Lipschitz. -/
lemma dist_inv_le (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (n : ℕ) (y y' : E) :
    dist (g n y) (g n y') ≤ (1 + 2 * c n) * dist y y' := by
  set z := g n y
  set z' := g n y'
  have hy : y = k n z := (hI.right_inv n y).symm
  have hy' : y' = k n z' := (hI.right_inv n y').symm
  have key : (1 - c n) * dist z z' ≤ dist y y' := by
    rw [hy, hy', dist_eq_norm, dist_eq_norm]
    have e : k n z - k n z' = (z - z') + ((k n z - z) - (k n z' - z')) := by abel
    have h1 := h.norm_sub_sub_le n z z'
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (z - z') (-((k n z - z) - (k n z' - z')))
    rw [sub_neg_eq_add, ← e, norm_neg] at h2
    linarith
  have hc0 := h.c_nonneg n
  have hc1 := hI.c_le n
  have hd := dist_nonneg (x := z) (y := z')
  nlinarith [mul_nonneg hc0 hd, mul_nonneg (mul_nonneg hc0 hd) (by linarith : (0 : ℝ) ≤ 1 - 2 * c n)]

lemma dist_bwd_le (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (N : ℕ) (y y' : E) :
    dist (bwd g N y) (bwd g N y') ≤ (∏ n ∈ range N, (1 + 2 * c n)) * dist y y' := by
  induction N generalizing y y' with
  | zero => simp
  | succ N ih =>
    simp only [bwd_succ, Function.comp_apply, prod_range_succ]
    have h0 : 0 ≤ ∏ n ∈ range N, (1 + 2 * c n) :=
      prod_nonneg fun n _ => by linarith [h.c_nonneg n]
    calc _ ≤ (∏ n ∈ range N, (1 + 2 * c n)) * dist (g N y) (g N y') := ih _ _
      _ ≤ (∏ n ∈ range N, (1 + 2 * c n)) * ((1 + 2 * c N) * dist y y') :=
          mul_le_mul_of_nonneg_left (h.dist_inv_le hI N y y') h0
      _ = _ := by ring

/-- `bwd g N` is `exp (∑' 2 c)`-Lipschitz. -/
lemma dist_bwd_le_exp (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (N : ℕ) (y y' : E) :
    dist (bwd g N y) (bwd g N y') ≤ Real.exp (∑' n, 2 * c n) * dist y y' :=
  (h.dist_bwd_le hI N y y').trans (mul_le_mul_of_nonneg_right
    (prod_one_add_le_exp_tsum (fun n => by linarith [h.c_nonneg n])
      (h.summable_c.mul_left 2) N) dist_nonneg)

/-- One backward step moves points by at most `c N · exp (∑' 2 c)`. -/
lemma dist_bwd_succ_le (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (N : ℕ) (y : E) :
    dist (bwd g N y) (bwd g (N + 1) y) ≤ c N * Real.exp (∑' n, 2 * c n) := by
  rw [bwd_succ, Function.comp_apply]
  refine (h.dist_bwd_le_exp hI N y (g N y)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := h.disp N (g N y)
  rwa [hI.right_inv, ← dist_eq_norm] at this

variable [CompleteSpace E]

theorem tendsto_bwd (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (y : E) :
    Tendsto (fun N => bwd g N y) atTop (𝓝 (bwdLim g y)) :=
  tendsto_seqLim (h.summable_c.mul_right _) (h.dist_bwd_succ_le hI) y

/-- The backward products converge uniformly. -/
theorem tendstoUniformly_bwd (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) :
    TendstoUniformly (bwd g) (bwdLim g) atTop :=
  tendstoUniformly_seqLim (h.summable_c.mul_right _) (h.dist_bwd_succ_le hI)

/-- The inverse limit is `exp (∑' 2 c)`-Lipschitz. -/
theorem dist_bwdLim_le (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (y y' : E) :
    dist (bwdLim g y) (bwdLim g y') ≤ Real.exp (∑' n, 2 * c n) * dist y y' :=
  le_of_tendsto' ((h.tendsto_bwd hI y).dist (h.tendsto_bwd hI y')) fun N =>
    h.dist_bwd_le_exp hI N y y'

theorem continuous_bwdLim (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) :
    Continuous (bwdLim g) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, (Real.exp_pos (∑' n, 2 * c n)).le⟩)
    (h.dist_bwdLim_le hI)).continuous

theorem fwdLim_bwdLim (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (y : E) :
    fwdLim k (bwdLim g y) = y := by
  have := h.tendstoUniformly_fwd.tendsto_comp h.differentiable_fwdLim.continuous.continuousAt
    (h.tendsto_bwd hI y)
  simp only [fwd_bwd hI.right_inv] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem bwdLim_fwdLim (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (x : E) :
    bwdLim g (fwdLim k x) = x := by
  have := (h.tendstoUniformly_bwd hI).tendsto_comp (h.continuous_bwdLim hI).continuousAt
    (h.tendsto_fwd x)
  simp only [bwd_fwd hI.left_inv] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- The infinite forward composition as a homeomorphism, with inverse `bwdLim g`. -/
def fwdLimHomeomorph (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) : E ≃ₜ E where
  toFun := fwdLim k
  invFun := bwdLim g
  left_inv := h.bwdLim_fwdLim hI
  right_inv := h.fwdLim_bwdLim hI
  continuous_toFun := h.differentiable_fwdLim.continuous
  continuous_invFun := h.continuous_bwdLim hI

/-! ### Determinant and `C²` inverse (finite dimension) -/

/-- `det D (fwdLim k) = lim det D (fwd k N)`. -/
theorem tendsto_det_fderiv_fwd (h : NearIdSeq k c ℓ) (x : E) :
    Tendsto (fun N => (fderiv ℝ (fwd k N) x).det) atTop (𝓝 (fderiv ℝ (fwdLim k) x).det) := by
  rw [h.fderiv_fwdLim]
  exact (ContinuousLinearMap.continuous_det.tendsto _).comp (h.tendsto_fderiv_fwd x)

omit [CompleteSpace E] in
lemma abs_det_fderiv_fwd (h : NearIdSeq k c ℓ) (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1)
    (N : ℕ) (x : E) : |(fderiv ℝ (fwd k N) x).det| = 1 := by
  induction N generalizing x with
  | zero =>
    simp only [fwd_zero, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id, abs_one]
  | succ N ih =>
    rw [h.fderiv_fwd_succ]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have h1 := hdet N (fwd k N x)
    have h2 := ih x
    simp only [ContinuousLinearMap.det] at h1 h2
    rw [h1, h2, one_mul]

/-- **`|det| = 1` passes to the limit.** -/
theorem abs_det_fderiv_fwdLim (h : NearIdSeq k c ℓ)
    (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1) (x : E) :
    |(fderiv ℝ (fwdLim k) x).det| = 1 := by
  have := (h.tendsto_det_fderiv_fwd x).abs
  simp only [h.abs_det_fderiv_fwd hdet] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

/-- **The inverse limit is `C²`** (`Homeomorph.contDiff_symm`). -/
theorem contDiff_bwdLim [FiniteDimensional ℝ E] (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c)
    (hk : ∀ n, ContDiff ℝ 2 (k n)) (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1) :
    ContDiff ℝ 2 (bwdLim g) := by
  have hne : ∀ a, (fderiv ℝ (fwdLim k) a).det ≠ 0 := fun a hz => by
    have := h.abs_det_fderiv_fwdLim hdet a
    rw [hz, abs_zero] at this
    exact zero_ne_one this
  exact (h.fwdLimHomeomorph hI).contDiff_symm
    (f₀' := fun a => (fderiv ℝ (fwdLim k) a).toContinuousLinearEquivOfDetNeZero (hne a))
    (fun a => by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (h.differentiable_fwdLim a).hasFDerivAt)
    (h.contDiff_fwdLim hk)

/-! ### Joint continuity in a parameter (`T6_DESIGN.md` §1.3 item 3)

Factors `K ω n` depending on a parameter `ω`, jointly continuously in `(ω, x)`, with bounds
`c`, `ℓ` uniform in `ω`. The truncations converge uniformly in `(ω, x)`, so the limits are
jointly continuous. The continuity of the inverse factors is derived, not assumed. -/

section Param

variable {Ω : Type*} [TopologicalSpace Ω] {K G : Ω → ℕ → E → E} {c ℓ : ℕ → ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma continuous_fwd_param (hK : ∀ n, Continuous fun p : Ω × E => K p.1 n p.2) (N : ℕ) :
    Continuous fun p : Ω × E => fwd (K p.1) N p.2 := by
  induction N with
  | zero => exact continuous_snd
  | succ N ih => exact (hK N).comp (continuous_fst.prodMk ih)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma continuous_bwd_param (hG : ∀ n, Continuous fun p : Ω × E => G p.1 n p.2) (N : ℕ) :
    Continuous fun p : Ω × E => bwd (G p.1) N p.2 := by
  induction N with
  | zero => exact continuous_snd
  | succ N ih => exact ih.comp (continuous_fst.prodMk (hG N))

omit [CompleteSpace E] in
/-- The inverse factors depend jointly continuously on `(ω, y)`: by the Lipschitz bound,
`dist (G ω y) (G ω₀ y₀) ≤ (1 + 2c) (dist y y₀ + dist (K ω z₀) (K ω₀ z₀))` with `z₀ = G ω₀ y₀`. -/
lemma continuous_inv_param (hN : ∀ ω, NearIdSeq (K ω) c ℓ) (hI : ∀ ω, NearIdInv (K ω) (G ω) c)
    (hK : ∀ n, Continuous fun p : Ω × E => K p.1 n p.2) (n : ℕ) :
    Continuous fun p : Ω × E => G p.1 n p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ω₀, y₀⟩
  set z₀ := G ω₀ n y₀
  have hb : ∀ p : Ω × E, dist (G p.1 n p.2) z₀ ≤
      (1 + 2 * c n) * (dist p.2 y₀ + dist (K p.1 n z₀) (K ω₀ n z₀)) := fun p => by
    have e : z₀ = G p.1 n (K p.1 n z₀) := ((hI p.1).left_inv n z₀).symm
    have e' : y₀ = K ω₀ n z₀ := ((hI ω₀).right_inv n y₀).symm
    calc dist (G p.1 n p.2) z₀ ≤ dist (G p.1 n p.2) (G p.1 n y₀) + dist (G p.1 n y₀) z₀ :=
          dist_triangle _ _ _
      _ ≤ (1 + 2 * c n) * dist p.2 y₀ + (1 + 2 * c n) * dist y₀ (K p.1 n z₀) := by
          refine add_le_add ((hN p.1).dist_inv_le (hI p.1) n _ _) ?_
          conv_lhs => rw [e]
          exact (hN p.1).dist_inv_le (hI p.1) n _ _
      _ = _ := by rw [e', dist_comm (K ω₀ n z₀)]; ring
  have hc : Continuous fun p : Ω × E =>
      (1 + 2 * c n) * (dist p.2 y₀ + dist (K p.1 n z₀) (K ω₀ n z₀)) :=
    continuous_const.mul ((continuous_snd.dist continuous_const).add
      (((hK n).comp (continuous_fst.prodMk continuous_const)).dist continuous_const))
  have h0 := hc.tendsto (ω₀, y₀)
  simp only [dist_self, add_zero, mul_zero] at h0
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hb h0)

variable [Nonempty Ω]

/-- **Joint continuity of the forward limit** in `(ω, x)`. -/
theorem continuous_fwdLim_param (hN : ∀ ω, NearIdSeq (K ω) c ℓ)
    (hK : ∀ n, Continuous fun p : Ω × E => K p.1 n p.2) :
    Continuous fun p : Ω × E => fwdLim (K p.1) p.2 :=
  (tendstoUniformly_seqLim (F := fun N (p : Ω × E) => fwd (K p.1) N p.2)
      (hN (Classical.arbitrary Ω)).summable_c
      fun N p => (hN p.1).dist_fwd_succ_le N p.2).continuous
    (Frequently.of_forall fun N => continuous_fwd_param hK N)

/-- **Joint continuity of the inverse limit** in `(ω, y)`. -/
theorem continuous_bwdLim_param (hN : ∀ ω, NearIdSeq (K ω) c ℓ)
    (hI : ∀ ω, NearIdInv (K ω) (G ω) c) (hK : ∀ n, Continuous fun p : Ω × E => K p.1 n p.2) :
    Continuous fun p : Ω × E => bwdLim (G p.1) p.2 :=
  (tendstoUniformly_seqLim (F := fun N (p : Ω × E) => bwd (G p.1) N p.2)
      ((hN (Classical.arbitrary Ω)).summable_c.mul_right _)
      fun N p => (hN p.1).dist_bwd_succ_le (hI p.1) N p.2).continuous
    (Frequently.of_forall fun N => continuous_bwd_param (continuous_inv_param hN hI hK) N)

end Param

end NearIdSeq

/-! ### Lattice equivariance and packaging on `R2` -/

namespace NearIdSeq

variable {k g : ℕ → R2 → R2} {c ℓ : ℕ → ℝ}

lemma fwd_add_lat (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (N : ℕ) (x : R2)
    (m : Fin 2 → ℤ) : fwd k N (x + lat m) = fwd k N x + lat m := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => simp only [fwd_succ, Function.comp_apply, ih, hlat]

theorem fwdLim_add_lat (h : NearIdSeq k c ℓ) (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m)
    (x : R2) (m : Fin 2 → ℤ) : fwdLim k (x + lat m) = fwdLim k x + lat m := by
  have := h.tendsto_fwd (x + lat m)
  simp only [fwd_add_lat hlat] at this
  exact tendsto_nhds_unique this ((h.tendsto_fwd x).add_const _)

theorem bwdLim_add_lat (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c)
    (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (y : R2) (m : Fin 2 → ℤ) :
    bwdLim g (y + lat m) = bwdLim g y + lat m := by
  conv_lhs => rw [← h.fwdLim_bwdLim hI y, ← h.fwdLim_add_lat hlat]
  exact h.bwdLim_fwdLim hI _

/-- **Packaging.** `fwdLim k ∘ h₀` is a conservative map, with inverse `h₀⁻¹ ∘ bwdLim g` and the
lattice matrices of `h₀`. -/
def fwdLimCM (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c) (hk : ∀ n, ContDiff ℝ 2 (k n))
    (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1)
    (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (h₀ : ConservativeMap) :
    ConservativeMap where
  toFun := fwdLim k ∘ h₀.toFun
  invFun := h₀.invFun ∘ bwdLim g
  contDiff_toFun := (h.contDiff_fwdLim hk).comp h₀.contDiff_toFun
  contDiff_invFun := h₀.contDiff_invFun.comp (h.contDiff_bwdLim hI hk hdet)
  left_inv x := by simp only [Function.comp_apply, h.bwdLim_fwdLim hI, h₀.left_inv]
  right_inv y := by simp only [Function.comp_apply, h₀.right_inv, h.fwdLim_bwdLim hI]
  A := h₀.A
  B := h₀.B
  toFun_add_lat x n := by
    simp only [Function.comp_apply, h₀.toFun_add_lat, h.fwdLim_add_lat hlat]
  invFun_add_lat y n := by
    simp only [Function.comp_apply, h.bwdLim_add_lat hI hlat, h₀.invFun_add_lat]
  abs_det x := by
    have hP : DifferentiableAt ℝ (fwdLim k) (h₀.toFun x) := h.differentiable_fwdLim _
    have hf : DifferentiableAt ℝ h₀.toFun x :=
      (h₀.contDiff_toFun.differentiable (by norm_num)) _
    rw [fderiv_comp x hP hf]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have h1 := h.abs_det_fderiv_fwdLim hdet (h₀.toFun x)
    have h2 := h₀.abs_det x
    simp only [ContinuousLinearMap.det] at h1 h2
    rw [h1, h2, one_mul]

@[simp] lemma fwdLimCM_toFun (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c)
    (hk : ∀ n, ContDiff ℝ 2 (k n)) (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1)
    (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (h₀ : ConservativeMap) :
    (h.fwdLimCM hI hk hdet hlat h₀).toFun = fwdLim k ∘ h₀.toFun := rfl

@[simp] lemma fwdLimCM_invFun (h : NearIdSeq k c ℓ) (hI : NearIdInv k g c)
    (hk : ∀ n, ContDiff ℝ 2 (k n)) (hdet : ∀ n x, |(fderiv ℝ (k n) x).det| = 1)
    (hlat : ∀ n x m, k n (x + lat m) = k n x + lat m) (h₀ : ConservativeMap) :
    (h.fwdLimCM hI hk hdet hlat h₀).invFun = h₀.invFun ∘ bwdLim g := rfl

end NearIdSeq

end InfiniteComp

end TorusEoA

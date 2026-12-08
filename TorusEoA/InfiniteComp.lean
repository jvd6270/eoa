import TorusEoA.SecondDeriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Infinite forward compositions, part 1: the forward limit

Milestone T6, round R2, helper B (`T6_DESIGN.md`, §1.3 item 1 and §4). This file is abstract:
it works in any complete real normed space `E` (later `R2`).

Let `k n : E → E` be differentiable maps with summable deviation from the identity:
`‖k n x - x‖ ≤ c n`, `‖D k n x - I‖ ≤ c n`, `D k n` is `ℓ n`-Lipschitz, `∑ c < ∞`, `∑ ℓ < ∞`
(the hypothesis bundle `NearIdSeq`). The **forward products** are
`fwd k N = k (N-1) ∘ ⋯ ∘ k 0`: `k 0` acts first and the finer factors act last, the convention
of `compList` (`fwd_eq_compList`) and of the paper (L484–488).

Main results, with `A = exp (∑' c)` and `Λ = ∑' ℓ`:

* `NearIdSeq.tendstoUniformly_fwd`: `fwd k N → fwdLim k` uniformly;
* `NearIdSeq.tendstoUniformly_fderiv_fwd`: `D (fwd k N) → fwdLimDeriv k` uniformly;
* `NearIdSeq.hasFDerivAt_fwdLim`, `NearIdSeq.fderiv_fwdLim`: `D (fwdLim k) = fwdLimDeriv k`;
* `NearIdSeq.norm_fderiv_fwdLim_le` (`‖DP‖ ≤ A`), `NearIdSeq.norm_sub_fderiv_fwdLim_le`
  (`DP` is `A² Λ`-Lipschitz), `NearIdSeq.norm_fwdLim_sub_le` (`‖P x - x‖ ≤ ∑' c`),
  `NearIdSeq.norm_fderiv_fwdLim_sub_id_le` (`‖DP - I‖ ≤ A ∑' c`), `NearIdSeq.contDiff_one_fwdLim`;
* `NearIdSeq.fwdLim_eq_tail_comp`: the **tail identity** `P = P^{(≥N)} ∘ P_N`;
* `NearIdSeq.contDiff_fwdLim`: if moreover every `k n` is `C²`, then `D² (fwd k N)` converges
  uniformly (`tendstoUniformly_fderiv_fderiv_fwd`) and the limit is `C²`, with
  `D² P = fwdLimDeriv2 k` and `‖D² P‖ ≤ A² Λ` (`norm_fderiv_fderiv_fwdLim_le`). Only the `C²`
  regularity of the factors is used, not a bound on `D² k n` beyond `Lip (D k n) ≤ ℓ n`;
* distance to a precomposed `h₀` (design §3): `norm_fderiv_fwdLim_comp_sub_le`,
  `norm_fderiv_fderiv_fwdLim_comp_sub_le`.

The finite-stage bounds use the products `∏_{n<N} (1 + c n)` (`norm_fderiv_fwd_le`,
`norm_sub_fderiv_fwd_le`), which are at most `A` (`prod_one_add_le_exp_tsum`).
-/

open Filter Topology Set Finset

noncomputable section

namespace TorusEoA

namespace InfiniteComp

/-! ### Limits of sequences with summable increments -/

section Uniform

variable {α β : Type*} [MetricSpace β] [CompleteSpace β] [Nonempty β]

/-- The pointwise limit of a sequence of maps (junk value if the limit does not exist). -/
def seqLim (F : ℕ → α → β) (x : α) : β := limUnder atTop fun N => F N x

variable {F : ℕ → α → β} {d : ℕ → ℝ}

lemma tendsto_seqLim (hd : Summable d) (hF : ∀ n x, dist (F n x) (F (n + 1) x) ≤ d n) (x : α) :
    Tendsto (fun N => F N x) atTop (𝓝 (seqLim F x)) :=
  (cauchySeq_of_dist_le_of_summable d (fun n => hF n x) hd).tendsto_limUnder

lemma dist_seqLim_le (hd : Summable d) (hF : ∀ n x, dist (F n x) (F (n + 1) x) ≤ d n)
    (n : ℕ) (x : α) : dist (F n x) (seqLim F x) ≤ ∑' m, d (m + n) := by
  have := dist_le_tsum_of_dist_le_of_tendsto d (fun n => hF n x) hd (tendsto_seqLim hd hF x) n
  simpa only [add_comm n] using this

lemma dist_seqLim_le₀ (hd : Summable d) (hF : ∀ n x, dist (F n x) (F (n + 1) x) ≤ d n)
    (x : α) : dist (F 0 x) (seqLim F x) ≤ ∑' m, d m :=
  dist_le_tsum_of_dist_le_of_tendsto₀ d (fun n => hF n x) hd (tendsto_seqLim hd hF x)

/-- Summable increments, uniformly in `x`, give uniform convergence. -/
lemma tendstoUniformly_seqLim (hd : Summable d)
    (hF : ∀ n x, dist (F n x) (F (n + 1) x) ≤ d n) : TendstoUniformly F (seqLim F) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 (tendsto_sum_nat_add d)).2 ε hε] with n hn x
  rw [dist_comm]
  exact (dist_seqLim_le hd hF n x).trans_lt hn

end Uniform

/-! ### Forward products -/

section Fwd

variable {E : Type*}

/-- The forward product `fwd k N = k (N-1) ∘ ⋯ ∘ k 0`: `k 0` acts first, finer factors last. -/
def fwd (k : ℕ → E → E) : ℕ → E → E
  | 0 => id
  | N + 1 => k N ∘ fwd k N

@[simp] lemma fwd_zero (k : ℕ → E → E) : fwd k 0 = id := rfl

lemma fwd_succ (k : ℕ → E → E) (N : ℕ) : fwd k (N + 1) = k N ∘ fwd k N := rfl

/-- `fwd` is `compList` of the list `[k 0, …, k (N-1)]` (first element acts first). -/
lemma fwd_eq_compList (k : ℕ → E → E) (N : ℕ) : fwd k N = compList ((List.range N).map k) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.map_append, compList_append, ← ih]; rfl

/-- Splitting a forward product: `fwd k (M + N) = fwd (k (· + N)) M ∘ fwd k N`. -/
lemma fwd_add (k : ℕ → E → E) (N M : ℕ) :
    fwd k (M + N) = fwd (fun n => k (n + N)) M ∘ fwd k N := by
  induction M with
  | zero => rw [Nat.zero_add]; rfl
  | succ M ih => rw [Nat.add_right_comm, fwd_succ, ih, fwd_succ]; rfl

end Fwd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infinite forward composition `P = lim_N fwd k N`. -/
def fwdLim [CompleteSpace E] (k : ℕ → E → E) : E → E := seqLim (fwd k)

/-- The limit of the derivatives `D (fwd k N)`; it is `D (fwdLim k)` (`NearIdSeq.fderiv_fwdLim`). -/
def fwdLimDeriv [CompleteSpace E] (k : ℕ → E → E) : E → E →L[ℝ] E :=
  seqLim fun N => fderiv ℝ (fwd k N)

/-- Hypotheses on the factors: summable `C¹` deviation from the identity and summable Lipschitz
constants of the derivatives. -/
structure NearIdSeq (k : ℕ → E → E) (c ℓ : ℕ → ℝ) : Prop where
  differentiable : ∀ n, Differentiable ℝ (k n)
  disp : ∀ n x, ‖k n x - x‖ ≤ c n
  dev : ∀ n x, ‖fderiv ℝ (k n) x - ContinuousLinearMap.id ℝ E‖ ≤ c n
  lip : ∀ n x y, ‖fderiv ℝ (k n) x - fderiv ℝ (k n) y‖ ≤ ℓ n * dist x y
  ℓ_nonneg : ∀ n, 0 ≤ ℓ n
  summable_c : Summable c
  summable_ℓ : Summable ℓ

/-- `∏_{n<N} (1 + c n) ≤ exp (∑' c)` for nonnegative summable `c`. -/
lemma prod_one_add_le_exp_tsum {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hs : Summable c) (N : ℕ) :
    ∏ n ∈ range N, (1 + c n) ≤ Real.exp (∑' n, c n) := by
  calc ∏ n ∈ range N, (1 + c n) ≤ ∏ n ∈ range N, Real.exp (c n) :=
        Finset.prod_le_prod₀ (fun n _ => by linarith [hc n])
          (fun n _ => by linarith [Real.add_one_le_exp (c n)])
    _ = Real.exp (∑ n ∈ range N, c n) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n, c n) := Real.exp_le_exp.2 (hs.sum_le_tsum _ fun n _ => hc n)

lemma one_le_prod_one_add {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (N : ℕ) :
    1 ≤ ∏ n ∈ range N, (1 + c n) :=
  Finset.one_le_prod₀ fun n _ => by linarith [hc n]

namespace NearIdSeq

variable {k : ℕ → E → E} {c ℓ : ℕ → ℝ}

lemma c_nonneg (h : NearIdSeq k c ℓ) (n : ℕ) : 0 ≤ c n :=
  (norm_nonneg _).trans (h.disp n 0)

/-- The shifted sequence `k (· + N)` satisfies the same hypotheses. -/
lemma shift (h : NearIdSeq k c ℓ) (N : ℕ) :
    NearIdSeq (fun n => k (n + N)) (fun n => c (n + N)) (fun n => ℓ (n + N)) where
  differentiable _ := h.differentiable _
  disp _ := h.disp _
  dev _ := h.dev _
  lip _ := h.lip _
  ℓ_nonneg _ := h.ℓ_nonneg _
  summable_c := (summable_nat_add_iff N).2 h.summable_c
  summable_ℓ := (summable_nat_add_iff N).2 h.summable_ℓ

lemma norm_fderiv_le (h : NearIdSeq k c ℓ) (n : ℕ) (x : E) : ‖fderiv ℝ (k n) x‖ ≤ 1 + c n := by
  have e : fderiv ℝ (k n) x =
      (fderiv ℝ (k n) x - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [h.dev n x, ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)]

lemma differentiable_fwd (h : NearIdSeq k c ℓ) (N : ℕ) : Differentiable ℝ (fwd k N) := by
  induction N with
  | zero => exact differentiable_id
  | succ N ih => exact (h.differentiable N).comp ih

lemma fderiv_fwd_succ (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    fderiv ℝ (fwd k (N + 1)) x =
      (fderiv ℝ (k N) (fwd k N x)).comp (fderiv ℝ (fwd k N) x) := by
  rw [fwd_succ, fderiv_comp x (h.differentiable N _) (h.differentiable_fwd N x)]

/-- `C¹` bound for the finite products: `‖D (fwd k N)‖ ≤ ∏_{n<N} (1 + c n)`. -/
theorem norm_fderiv_fwd_le (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    ‖fderiv ℝ (fwd k N) x‖ ≤ ∏ n ∈ range N, (1 + c n) := by
  induction N generalizing x with
  | zero => simpa using ContinuousLinearMap.norm_id_le
  | succ N ih =>
    rw [h.fderiv_fwd_succ, prod_range_succ, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h.norm_fderiv_le N _) (ih x) (norm_nonneg _) (by linarith [h.c_nonneg N]))

lemma norm_fderiv_fwd_le_exp (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    ‖fderiv ℝ (fwd k N) x‖ ≤ Real.exp (∑' n, c n) :=
  (h.norm_fderiv_fwd_le N x).trans (prod_one_add_le_exp_tsum h.c_nonneg h.summable_c N)

/-- Lipschitz bound for the derivatives of the finite products:
`D (fwd k N)` is `(∏_{n<N} (1 + c n))² (∑_{n<N} ℓ n)`-Lipschitz. -/
theorem norm_sub_fderiv_fwd_le (h : NearIdSeq k c ℓ) (N : ℕ) (x y : E) :
    ‖fderiv ℝ (fwd k N) x - fderiv ℝ (fwd k N) y‖ ≤
      (∏ n ∈ range N, (1 + c n)) ^ 2 * (∑ n ∈ range N, ℓ n) * dist x y := by
  induction N generalizing x y with
  | zero => simp
  | succ N ih =>
    rw [fwd_succ]
    refine (norm_sub_fderiv_comp_le (h.differentiable N) (h.differentiable_fwd N)
      (h.ℓ_nonneg N) (h.norm_fderiv_le N) (h.norm_fderiv_fwd_le N) (h.lip N) ih x y).trans ?_
    rw [prod_range_succ, sum_range_succ]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    set a := ∏ n ∈ range N, (1 + c n)
    set s := ∑ n ∈ range N, ℓ n
    have hc := h.c_nonneg N
    have hℓ := h.ℓ_nonneg N
    have hs : 0 ≤ s := Finset.sum_nonneg fun n _ => h.ℓ_nonneg n
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have h1 : 1 + c N ≤ (1 + c N) ^ 2 := by nlinarith
    have h2 : 1 ≤ (1 + c N) ^ 2 := by nlinarith
    have e : (a * (1 + c N)) ^ 2 * (s + ℓ N) = (1 + c N) ^ 2 * (a ^ 2 * s) + (1 + c N) ^ 2 * a ^ 2 * ℓ N := by
      ring
    rw [e]
    have h3 : (1 + c N) * (a ^ 2 * s) ≤ (1 + c N) ^ 2 * (a ^ 2 * s) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg ha2 hs)
    have h4 : ℓ N * a ^ 2 ≤ (1 + c N) ^ 2 * a ^ 2 * ℓ N := by
      rw [mul_comm (ℓ N)]
      exact le_mul_of_one_le_left (mul_nonneg ha2 hℓ) h2 |>.trans_eq (by ring)
    linarith

/-- Uniform version of `norm_sub_fderiv_fwd_le`: `D (fwd k N)` is `exp (∑' c)² (∑' ℓ)`-Lipschitz. -/
lemma norm_sub_fderiv_fwd_le_exp (h : NearIdSeq k c ℓ) (N : ℕ) (x y : E) :
    ‖fderiv ℝ (fwd k N) x - fderiv ℝ (fwd k N) y‖ ≤
      Real.exp (∑' n, c n) ^ 2 * (∑' n, ℓ n) * dist x y := by
  refine (h.norm_sub_fderiv_fwd_le N x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have ha := prod_one_add_le_exp_tsum h.c_nonneg h.summable_c N
  have ha0 : 0 ≤ ∏ n ∈ range N, (1 + c n) := zero_le_one.trans (one_le_prod_one_add h.c_nonneg N)
  have hs := h.summable_ℓ.sum_le_tsum (range N) fun n _ => h.ℓ_nonneg n
  have hs0 : 0 ≤ ∑ n ∈ range N, ℓ n := Finset.sum_nonneg fun n _ => h.ℓ_nonneg n
  exact mul_le_mul (pow_le_pow_left₀ ha0 ha 2) hs hs0 (sq_nonneg _)

/-- One step moves points by at most `c N`. -/
lemma dist_fwd_succ_le (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    dist (fwd k N x) (fwd k (N + 1) x) ≤ c N := by
  rw [dist_comm, dist_eq_norm, fwd_succ]
  exact h.disp N _

/-- One step changes the derivative by at most `c N · exp (∑' c)`. -/
lemma dist_fderiv_fwd_succ_le (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    dist (fderiv ℝ (fwd k N) x) (fderiv ℝ (fwd k (N + 1)) x) ≤ c N * Real.exp (∑' n, c n) := by
  rw [dist_comm, dist_eq_norm, h.fderiv_fwd_succ]
  have e : (fderiv ℝ (k N) (fwd k N x)).comp (fderiv ℝ (fwd k N) x) - fderiv ℝ (fwd k N) x =
      (fderiv ℝ (k N) (fwd k N x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ (fwd k N) x) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h.dev N _) (h.norm_fderiv_fwd_le_exp N x) (norm_nonneg _) (h.c_nonneg N))

lemma summable_mul_exp (h : NearIdSeq k c ℓ) :
    Summable fun n => c n * Real.exp (∑' n, c n) :=
  h.summable_c.mul_right _

/-! ### The limit -/

variable [CompleteSpace E]

theorem tendsto_fwd (h : NearIdSeq k c ℓ) (x : E) :
    Tendsto (fun N => fwd k N x) atTop (𝓝 (fwdLim k x)) :=
  tendsto_seqLim h.summable_c h.dist_fwd_succ_le x

/-- **Item 1.** The forward products converge uniformly. -/
theorem tendstoUniformly_fwd (h : NearIdSeq k c ℓ) :
    TendstoUniformly (fwd k) (fwdLim k) atTop :=
  tendstoUniformly_seqLim h.summable_c h.dist_fwd_succ_le

/-- Rate of convergence: `dist (fwd k N x) (fwdLim k x) ≤ ∑' m, c (m + N)`. -/
theorem dist_fwd_fwdLim_le (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    dist (fwd k N x) (fwdLim k x) ≤ ∑' m, c (m + N) :=
  dist_seqLim_le h.summable_c h.dist_fwd_succ_le N x

theorem tendsto_fderiv_fwd (h : NearIdSeq k c ℓ) (x : E) :
    Tendsto (fun N => fderiv ℝ (fwd k N) x) atTop (𝓝 (fwdLimDeriv k x)) :=
  tendsto_seqLim h.summable_mul_exp h.dist_fderiv_fwd_succ_le x

/-- **Item 2.** The derivatives of the forward products converge uniformly. -/
theorem tendstoUniformly_fderiv_fwd (h : NearIdSeq k c ℓ) :
    TendstoUniformly (fun N => fderiv ℝ (fwd k N)) (fwdLimDeriv k) atTop :=
  tendstoUniformly_seqLim h.summable_mul_exp h.dist_fderiv_fwd_succ_le

/-- **Item 3.** The limit is differentiable, with derivative the limit of the derivatives. -/
theorem hasFDerivAt_fwdLim (h : NearIdSeq k c ℓ) (x : E) :
    HasFDerivAt (fwdLim k) (fwdLimDeriv k x) x :=
  hasFDerivAt_of_tendstoUniformly h.tendstoUniformly_fderiv_fwd
    (fun N y => (h.differentiable_fwd N y).hasFDerivAt) h.tendsto_fwd x

theorem differentiable_fwdLim (h : NearIdSeq k c ℓ) : Differentiable ℝ (fwdLim k) :=
  fun x => (h.hasFDerivAt_fwdLim x).differentiableAt

theorem fderiv_fwdLim (h : NearIdSeq k c ℓ) : fderiv ℝ (fwdLim k) = fwdLimDeriv k :=
  funext fun x => (h.hasFDerivAt_fwdLim x).fderiv

/-- **Item 4a.** `‖D (fwdLim k)‖ ≤ exp (∑' c)`, a bound for every `∏_{n<N} (1 + c n)`. -/
theorem norm_fderiv_fwdLim_le (h : NearIdSeq k c ℓ) (x : E) :
    ‖fderiv ℝ (fwdLim k) x‖ ≤ Real.exp (∑' n, c n) := by
  rw [h.fderiv_fwdLim]
  exact le_of_tendsto' (h.tendsto_fderiv_fwd x).norm fun N => h.norm_fderiv_fwd_le_exp N x

/-- **Item 4b.** `D (fwdLim k)` is `exp (∑' c)² (∑' ℓ)`-Lipschitz. -/
theorem norm_sub_fderiv_fwdLim_le (h : NearIdSeq k c ℓ) (x y : E) :
    ‖fderiv ℝ (fwdLim k) x - fderiv ℝ (fwdLim k) y‖ ≤
      Real.exp (∑' n, c n) ^ 2 * (∑' n, ℓ n) * dist x y := by
  rw [h.fderiv_fwdLim]
  exact le_of_tendsto' ((h.tendsto_fderiv_fwd x).sub (h.tendsto_fderiv_fwd y)).norm fun N =>
    h.norm_sub_fderiv_fwd_le_exp N x y

/-- **Item 4c.** `‖fwdLim k x - x‖ ≤ ∑' c`. -/
theorem norm_fwdLim_sub_le (h : NearIdSeq k c ℓ) (x : E) : ‖fwdLim k x - x‖ ≤ ∑' n, c n := by
  rw [← dist_eq_norm, dist_comm]
  exact dist_seqLim_le₀ h.summable_c h.dist_fwd_succ_le x

/-- `‖D (fwdLim k) - I‖ ≤ exp (∑' c) · ∑' c` (the `C¹` distance to the identity). -/
theorem norm_fderiv_fwdLim_sub_id_le (h : NearIdSeq k c ℓ) (x : E) :
    ‖fderiv ℝ (fwdLim k) x - ContinuousLinearMap.id ℝ E‖ ≤
      Real.exp (∑' n, c n) * ∑' n, c n := by
  rw [h.fderiv_fwdLim, ← dist_eq_norm, dist_comm]
  have := dist_seqLim_le₀ h.summable_mul_exp h.dist_fderiv_fwd_succ_le x
  simp only [fwd_zero, fderiv_id] at this
  rw [tsum_mul_right, mul_comm] at this
  exact this

theorem continuous_fderiv_fwdLim (h : NearIdSeq k c ℓ) : Continuous (fderiv ℝ (fwdLim k)) := by
  set L := Real.exp (∑' n, c n) ^ 2 * (∑' n, ℓ n)
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (tsum_nonneg h.ℓ_nonneg)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => ?_).continuous
  rw [dist_eq_norm]
  exact h.norm_sub_fderiv_fwdLim_le x y

theorem contDiff_one_fwdLim (h : NearIdSeq k c ℓ) : ContDiff ℝ 1 (fwdLim k) :=
  contDiff_one_iff_fderiv.2 ⟨h.differentiable_fwdLim, h.continuous_fderiv_fwdLim⟩

/-- **Item 5: the tail identity** `P = P^{(≥N)} ∘ P_N`, where `P^{(≥N)}` is the infinite forward
composition of the shifted sequence `k (· + N)`. -/
theorem fwdLim_eq_tail_comp (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    fwdLim k x = fwdLim (fun n => k (n + N)) (fwd k N x) := by
  have h1 : Tendsto (fun M => fwd k (M + N) x) atTop (𝓝 (fwdLim k x)) :=
    (h.tendsto_fwd x).comp (tendsto_add_atTop_nat N)
  have e : (fun M => fwd k (M + N) x) = fun M => fwd (fun n => k (n + N)) M (fwd k N x) :=
    funext fun M => by rw [fwd_add]; rfl
  rw [e] at h1
  exact tendsto_nhds_unique h1 ((h.shift N).tendsto_fwd (fwd k N x))

/-! ### Second derivatives: the limit is `C²` when the factors are -/

/-- **Uniform `C²` bound** for the limit (no `C²` hypothesis needed):
`‖D² (fwdLim k)‖ ≤ exp (∑' c)² ∑' ℓ`. -/
theorem norm_fderiv_fderiv_fwdLim_le (h : NearIdSeq k c ℓ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fwdLim k)) x‖ ≤ Real.exp (∑' n, c n) ^ 2 * ∑' n, ℓ n :=
  norm_fderiv_fderiv_le_of_lip (mul_nonneg (sq_nonneg _) (tsum_nonneg h.ℓ_nonneg))
    h.norm_sub_fderiv_fwdLim_le x

omit [CompleteSpace E] in
lemma norm_fderiv_fderiv_fwd_le (h : NearIdSeq k c ℓ) (N : ℕ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fwd k N)) x‖ ≤ Real.exp (∑' n, c n) ^ 2 * ∑' n, ℓ n :=
  norm_fderiv_fderiv_le_of_lip (mul_nonneg (sq_nonneg _) (tsum_nonneg h.ℓ_nonneg))
    (h.norm_sub_fderiv_fwd_le_exp N) x

omit [CompleteSpace E] in
lemma contDiff_fwd (hk : ∀ n, ContDiff ℝ 2 (k n)) (N : ℕ) : ContDiff ℝ 2 (fwd k N) := by
  induction N with
  | zero => exact contDiff_id
  | succ N ih => exact (hk N).comp ih

omit [CompleteSpace E] in
lemma differentiable_fderiv_fwd (hk : ∀ n, ContDiff ℝ 2 (k n)) (N : ℕ) :
    Differentiable ℝ (fderiv ℝ (fwd k N)) :=
  ((contDiff_fwd hk N).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

omit [CompleteSpace E] in
lemma continuous_fderiv_fderiv_fwd (hk : ∀ n, ContDiff ℝ 2 (k n)) (N : ℕ) :
    Continuous (fderiv ℝ (fderiv ℝ (fwd k N))) :=
  ((contDiff_fwd hk N).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

omit [CompleteSpace E] in
/-- One step changes the second derivative by at most `c N · B + ℓ N · A²`, where
`A = exp (∑' c)` and `B = A² ∑' ℓ`. -/
lemma dist_fderiv_fderiv_fwd_succ_le (h : NearIdSeq k c ℓ) (hk : ∀ n, ContDiff ℝ 2 (k n))
    (N : ℕ) (x : E) :
    dist (fderiv ℝ (fderiv ℝ (fwd k N)) x) (fderiv ℝ (fderiv ℝ (fwd k (N + 1))) x) ≤
      c N * (Real.exp (∑' n, c n) ^ 2 * ∑' n, ℓ n) + ℓ N * Real.exp (∑' n, c n) ^ 2 := by
  rw [dist_comm, dist_eq_norm, fwd_succ,
    (hasFDerivAt_fderiv_comp (hk N) (contDiff_fwd hk N) x).fderiv]
  have hP : ‖fderiv ℝ (k N) (fwd k N x) - ContinuousLinearMap.id ℝ E‖ ≤ c N := h.dev N _
  have hQ : ‖fderiv ℝ (fwd k N) x‖ ≤ Real.exp (∑' n, c n) := h.norm_fderiv_fwd_le_exp N x
  have hP' : ‖fderiv ℝ (fderiv ℝ (k N)) (fwd k N x)‖ ≤ ℓ N :=
    norm_fderiv_fderiv_le_of_lip (h.ℓ_nonneg N) (h.lip N) _
  have hQ' := h.norm_fderiv_fderiv_fwd_le N x
  set A := Real.exp (∑' n, c n)
  set B := A ^ 2 * ∑' n, ℓ n
  set P := fderiv ℝ (k N) (fwd k N x)
  set Q := fderiv ℝ (fwd k N) x
  set P' := fderiv ℝ (fderiv ℝ (k N)) (fwd k N x)
  set Q' := fderiv ℝ (fderiv ℝ (fwd k N)) x
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (tsum_nonneg h.ℓ_nonneg)
  have hc := h.c_nonneg N
  have hℓ := h.ℓ_nonneg N
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg hc hB) (mul_nonneg hℓ (sq_nonneg A))) fun v => ?_
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  have e : P.comp (Q' v) + (P' (Q v)).comp Q - Q' v =
      (P - ContinuousLinearMap.id ℝ E).comp (Q' v) + (P' (Q v)).comp Q := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]; abel
  rw [e]
  have h1 : ‖(P - ContinuousLinearMap.id ℝ E).comp (Q' v)‖ ≤ c N * (B * ‖v‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hP ((Q'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hQ' (norm_nonneg v)))
        (norm_nonneg _) hc)
  have h2 : ‖(P' (Q v)).comp Q‖ ≤ ℓ N * (A * ‖v‖) * A := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((P'.le_opNorm _).trans (mul_le_mul hP' ((Q.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg v))) (norm_nonneg _) hℓ)) hQ (norm_nonneg _)
        (mul_nonneg hℓ (mul_nonneg hA (norm_nonneg v))))
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ c N * (B * ‖v‖) + ℓ N * (A * ‖v‖) * A := add_le_add h1 h2
    _ = (c N * B + ℓ N * A ^ 2) * ‖v‖ := by ring

/-- The limit of the second derivatives `D² (fwd k N)`; it is `D² (fwdLim k)` when the factors
are `C²` (`NearIdSeq.fderiv_fderiv_fwdLim`). -/
def _root_.TorusEoA.InfiniteComp.fwdLimDeriv2 (k : ℕ → E → E) : E → E →L[ℝ] E →L[ℝ] E :=
  seqLim fun N => fderiv ℝ (fderiv ℝ (fwd k N))

/-- The second derivatives of the forward products converge uniformly. -/
theorem tendstoUniformly_fderiv_fderiv_fwd (h : NearIdSeq k c ℓ) (hk : ∀ n, ContDiff ℝ 2 (k n)) :
    TendstoUniformly (fun N => fderiv ℝ (fderiv ℝ (fwd k N))) (fwdLimDeriv2 k) atTop :=
  tendstoUniformly_seqLim ((h.summable_c.mul_right _).add (h.summable_ℓ.mul_right _))
    (h.dist_fderiv_fderiv_fwd_succ_le hk)

theorem hasFDerivAt_fwdLimDeriv (h : NearIdSeq k c ℓ) (hk : ∀ n, ContDiff ℝ 2 (k n)) (x : E) :
    HasFDerivAt (fwdLimDeriv k) (fwdLimDeriv2 k x) x :=
  hasFDerivAt_of_tendstoUniformly (h.tendstoUniformly_fderiv_fderiv_fwd hk)
    (fun N y => (differentiable_fderiv_fwd hk N y).hasFDerivAt) h.tendsto_fderiv_fwd x

theorem fderiv_fderiv_fwdLim (h : NearIdSeq k c ℓ) (hk : ∀ n, ContDiff ℝ 2 (k n)) :
    fderiv ℝ (fderiv ℝ (fwdLim k)) = fwdLimDeriv2 k := by
  rw [h.fderiv_fwdLim]
  exact funext fun x => (h.hasFDerivAt_fwdLimDeriv hk x).fderiv

/-- **The limit is `C²`** when the factors are. -/
theorem contDiff_fwdLim (h : NearIdSeq k c ℓ) (hk : ∀ n, ContDiff ℝ 2 (k n)) :
    ContDiff ℝ 2 (fwdLim k) := by
  have hc : Continuous (fwdLimDeriv2 k) :=
    (h.tendstoUniformly_fderiv_fderiv_fwd hk).continuous
      (Frequently.of_forall fun N => continuous_fderiv_fderiv_fwd hk N)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨h.differentiable_fwdLim, by simp, ?_⟩
  rw [contDiff_one_iff_fderiv, h.fderiv_fderiv_fwdLim hk]
  refine ⟨?_, hc⟩
  rw [h.fderiv_fwdLim]
  exact fun x => (h.hasFDerivAt_fwdLimDeriv hk x).differentiableAt

/-! ### Distance to a precomposed map `h₀` (`T6_DESIGN.md` §1.3 item 3 and §3)

The generator is `fwdLim k ∘ h₀`. The `C⁰` distance is `norm_fwdLim_sub_le` at `h₀ x`. -/

/-- `C¹` distance: `‖D (P ∘ h₀) - D h₀‖ ≤ exp (∑' c) (∑' c) ‖D h₀‖`. -/
theorem norm_fderiv_fwdLim_comp_sub_le (h : NearIdSeq k c ℓ) {h₀ : E → E} {x : E}
    (hh₀ : DifferentiableAt ℝ h₀ x) :
    ‖fderiv ℝ (fwdLim k ∘ h₀) x - fderiv ℝ h₀ x‖ ≤
      Real.exp (∑' n, c n) * (∑' n, c n) * ‖fderiv ℝ h₀ x‖ := by
  rw [fderiv_comp x (h.differentiable_fwdLim _) hh₀]
  have e : (fderiv ℝ (fwdLim k) (h₀ x)).comp (fderiv ℝ h₀ x) - fderiv ℝ h₀ x =
      (fderiv ℝ (fwdLim k) (h₀ x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ h₀ x) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_fderiv_fwdLim_sub_id_le _) (norm_nonneg _))

/-- `C²` distance: `‖D² (P ∘ h₀) - D² h₀‖ ≤ exp (∑' c)² (∑' ℓ) ‖D h₀‖² + exp (∑' c) (∑' c) ‖D² h₀‖`,
from `D² (P ∘ h₀) - D² h₀ = D² P (h₀) [D h₀ ·, D h₀ ·] + (D P (h₀) - I) D² h₀`. -/
theorem norm_fderiv_fderiv_fwdLim_comp_sub_le (h : NearIdSeq k c ℓ)
    (hk : ∀ n, ContDiff ℝ 2 (k n)) {h₀ : E → E} (hh₀ : ContDiff ℝ 2 h₀) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fwdLim k ∘ h₀)) x - fderiv ℝ (fderiv ℝ h₀) x‖ ≤
      Real.exp (∑' n, c n) ^ 2 * (∑' n, ℓ n) * ‖fderiv ℝ h₀ x‖ ^ 2 +
        Real.exp (∑' n, c n) * (∑' n, c n) * ‖fderiv ℝ (fderiv ℝ h₀) x‖ := by
  rw [(hasFDerivAt_fderiv_comp (h.contDiff_fwdLim hk) hh₀ x).fderiv]
  have hP := h.norm_fderiv_fwdLim_sub_id_le (h₀ x)
  have hP' := h.norm_fderiv_fderiv_fwdLim_le (h₀ x)
  set A := Real.exp (∑' n, c n)
  set S := ∑' n, c n
  set B := A ^ 2 * ∑' n, ℓ n
  set P := fderiv ℝ (fwdLim k) (h₀ x)
  set Q := fderiv ℝ h₀ x
  set P' := fderiv ℝ (fderiv ℝ (fwdLim k)) (h₀ x)
  set Q' := fderiv ℝ (fderiv ℝ h₀) x
  have hAS : 0 ≤ A * S := mul_nonneg (Real.exp_pos _).le (tsum_nonneg h.c_nonneg)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (tsum_nonneg h.ℓ_nonneg)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have e : P.comp (Q' v) + (P' (Q v)).comp Q - Q' v =
      (P - ContinuousLinearMap.id ℝ E).comp (Q' v) + (P' (Q v)).comp Q := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]; abel
  rw [e]
  have h1 : ‖(P - ContinuousLinearMap.id ℝ E).comp (Q' v)‖ ≤ A * S * (‖Q'‖ * ‖v‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hP (Q'.le_opNorm v) (norm_nonneg _) hAS)
  have h2 : ‖(P' (Q v)).comp Q‖ ≤ B * (‖Q‖ * ‖v‖) * ‖Q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((P'.le_opNorm _).trans (mul_le_mul hP' (Q.le_opNorm v) (norm_nonneg _) hB))
      (norm_nonneg _))
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ A * S * (‖Q'‖ * ‖v‖) + B * (‖Q‖ * ‖v‖) * ‖Q‖ := add_le_add h1 h2
    _ = (B * ‖Q‖ ^ 2 + A * S * ‖Q'‖) * ‖v‖ := by ring

end NearIdSeq

end InfiniteComp

end TorusEoA

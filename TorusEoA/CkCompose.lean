import TorusEoA.Regularity
import TorusEoA.InfiniteComp
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform `C^K` bounds for finite compositions of near-identity maps

Density in the class `C^r` (`Regularity.lean`) goes through the finite truncations
`G_N = P_N ∘ F₀` of the random perturbation, where `P_N = InfiniteComp.fwd k N = k (N-1) ∘ ⋯ ∘ k 0`.
This file gives the `C^K` estimates, uniform in `N`, for every finite `K`. Everything except the
bridge is stated on a general real normed space.

## Main results

* `CkCompose.norm_iteratedFDeriv_fwd_sub_le`: if every `k n` is `C^K` with
  `‖D^j (k n - id)‖ ≤ c n` for `0 ≤ j ≤ K`, the partial sums of `c` are `≤ σ`, and
  `K! 2^K σ ≤ 1`, then `‖D^j (P_N - id)‖ ≤ K! 2^K ∑_{n<N} c n` for `1 ≤ j ≤ K` and all `N`;
* `CkCompose.norm_iteratedFDeriv_fwd_le_two`: under the same hypotheses `‖D^j P_N‖ ≤ 2`;
* `CkCompose.norm_fwd_sub_le`: `‖P_N x - x‖ ≤ ∑_{n<N} c n`;
* `CkCompose.norm_iteratedFDeriv_fwd_sub_le_all`: `‖D^j (P_N - id)‖ ≤ K! 2^K σ` for `0 ≤ j ≤ K`;
* `CkCompose.norm_iteratedFDeriv_comp_sub_le`: if `‖D^i F₀‖ ≤ M` (`1 ≤ i ≤ K`) and
  `‖D^j (P - id)‖ ≤ η` (`0 ≤ j ≤ K`), then `‖D^j (P ∘ F₀ - F₀)‖ ≤ j! η max(1, M)^j`;
  `CkCompose.norm_comp_sub_le`: `‖P (F₀ x) - F₀ x‖ ≤ η`;
* `CkCompose.ckClose_of_eq_comp`: the bridge: `g = P ∘ f` gives `CkClose K δ f g` once
  `K! η max(1, M)^K < δ` and `η < δ`; `CkCompose.ckClose_fwd_comp` specializes it to `P = P_N`;
* `ConservativeMap.exists_Ck_bound`, `ConservativeMap.IsOfClass.exists_Ck_bound`: finite sup
  bounds on `‖D^i h‖`, `1 ≤ i ≤ K`, for a conservative map of class `C^K` (periodicity of the
  derivatives, `ConservativeMap.iteratedFDeriv_add_lat`, and compactness of `[0,1]²`).

The induction writes `P_{N+1} - id = (P_N - id) + (k N - id) ∘ P_N` and bounds the increment by
Mathlib's Faà di Bruno estimate `norm_iteratedFDeriv_comp_le`.
-/

open scoped ContDiff Nat

namespace TorusEoA

namespace CkCompose

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `‖D^j id‖ ≤ 1` for `j ≥ 1` (`D id = I`, and `D^j id = 0` for `j ≥ 2`). -/
lemma norm_iteratedFDeriv_id_le {j : ℕ} (hj : 1 ≤ j) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E => y) x‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (fun y : E => y) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun _ => fderiv_fun_id
  rw [hfd]
  rcases m with _ | m
  · rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- `‖D^j P‖ ≤ 1 + ‖D^j (P - id)‖` for `1 ≤ j ≤ K`. -/
lemma norm_iteratedFDeriv_le_one_add {K : ℕ} {P : E → E} (hP : ContDiff ℝ K P) {j : ℕ}
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ j P x‖ ≤ 1 + ‖iteratedFDeriv ℝ j (fun y => P y - y) x‖ := by
  have hPj : ContDiffAt ℝ j P x := (hP.of_le (by exact_mod_cast hjK)).contDiffAt
  rw [fun_iteratedFDeriv_sub_apply (g := fun y : E => y) hPj contDiffAt_id]
  calc ‖iteratedFDeriv ℝ j P x‖
      = ‖iteratedFDeriv ℝ j (fun y : E => y) x +
          (iteratedFDeriv ℝ j P x - iteratedFDeriv ℝ j (fun y : E => y) x)‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_iteratedFDeriv_id_le hj1 x)

/-- Finite forward compositions of `C^K` maps are `C^K`. -/
lemma contDiff_fwd {K : ℕ∞ω} {k : ℕ → E → E} (hk : ∀ n, ContDiff ℝ K (k n)) (N : ℕ) :
    ContDiff ℝ K (InfiniteComp.fwd k N) := by
  induction N with
  | zero => exact contDiff_id
  | succ N ih => exact (hk N).comp ih

omit [NormedSpace ℝ E] in
/-- **Zeroth order:** `‖P_N x - x‖ ≤ ∑_{n<N} c n`. -/
theorem norm_fwd_sub_le {k : ℕ → E → E} {c : ℕ → ℝ} (hkc : ∀ n x, ‖k n x - x‖ ≤ c n)
    (N : ℕ) (x : E) : ‖InfiniteComp.fwd k N x - x‖ ≤ ∑ n ∈ Finset.range N, c n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, InfiniteComp.fwd_succ, Function.comp_apply]
    calc ‖k N (InfiniteComp.fwd k N x) - x‖
        = ‖(InfiniteComp.fwd k N x - x) +
            (k N (InfiniteComp.fwd k N x) - InfiniteComp.fwd k N x)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih (hkc _ _))

/-- Partial sums of a nonnegative summable sequence are bounded by any bound on its sum; this
converts `∑' n, c n ≤ σ` into the partial-sum hypothesis used below. -/
lemma sum_range_le_of_tsum_le {c : ℕ → ℝ} {σ : ℝ} (hc0 : ∀ n, 0 ≤ c n) (hs : Summable c)
    (h : ∑' n, c n ≤ σ) (N : ℕ) : ∑ n ∈ Finset.range N, c n ≤ σ :=
  (hs.sum_le_tsum (Finset.range N) (fun n _ => hc0 n)).trans h

/-- **Uniform `C^K` bounds for finite compositions (derivatives of `P_N - id`).** If every `k n`
is `C^K` with `‖D^j (k n - id)‖ ≤ c n` for `0 ≤ j ≤ K`, and the partial sums of `c` are at most `σ`
with `K! 2^K σ ≤ 1`, then `‖D^j (P_N - id)‖ ≤ K! 2^K ∑_{n<N} c n` for `1 ≤ j ≤ K`, uniformly in `N`.
The proof writes `P_{N+1} - id = (P_N - id) + (k N - id) ∘ P_N` and bounds the increment by Faà di
Bruno (`norm_iteratedFDeriv_comp_le`), using `‖D^i P_N‖ ≤ 2` from the induction hypothesis. -/
theorem norm_iteratedFDeriv_fwd_sub_le {K : ℕ} {k : ℕ → E → E} {c : ℕ → ℝ} {σ : ℝ}
    (hk : ∀ n, ContDiff ℝ K (k n))
    (hkc : ∀ n j, j ≤ K → ∀ x, ‖iteratedFDeriv ℝ j (fun y => k n y - y) x‖ ≤ c n)
    (hσ : ∀ N, ∑ n ∈ Finset.range N, c n ≤ σ) (hσK : (K ! * 2 ^ K : ℝ) * σ ≤ 1) (N : ℕ) :
    ∀ j, 1 ≤ j → j ≤ K → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => InfiniteComp.fwd k N y - y) x‖ ≤
        K ! * 2 ^ K * ∑ n ∈ Finset.range N, c n := by
  have hc0 : ∀ n, 0 ≤ c n := fun n => (norm_nonneg _).trans (hkc n 0 (Nat.zero_le _) 0)
  induction N with
  | zero =>
    intro j hj1 _ x
    have h0 : (fun y => InfiniteComp.fwd k 0 y - y) = fun _ => (0 : E) := by funext y; simp
    rw [h0, iteratedFDeriv_const_of_ne (by omega)]
    simp
  | succ N ih =>
    intro j hj1 hjK x
    set P := InfiniteComp.fwd k N with hPdef
    have hjK' : (j : ℕ∞ω) ≤ K := by exact_mod_cast hjK
    have hP : ContDiff ℝ K P := contDiff_fwd hk N
    have hv : ContDiff ℝ K (fun y => k N y - y) := (hk N).sub contDiff_id
    have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i P x‖ ≤ 2 ^ i := by
      intro i hi1 hij
      have h1 := norm_iteratedFDeriv_le_one_add hP hi1 (hij.trans hjK) x
      have h2 := ih i hi1 (hij.trans hjK) x
      have h3 : (K ! * 2 ^ K : ℝ) * ∑ n ∈ Finset.range N, c n ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hσ N) (by positivity)).trans hσK
      have h4 : (2 : ℝ) ≤ 2 ^ i := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi1
      linarith
    have hcomp := norm_iteratedFDeriv_comp_le hv hP hjK' x (C := c N) (D := 2)
      (fun i hi => hkc N i (hi.trans hjK) (P x)) hD
    have hsplit : (fun y => InfiniteComp.fwd k (N + 1) y - y) =
        fun y => (P y - y) + ((fun y => k N y - y) ∘ P) y := by
      funext y; simp only [InfiniteComp.fwd_succ, Function.comp_apply, hPdef]; abel
    rw [hsplit, fun_iteratedFDeriv_add_apply (f := fun y => P y - y)
      (g := (fun y => k N y - y) ∘ P) ((hP.sub contDiff_id).of_le hjK').contDiffAt
      ((hv.comp hP).of_le hjK').contDiffAt, Finset.sum_range_succ]
    have hf : (j ! : ℝ) ≤ K ! := by exact_mod_cast Nat.factorial_le hjK
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hjK
    have hinc : (j ! : ℝ) * c N * 2 ^ j ≤ K ! * 2 ^ K * c N := by
      calc (j ! : ℝ) * c N * 2 ^ j = c N * (j ! * 2 ^ j) := by ring
        _ ≤ c N * (K ! * 2 ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hf h2 (by positivity) (by positivity)) (hc0 N)
        _ = K ! * 2 ^ K * c N := by ring
    calc _ ≤ ‖iteratedFDeriv ℝ j (fun y => P y - y) x‖ +
          ‖iteratedFDeriv ℝ j ((fun y => k N y - y) ∘ P) x‖ := norm_add_le _ _
      _ ≤ K ! * 2 ^ K * ∑ n ∈ Finset.range N, c n + K ! * 2 ^ K * c N :=
          add_le_add (ih j hj1 hjK x) (hcomp.trans hinc)
      _ = _ := by ring

/-- **Uniform `C^K` bounds for finite compositions: `‖D^j P_N‖ ≤ 2`** for `1 ≤ j ≤ K`, all `N`. -/
theorem norm_iteratedFDeriv_fwd_le_two {K : ℕ} {k : ℕ → E → E} {c : ℕ → ℝ} {σ : ℝ}
    (hk : ∀ n, ContDiff ℝ K (k n))
    (hkc : ∀ n j, j ≤ K → ∀ x, ‖iteratedFDeriv ℝ j (fun y => k n y - y) x‖ ≤ c n)
    (hσ : ∀ N, ∑ n ∈ Finset.range N, c n ≤ σ) (hσK : (K ! * 2 ^ K : ℝ) * σ ≤ 1) (N : ℕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ j (InfiniteComp.fwd k N) x‖ ≤ 2 := by
  have h1 := norm_iteratedFDeriv_le_one_add (contDiff_fwd hk N) hj1 hjK x
  have h2 := norm_iteratedFDeriv_fwd_sub_le hk hkc hσ hσK N j hj1 hjK x
  have h3 : (K ! * 2 ^ K : ℝ) * ∑ n ∈ Finset.range N, c n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hσ N) (by positivity)).trans hσK
  linarith

/-- **All orders `0 ≤ j ≤ K` at once:** `‖D^j (P_N - id)‖ ≤ K! 2^K σ`, uniformly in `N`. -/
theorem norm_iteratedFDeriv_fwd_sub_le_all {K : ℕ} {k : ℕ → E → E} {c : ℕ → ℝ} {σ : ℝ}
    (hk : ∀ n, ContDiff ℝ K (k n))
    (hkc : ∀ n j, j ≤ K → ∀ x, ‖iteratedFDeriv ℝ j (fun y => k n y - y) x‖ ≤ c n)
    (hσ : ∀ N, ∑ n ∈ Finset.range N, c n ≤ σ) (hσK : (K ! * 2 ^ K : ℝ) * σ ≤ 1) (N : ℕ)
    {j : ℕ} (hjK : j ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => InfiniteComp.fwd k N y - y) x‖ ≤ K ! * 2 ^ K * σ := by
  have hσ0 : 0 ≤ σ := by simpa using hσ 0
  have hK1 : (1 : ℝ) ≤ K ! * 2 ^ K := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero K)) (one_le_pow₀ (by norm_num))
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [norm_iteratedFDeriv_zero]
    have h0 := norm_fwd_sub_le (fun n y => by simpa using hkc n 0 (Nat.zero_le _) y) N x
    nlinarith [hσ N]
  · exact (norm_iteratedFDeriv_fwd_sub_le hk hkc hσ hσK N j hj1 hjK x).trans
      (mul_le_mul_of_nonneg_left (hσ N) (by positivity))

end General

/-! ### Closeness after a base map -/

section Base

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `‖P (F₀ x) - F₀ x‖ ≤ η` when `‖P - id‖ ≤ η`. -/
theorem norm_comp_sub_le {K : ℕ} {F₀ : E → F} {P : F → F} {η : ℝ}
    (hPη : ∀ j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j (fun y => P y - y) y‖ ≤ η) (x : E) :
    ‖P (F₀ x) - F₀ x‖ ≤ η := by
  simpa using hPη 0 (Nat.zero_le _) (F₀ x)

/-- **Closeness after a base map.** If `‖D^i F₀‖ ≤ M` for `1 ≤ i ≤ K` and `‖D^j (P - id)‖ ≤ η`
for `0 ≤ j ≤ K`, then `‖D^j (P ∘ F₀ - F₀)‖ ≤ j! η max(1, M)^j` for `j ≤ K` (Faà di Bruno applied to
`(P - id) ∘ F₀`). -/
theorem norm_iteratedFDeriv_comp_sub_le {K : ℕ} {F₀ : E → F} {P : F → F} {M η : ℝ}
    (hF : ContDiff ℝ K F₀) (hP : ContDiff ℝ K P)
    (hFM : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i F₀ x‖ ≤ M)
    (hPη : ∀ j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j (fun y => P y - y) y‖ ≤ η)
    {j : ℕ} (hjK : j ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => P (F₀ y) - F₀ y) x‖ ≤ j ! * η * max 1 M ^ j := by
  have hjK' : (j : ℕ∞ω) ≤ K := by exact_mod_cast hjK
  have hv : ContDiff ℝ K (fun y => P y - y) := hP.sub contDiff_id
  exact norm_iteratedFDeriv_comp_le hv hF hjK' x (fun i hi => hPη i (hi.trans hjK) (F₀ x))
    (fun i hi1 hij => (hFM i hi1 (hij.trans hjK) x).trans
      ((le_max_right 1 M).trans (le_self_pow₀ (le_max_left 1 M) (by omega))))

/-- The derivatives of `P ∘ F₀` and `F₀` of every order `1 ≤ j ≤ K` are within
`K! η max(1, M)^K`. -/
theorem norm_iteratedFDeriv_sub_comp_le {K : ℕ} {F₀ : E → F} {P : F → F} {M η : ℝ}
    (hF : ContDiff ℝ K F₀) (hP : ContDiff ℝ K P)
    (hFM : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i F₀ x‖ ≤ M)
    (hPη : ∀ j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j (fun y => P y - y) y‖ ≤ η)
    {j : ℕ} (hjK : j ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ j F₀ x - iteratedFDeriv ℝ j (P ∘ F₀) x‖ ≤ K ! * η * max 1 M ^ K := by
  have hjK' : (j : ℕ∞ω) ≤ K := by exact_mod_cast hjK
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hPη 0 (Nat.zero_le _) 0)
  have hsub := fun_iteratedFDeriv_sub_apply (x := x) (f := fun y => P (F₀ y)) (g := F₀)
    ((hP.comp hF).of_le hjK').contDiffAt (hF.of_le hjK').contDiffAt
  rw [← norm_neg, neg_sub]
  change ‖iteratedFDeriv ℝ j (fun y => P (F₀ y)) x - iteratedFDeriv ℝ j F₀ x‖ ≤ _
  rw [← hsub]
  have hf : (j ! : ℝ) ≤ K ! := by exact_mod_cast Nat.factorial_le hjK
  have hpow : max 1 M ^ j ≤ max 1 M ^ K := pow_le_pow_right₀ (le_max_left 1 M) hjK
  calc _ ≤ j ! * η * max 1 M ^ j := norm_iteratedFDeriv_comp_sub_le hF hP hFM hPη hjK x
    _ ≤ K ! * η * max 1 M ^ K :=
        mul_le_mul (mul_le_mul_of_nonneg_right hf hη0) hpow (by positivity) (by positivity)

end Base

/-! ### The bridge to `CkClose` -/

section Bridge

/-- **The bridge to `CkClose`.** If `g = P ∘ f` with `‖D^i f‖ ≤ M` (`1 ≤ i ≤ K`) and
`‖D^j (P - id)‖ ≤ η` (`0 ≤ j ≤ K`), then `CkClose K δ f g` as soon as `K! η max(1, M)^K < δ` and
`η < δ`. -/
theorem ckClose_of_eq_comp {f g : ConservativeMap} {P : R2 → R2} {K : ℕ} {M η δ : ℝ}
    (hg : g.toFun = P ∘ f.toFun) (hf : ContDiff ℝ K f.toFun) (hP : ContDiff ℝ K P)
    (hFM : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i f.toFun x‖ ≤ M)
    (hPη : ∀ j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j (fun y => P y - y) y‖ ≤ η)
    (hδ : K ! * η * max 1 M ^ K < δ) (hηδ : η < δ) : CkClose K δ f g := by
  intro x
  refine ⟨⟨0, ?_⟩, fun j _ hjK => ?_⟩
  · rw [lat_zero, sub_zero, norm_sub_rev, hg, Function.comp_apply]
    exact (norm_comp_sub_le hPη x).trans_lt hηδ
  · rw [hg]
    exact (norm_iteratedFDeriv_sub_comp_le hf hP hFM hPη hjK x).trans_lt hδ

/-- Iterated derivatives of order `≥ 1` of a conservative map are `ℤ²`-periodic. -/
lemma _root_.TorusEoA.ConservativeMap.iteratedFDeriv_add_lat (h : ConservativeMap) {i : ℕ}
    (hi : 1 ≤ i) (x : R2) (n : Fin 2 → ℤ) :
    iteratedFDeriv ℝ i h.toFun (x + lat n) = iteratedFDeriv ℝ i h.toFun x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hper : (fun y => fderiv ℝ h.toFun (y + lat n)) = fun y => fderiv ℝ h.toFun y :=
    funext fun y => h.toLift.fderiv_add_lat y n
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun y => fderiv ℝ h.toFun y) m
    (lat n) x
  rw [hper] at hshift
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    Function.comp_apply, ← hshift]

/-- **Finite `C^K` sup bounds.** A conservative map whose lift is `C^K` has
`sup_x ‖D^i h x‖ < ∞` for `1 ≤ i ≤ K` (periodicity and compactness of `[0,1]²`). -/
theorem _root_.TorusEoA.ConservativeMap.exists_Ck_bound (h : ConservativeMap) {K : ℕ}
    (hK : ContDiff ℝ K h.toFun) :
    ∃ M, 0 ≤ M ∧ ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i h.toFun x‖ ≤ M := by
  have hone : ∀ i, ∃ M : ℝ, 0 ≤ M ∧
      (1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i h.toFun x‖ ≤ M) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ K
    · have hcont : Continuous fun x => iteratedFDeriv ℝ i h.toFun x :=
        hK.continuous_iteratedFDeriv (by exact_mod_cast hi.2)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : R2)) (b := 1)).exists_bound_of_continuousOn
        hcont.norm.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun hi1 _ x => ?_⟩
      have hmem := sub_floorVec_mem x
      have hx : x = (x - lat (floorVec x)) + lat (floorVec x) := by abel
      rw [hx, h.iteratedFDeriv_add_lat hi1]
      have := hC _ hmem
      simp only [norm_norm] at this
      exact this.trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose M hM0 hM using hone
  refine ⟨∑ i ∈ Finset.range (K + 1), M i, Finset.sum_nonneg fun i _ => hM0 i,
    fun i hi1 hiK x => ?_⟩
  exact (hM i hi1 hiK x).trans
    (Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_range.2 (by omega)))

/-- A map of class `C^n` is `C^K` for every finite `K ≤ n`. -/
lemma _root_.TorusEoA.ConservativeMap.IsOfClass.contDiff_toFun {n : ℕ∞} {h : ConservativeMap}
    (hh : h.IsOfClass n) {K : ℕ} (hK : (K : ℕ∞) ≤ n) : ContDiff ℝ K h.toFun :=
  hh.1.of_le (by exact_mod_cast hK)

/-- **Finite `C^K` sup bounds in the class `C^n`**, for every finite `K ≤ n`. -/
theorem _root_.TorusEoA.ConservativeMap.IsOfClass.exists_Ck_bound {n : ℕ∞} {h : ConservativeMap}
    (hh : h.IsOfClass n) {K : ℕ} (hK : (K : ℕ∞) ≤ n) :
    ∃ M, 0 ≤ M ∧ ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i h.toFun x‖ ≤ M :=
  h.exists_Ck_bound (hh.contDiff_toFun hK)

/-- **`C^K` closeness for a finite composition after a base map.** With the hypotheses of
`norm_iteratedFDeriv_fwd_sub_le` on `k`, `c`, `σ`, and `‖D^i f‖ ≤ M` (`1 ≤ i ≤ K`): if
`g = P_N ∘ f`, `K! (K! 2^K σ) max(1, M)^K < δ` and `K! 2^K σ < δ`, then `CkClose K δ f g`. -/
theorem ckClose_fwd_comp {K : ℕ} {k : ℕ → R2 → R2} {c : ℕ → ℝ} {σ M δ : ℝ}
    (hk : ∀ n, ContDiff ℝ K (k n))
    (hkc : ∀ n j, j ≤ K → ∀ x, ‖iteratedFDeriv ℝ j (fun y => k n y - y) x‖ ≤ c n)
    (hσ : ∀ N, ∑ n ∈ Finset.range N, c n ≤ σ) (hσK : (K ! * 2 ^ K : ℝ) * σ ≤ 1)
    {f g : ConservativeMap} (N : ℕ) (hg : g.toFun = InfiniteComp.fwd k N ∘ f.toFun)
    (hf : ContDiff ℝ K f.toFun)
    (hFM : ∀ i, 1 ≤ i → i ≤ K → ∀ x, ‖iteratedFDeriv ℝ i f.toFun x‖ ≤ M)
    (hδ : K ! * (K ! * 2 ^ K * σ) * max 1 M ^ K < δ) (hσδ : K ! * 2 ^ K * σ < δ) :
    CkClose K δ f g :=
  ckClose_of_eq_comp hg hf (contDiff_fwd hk N) hFM
    (fun _ hj y => norm_iteratedFDeriv_fwd_sub_le_all hk hkc hσ hσK N hj y) hδ hσδ

end Bridge

end CkCompose

end TorusEoA

import TorusEoA.ReturnsMatrix
import TorusEoA.Directions
import TorusEoA.ReturnsIterate
import TorusEoA.BoxProp
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-!
# `prop:returns`: from the box bound to local returns

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L1080–1175
(scales L990–1015). All matrix norms are Frobenius norms; `‖·‖` on `R2 →L[ℝ] R2` is the operator
norm for the sup norm on `R2`.

**Combinatorial core (L1096–1112).**
* `exists_coarse_many_fine` (pigeonhole over coarse boxes), `exists_parity_class` (the largest
  of the 16 parity classes), `lt_norm_sub_of_parity` (separation `> W`), combined in
  `exists_separated_words`.
* Coarse matrix data: `pivotOf`, `pivotOf_spec`, `coarseMat`, `coarseMat_box` (hypotheses of
  `pivot_box_diam`), `coarseMatSet`, `card_coarseMatSet_le` (`8 (2L + 1)³` boxes),
  `coarseMat_mem`.

**Packing to three secants (L1113–1140).** `sl2Coord` (orthonormal coordinates on `sl₂`),
`tracelessPart`, `normalized_near_one`, `sep_tracelessPart`, and `exists_three_steps`
(`lem:directions` via `exists_three_secants`, steps in `[σ, 2ρ]`, and `step_matrix_bound`).
`exists_three_word_steps` and `exists_three_word_steps_coarse` combine everything for abstract
words; `eventually_count` checks the count at the paper's scales.

**Concrete instantiation.** `fineBoxOf`, `fineBoxOf_mem`, `jetMat`, `fbIdx`;
`FactorScheme.exists_three_jet_steps` (one index, from `BoxBound` and good mass `≥ 1/2`) and
`FactorScheme.frequently_three_jet_steps` (along a subsequence, from `∀ᶠ r, BoxBound` and
`∃ᶠ r`, good mass `≥ 1/2`).

**Composition near the source (L1142–1175).** `returnMap_estimates` (rescaling and the mean value
inequality), `returnsAt_of_estimates`, `exists_limit_basis` (compactness of the unit sphere in
`sl₂`; the limits form a basis), `returnsAt_of_approx`, `returnsAt_of_steps` (reindexing the
subsequence as `ℕ`), and `returnsAt_of_scales` (the exponent bookkeeping `-6 + 7/2 + 2 = -1/2`,
`-5/2 + 2 = -1/2`). `matCLM`, `norm_matCLM_le` and `step_clm_bound` pass from Frobenius matrices to
derivatives on `R2`; `deriv_comp_step` gives `D_x h = I + tA + o(t)` from the step matrix and the
replacement of `D_{β(x)} α⁻¹` by `D_α⁻¹`; `fderiv_signedCM_append` is the chain rule for words.

**Not proved here.** The dynamical estimates feeding `returnsAt_of_scales` for
`h = α⁻¹β` built from the words of `frequently_three_jet_steps`: the lift and lattice shift of
`h`, `|H(x̃) + n - x̃| ≤ e^{-6T + o(T)}`, the Hessian bound on `B(x̃, e^{-2T})` (eq:hess, via
`lem:local` for signed slow paths, which is not yet available on the torus), and the replacement
of `D_{β(x)} α⁻¹` by `(D_x α)⁻¹`.
-/

open scoped Matrix.Norms.Frobenius Matrix
open Finset Filter Topology

namespace TorusEoA

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### The combinatorial core (L1096–1112) -/

/-- **Pigeonhole over coarse boxes** (L1109–1110). Every coarse-box value `g w` of a word of `G`
lies in `Γ`, and every fine box `b` carries at most `m` words of `G`. Then some coarse box `c`
meets at least `#G / (#Γ m)` distinct fine boxes. -/
theorem exists_coarse_many_fine {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (G : Finset α) (Γ : Finset γ) (g : α → γ) (hg : ∀ w ∈ G, g w ∈ Γ) (f : α → β)
    {m : ℝ} (hm : ∀ b, ((G.filter fun w => f w = b).card : ℝ) ≤ m) (hG : G.Nonempty) :
    ∃ c ∈ Γ, (G.card : ℝ) ≤ Γ.card * m * ((G.filter fun w => g w = c).image f).card := by
  have hm0 : 0 ≤ m := le_trans (Nat.cast_nonneg _) (hm (f hG.choose))
  have hΓ : Γ.Nonempty := ⟨_, hg _ hG.choose_spec⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Γ
    (fun c => ((G.filter fun w => g w = c).image f).card) hΓ
  refine ⟨c, hc, ?_⟩
  have hfib : ∀ c', ((G.filter fun w => g w = c').card : ℝ) ≤
      m * ((G.filter fun w => g w = c').image f).card := by
    intro c'
    have h1 := Finset.card_eq_sum_card_fiberwise (s := G.filter fun w => g w = c')
      (t := (G.filter fun w => g w = c').image f) (f := f) (fun w hw => mem_image_of_mem f hw)
    rw [h1]
    push_cast
    calc (∑ b ∈ (G.filter fun w => g w = c').image f,
          (((G.filter fun w => g w = c').filter fun w => f w = b).card : ℝ))
        ≤ ∑ _b ∈ (G.filter fun w => g w = c').image f, m := by
          refine sum_le_sum fun b _ => le_trans ?_ (hm b)
          exact_mod_cast card_le_card (fun w hw => by
            simp only [mem_filter] at hw ⊢; exact ⟨hw.1.1, hw.2⟩)
      _ = m * ((G.filter fun w => g w = c').image f).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  have h0 := Finset.card_eq_sum_card_fiberwise (s := G) (t := Γ) (f := g) hg
  calc (G.card : ℝ) = ∑ c' ∈ Γ, ((G.filter fun w => g w = c').card : ℝ) := by
        rw [h0]; push_cast; rfl
    _ ≤ ∑ c' ∈ Γ, m * ((G.filter fun w => g w = c').image f).card :=
        sum_le_sum fun c' _ => hfib c'
    _ ≤ ∑ _c' ∈ Γ, m * ((G.filter fun w => g w = c).image f).card := by
        refine sum_le_sum fun c' hc' => ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax c' hc') hm0
    _ = Γ.card * m * ((G.filter fun w => g w = c).image f).card := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- **The largest of the 16 parity classes** (L1111). -/
theorem exists_parity_class {β : Type*} (S : Finset β) (ι : β → Fin 2 → Fin 2 → ℤ) :
    ∃ e : Fin 2 → Fin 2 → ZMod 2,
      (S.card : ℝ) ≤ 16 * (S.filter fun b => (fun i j => ((ι b i j : ℤ) : ZMod 2)) = e).card := by
  classical
  have hne : (Finset.univ : Finset (Fin 2 → Fin 2 → ZMod 2)).Nonempty := univ_nonempty
  have hcard : (Finset.univ : Finset (Fin 2 → Fin 2 → ZMod 2)).card = 16 := by
    simp [Finset.card_univ, ZMod.card]
  obtain ⟨e, -, he⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := Finset.univ) (f := fun b i j => ((ι b i j : ℤ) : ZMod 2))
    (fun _ _ => mem_univ _) hne (b := (S.card : ℝ) / 16)
    (by rw [hcard, nsmul_eq_mul]; push_cast; ring_nf; rfl)
  refine ⟨e, ?_⟩
  have : (S.card : ℝ) / 16 ≤
      ((S.filter fun b => (fun i j => ((ι b i j : ℤ) : ZMod 2)) = e).card : ℝ) := he
  linarith

/-- Two half-open cells of width `W` whose integer indices are distinct and of the same parity
are separated by more than `W` (L1111–1112). -/
lemma lt_abs_sub_of_parity {a b : ℤ} {x y W : ℝ} (hW : 0 < W) (hab : a ≠ b)
    (hpar : (a : ZMod 2) = (b : ZMod 2)) (hx : a * W ≤ x) (hx' : x < (a + 1) * W)
    (hy : b * W ≤ y) (hy' : y < (b + 1) * W) : W < |x - y| := by
  have hdvd : (2 : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a 2).1 hpar.symm
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by rintro rfl; apply hab; linarith
  rcases lt_or_gt_of_ne hk0 with hk' | hk'
  · have h2 : a + 2 ≤ b := by linarith
    have h2' : (a : ℝ) + 2 ≤ b := by exact_mod_cast h2
    rw [abs_sub_comm, abs_of_pos (by nlinarith)]
    nlinarith
  · have h2 : b + 2 ≤ a := by linarith
    have h2' : (b : ℝ) + 2 ≤ a := by exact_mod_cast h2
    rw [abs_of_pos (by nlinarith)]
    nlinarith

/-- Matrices in matrix cells of width `W` with distinct index arrays of the same parity class
are more than `W` apart in Frobenius norm. -/
theorem lt_norm_sub_of_parity {D D' : M₂} {ι ι' : Fin 2 → Fin 2 → ℤ} {W : ℝ} (hW : 0 < W)
    (hD : ∀ i j, ι i j * W ≤ D i j ∧ D i j < (ι i j + 1) * W)
    (hD' : ∀ i j, ι' i j * W ≤ D' i j ∧ D' i j < (ι' i j + 1) * W)
    (hne : ι ≠ ι') (hpar : ∀ i j, ((ι i j : ℤ) : ZMod 2) = ((ι' i j : ℤ) : ZMod 2)) :
    W < ‖D - D'‖ := by
  obtain ⟨i, j, hij⟩ : ∃ i j, ι i j ≠ ι' i j := by
    by_contra h
    push Not at h
    exact hne (funext fun i => funext fun j => h i j)
  have := lt_abs_sub_of_parity hW hij (hpar i j) (hD i j).1 (hD i j).2 (hD' i j).1 (hD' i j).2
  refine this.trans_le ?_
  simpa using abs_apply_le_frobenius (D - D') i j

/-- **The combinatorial core** (L1096–1112). Words `w ∈ G` have coarse boxes `g w ∈ Γ`, fine
boxes `f w` carrying at most `m` words each, and derivative matrices `D w` lying in the matrix
cells of width `W` with index array `ι (f w)`. A coarse box records everything in the fine box
except the matrix indices (`hcoarse`). Then in some coarse box `c` there is a family `S` of words
whose derivative matrices are pairwise more than `W` apart, with `#G ≤ 16 #Γ m #S`. -/
theorem exists_separated_words {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (G : Finset α) (Γ : Finset γ) (g : α → γ) (hg : ∀ w ∈ G, g w ∈ Γ) (f : α → β)
    (ι : β → Fin 2 → Fin 2 → ℤ) (D : α → M₂) {W m : ℝ} (hW : 0 < W)
    (hcell : ∀ w ∈ G, ∀ i j, ι (f w) i j * W ≤ D w i j ∧ D w i j < (ι (f w) i j + 1) * W)
    (hcoarse : ∀ w ∈ G, ∀ w' ∈ G, g w = g w' → ι (f w) = ι (f w') → f w = f w')
    (hm : ∀ b, ((G.filter fun w => f w = b).card : ℝ) ≤ m) (hG : G.Nonempty) :
    ∃ c ∈ Γ, ∃ S ⊆ G.filter (fun w => g w = c),
      (G.card : ℝ) ≤ 16 * Γ.card * m * S.card ∧
      ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → W < ‖D w - D w'‖ := by
  classical
  have hm0 : 0 ≤ m := le_trans (Nat.cast_nonneg _) (hm (f hG.choose))
  obtain ⟨c, hc, hcount⟩ := exists_coarse_many_fine G Γ g hg f hm hG
  set Gc := G.filter fun w => g w = c with hGc
  -- index arrays occurring in the coarse box
  set I := Gc.image (fun w => ι (f w)) with hI
  have hIcard : (Gc.image f).card = I.card := by
    rw [hI, show Gc.image (fun w => ι (f w)) = (Gc.image f).image ι from
      (Finset.image_image).symm]
    refine (Finset.card_image_of_injOn ?_).symm
    intro b hb b' hb' hbb
    simp only [coe_image, Set.mem_image, mem_coe] at hb hb'
    obtain ⟨w, hw, rfl⟩ := hb
    obtain ⟨w', hw', rfl⟩ := hb'
    simp only [hGc, mem_filter] at hw hw'
    exact hcoarse w hw.1 w' hw'.1 (hw.2.trans hw'.2.symm) hbb
  obtain ⟨e, he⟩ := exists_parity_class I (fun b => b)
  set Ie := I.filter fun b : Fin 2 → Fin 2 → ℤ => (fun i j => ((b i j : ℤ) : ZMod 2)) = e
    with hIe
  have hne : Nonempty α := ⟨hG.choose⟩
  set rep := Function.invFunOn (fun w => ι (f w)) (Gc : Set α) with hrep
  have hrep_spec : ∀ v ∈ I, rep v ∈ Gc ∧ ι (f (rep v)) = v := by
    intro v hv
    have hv' : ∃ w ∈ (Gc : Set α), ι (f w) = v := by
      simp only [hI, mem_image] at hv
      obtain ⟨w, hw, h⟩ := hv
      exact ⟨w, hw, h⟩
    exact ⟨Function.invFunOn_mem hv', Function.invFunOn_eq hv'⟩
  refine ⟨c, hc, Ie.image rep, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact (hrep_spec v (mem_filter.1 hv).1).1
  · have hinj : Set.InjOn rep (Ie : Set _) := by
      intro v hv v' hv' h
      rw [← (hrep_spec v (mem_filter.1 hv).1).2, ← (hrep_spec v' (mem_filter.1 hv').1).2, h]
    rw [Finset.card_image_of_injOn hinj]
    calc (G.card : ℝ) ≤ Γ.card * m * (Gc.image f).card := hcount
      _ = Γ.card * m * I.card := by rw [hIcard]
      _ ≤ Γ.card * m * (16 * Ie.card) := by
          have := he
          gcongr
      _ = 16 * Γ.card * m * Ie.card := by ring
  · intro w hw w' hw' hww
    simp only [mem_image] at hw hw'
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨v', hv', rfl⟩ := hw'
    have hv1 := hrep_spec v (mem_filter.1 hv).1
    have hv1' := hrep_spec v' (mem_filter.1 hv').1
    have hvv : v ≠ v' := fun h => hww (by rw [h])
    have hpv := (mem_filter.1 hv).2
    have hpv' := (mem_filter.1 hv').2
    refine lt_norm_sub_of_parity hW (ι := v) (ι' := v') ?_ ?_ hvv ?_
    · intro i j
      have := hcell _ (mem_filter.1 hv1.1).1 i j
      rwa [hv1.2] at this
    · intro i j
      have := hcell _ (mem_filter.1 hv1'.1).1 i j
      rwa [hv1'.2] at this
    · intro i j
      have h1 := congrFun (congrFun hpv i) j
      have h2 := congrFun (congrFun hpv' i) j
      rw [h1, h2]

/-! ### Coordinates adapted to the determinant constraint (L1113–1140) -/

/-- Orthonormal coordinates on trace-zero `2 × 2` matrices with the Frobenius inner product:
`Q ↦ (√2 Q₀₀, Q₀₁, Q₁₀)`. -/
noncomputable def sl2Coord (Q : M₂) : Fin 3 → ℝ := ![√2 * Q 0 0, Q 0 1, Q 1 0]

lemma sl2Coord_sub (Q Q' : M₂) : sl2Coord (Q - Q') = sl2Coord Q - sl2Coord Q' := by
  ext k; fin_cases k <;> simp [sl2Coord, mul_sub]

lemma sl2Coord_smul (c : ℝ) (Q : M₂) : sl2Coord (c • Q) = c • sl2Coord Q := by
  ext k; fin_cases k <;> simp [sl2Coord]; ring

lemma sl2Coord_dot_self {Q : M₂} (hQ : Q.trace = 0) :
    sl2Coord Q ⬝ᵥ sl2Coord Q = ‖Q‖ ^ 2 := by
  rw [Matrix.trace_fin_two] at hQ
  rw [frobenius_sq_fin_two]
  have h11 : Q 1 1 = -Q 0 0 := by linarith
  simp only [sl2Coord, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [h11]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [this]

/-- The trace-zero part `H - (tr H / 2) I`. -/
noncomputable def tracelessPart (H : M₂) : M₂ := H - (H.trace / 2) • (1 : M₂)

lemma trace_tracelessPart (H : M₂) : (tracelessPart H).trace = 0 := by
  simp [tracelessPart, Matrix.trace_sub, Matrix.trace_smul]

lemma smul_one_add_tracelessPart (H : M₂) :
    (H.trace / 2) • (1 : M₂) + tracelessPart H = H := by
  simp [tracelessPart]

/-- The trace-zero part near the identity is no larger than the distance to the identity. -/
lemma norm_tracelessPart_le (H : M₂) : ‖tracelessPart H‖ ≤ ‖H - 1‖ := by
  have : ‖tracelessPart H‖ ^ 2 ≤ ‖H - 1‖ ^ 2 := by
    rw [frobenius_sq_fin_two, frobenius_sq_fin_two]
    simp [tracelessPart, Matrix.trace_fin_two]
    nlinarith [sq_nonneg (H 0 0 + H 1 1 - 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma abs_trace_le (X : M₂) : |X.trace| ≤ 2 * ‖X‖ := by
  rw [Matrix.trace_fin_two]
  have h0 := abs_apply_le_frobenius X 0 0
  have h1 := abs_apply_le_frobenius X 1 1
  exact (abs_add_le _ _).trans (by linarith)

/-- The normalized matrices `H = D₀⁻¹ D` near the identity (L1115–1121): with `‖D₀⁻¹‖ ≤ M`,
`‖D - D₀‖ ≤ δ` and `ρ = M δ ≤ 1/2`, the scalar part of `H` is positive, `det H = 1` and the
trace-zero part has norm at most `ρ`. -/
lemma normalized_near_one {D0 D : M₂} {M δ : ℝ} (hdet : D.det = D0.det) (hdet0 : D0.det ≠ 0)
    (hMi : ‖D0⁻¹‖ ≤ M) (hdiam : ‖D - D0‖ ≤ δ) (hsmall : M * δ ≤ 1 / 2) :
    ‖D0⁻¹ * D - 1‖ ≤ M * δ ∧ ‖tracelessPart (D0⁻¹ * D)‖ ≤ M * δ ∧
      0 < (D0⁻¹ * D).trace / 2 ∧
      (((D0⁻¹ * D).trace / 2) • (1 : M₂) + tracelessPart (D0⁻¹ * D)).det = 1 := by
  have hu : IsUnit D0.det := isUnit_iff_ne_zero.2 hdet0
  have hX : D0⁻¹ * D - 1 = D0⁻¹ * (D - D0) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hMi
  have hX' : ‖D0⁻¹ * D - 1‖ ≤ M * δ := by
    rw [hX]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hMi hdiam (norm_nonneg _) hM0)
  refine ⟨hX', (norm_tracelessPart_le _).trans hX', ?_, ?_⟩
  · have htr : (D0⁻¹ * D).trace = 2 + (D0⁻¹ * D - 1).trace := by
      rw [Matrix.trace_sub, Matrix.trace_one]; simp
    have := abs_trace_le (D0⁻¹ * D - 1)
    rw [htr]
    have := (abs_le.1 this).1
    linarith
  · rw [smul_one_add_tracelessPart, Matrix.det_mul, hdet, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', inv_mul_cancel₀ hdet0]

/-- Separation transfers from the derivative matrices to their normalized trace-zero parts
(L1122–1123): `‖Q_β - Q_α‖ ≥ ‖D_β - D_α‖/(4M)` when `‖D₀‖ ≤ M`. -/
lemma sep_tracelessPart {D0 D D' : M₂} {M δ : ℝ} (hdet : D.det = D0.det) (hdet' : D'.det = D0.det)
    (hdet0 : D0.det ≠ 0) (hM : ‖D0‖ ≤ M) (hMi : ‖D0⁻¹‖ ≤ M) (hdiam : ‖D - D0‖ ≤ δ)
    (hdiam' : ‖D' - D0‖ ≤ δ) (hsmall : M * δ ≤ 1 / 2) :
    ‖D - D'‖ ≤ 4 * M * ‖tracelessPart (D0⁻¹ * D) - tracelessPart (D0⁻¹ * D')‖ := by
  have hu : IsUnit D0.det := isUnit_iff_ne_zero.2 hdet0
  obtain ⟨-, hQ, ha, hd⟩ := normalized_near_one hdet hdet0 hMi hdiam hsmall
  obtain ⟨-, hQ', ha', hd'⟩ := normalized_near_one hdet' hdet0 hMi hdiam' hsmall
  set Q := tracelessPart (D0⁻¹ * D)
  set Q' := tracelessPart (D0⁻¹ * D')
  set a := (D0⁻¹ * D).trace / 2
  set a' := (D0⁻¹ * D').trace / 2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hρ0 : 0 ≤ M * δ := (norm_nonneg _).trans hQ
  have hs := scalar_eq_sqrt_of_det_one (trace_tracelessPart _) hd ha
  have hs' := scalar_eq_sqrt_of_det_one (trace_tracelessPart _) hd' ha'
  have hlip := sqrt_one_sub_det_lipschitz (by linarith) hQ' hQ
  rw [← hs, ← hs'] at hlip
  have hDD : D - D' = D0 * ((a - a') • (1 : M₂) + (Q - Q')) := by
    have e1 : D0 * (D0⁻¹ * D) = D := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]
    have e2 : D0 * (D0⁻¹ * D') = D' := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]
    have : (a - a') • (1 : M₂) + (Q - Q') = (a • (1 : M₂) + Q) - (a' • (1 : M₂) + Q') := by
      rw [sub_smul]; abel
    rw [this, smul_one_add_tracelessPart, smul_one_add_tracelessPart, Matrix.mul_sub, e1, e2]
  rw [hDD]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  have hn : ‖(a - a') • (1 : M₂) + (Q - Q')‖ ≤ 4 * ‖Q - Q'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := frobenius_one_fin_two
    have h2 : |a - a'| ≤ 4 * (M * δ) * ‖Q - Q'‖ := hlip
    have h3 : |a - a'| * ‖(1 : M₂)‖ ≤ 4 * (M * δ) * ‖Q - Q'‖ * (3 / 2) :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg (Q - Q')]
  calc ‖D0‖ * ‖(a - a') • (1 : M₂) + (Q - Q')‖ ≤ M * (4 * ‖Q - Q'‖) :=
        mul_le_mul hM hn (norm_nonneg _) hM0
    _ = 4 * M * ‖Q - Q'‖ := by ring

lemma secantDir_sl2Coord {Q Q' : M₂} (hQ : Q.trace = 0) (hQ' : Q'.trace = 0) :
    secantDir (sl2Coord Q) (sl2Coord Q') = sl2Coord (‖Q' - Q‖⁻¹ • (Q' - Q)) := by
  have htr : (Q' - Q).trace = 0 := by rw [Matrix.trace_sub, hQ, hQ', sub_zero]
  rw [secantDir, ← sl2Coord_sub, sl2Coord_dot_self htr, Real.sqrt_sq (norm_nonneg _),
    sl2Coord_smul]

/-- **Packing to three secants** (L1113–1140, `lem:directions` and (eq:steps)). Let `S` be a
finite set of derivative matrices with a common nonzero determinant, within `δ` of `D₀ ∈ S` and
pairwise at least `W` apart, with `‖D₀‖, ‖D₀⁻¹‖ ≤ M` and `ρ = M δ ≤ 1/2`. If `S` has more than
`64 (1 + ρ/σ)²` elements, `σ = W/(4M)`, there are three ordered pairs `(αᵢ, βᵢ)` in `S`, steps
`tᵢ ∈ [σ, 2ρ]` and unit trace-zero `Aᵢ` (Frobenius norm) whose coordinates have determinant
`≥ 1/4` in modulus, with `αᵢ⁻¹ βᵢ - I = tᵢ Aᵢ + Eᵢ`, `‖Eᵢ‖ ≤ 14 ρ tᵢ`. -/
theorem exists_three_steps (S : Finset M₂) {D0 : M₂} (hD0 : D0 ∈ S) {M δ W : ℝ}
    (hW : 0 < W) (hMpos : 0 < M) (hdet : ∀ D ∈ S, D.det = D0.det) (hdet0 : D0.det ≠ 0)
    (hM : ‖D0‖ ≤ M) (hMi : ‖D0⁻¹‖ ≤ M) (hdiam : ∀ D ∈ S, ‖D - D0‖ ≤ δ)
    (hsmall : M * δ ≤ 1 / 2) (hsep : ∀ D ∈ S, ∀ D' ∈ S, D ≠ D' → W ≤ ‖D - D'‖)
    (hcard : 64 * (1 + M * δ / (W / (4 * M))) ^ 2 < S.card) :
    ∃ (a b : Fin 3 → M₂) (t : Fin 3 → ℝ) (A : Fin 3 → M₂),
      (∀ i, a i ∈ S ∧ b i ∈ S) ∧ (∀ i, (A i).trace = 0 ∧ ‖A i‖ = 1) ∧
      (∀ i, W / (4 * M) ≤ t i ∧ t i ≤ 2 * (M * δ)) ∧
      1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i))ᵀ.det| ∧
      ∀ i, ‖(a i)⁻¹ * b i - 1 - t i • A i‖ ≤ 14 * (M * δ) * t i := by
  classical
  have hu : IsUnit D0.det := isUnit_iff_ne_zero.2 hdet0
  set ρ := M * δ with hρ
  set σ := W / (4 * M) with hσ
  have hσpos : 0 < σ := div_pos hW (by positivity)
  set Qf : M₂ → M₂ := fun D => tracelessPart (D0⁻¹ * D) with hQf
  have hnear : ∀ D ∈ S, ‖D0⁻¹ * D - 1‖ ≤ ρ ∧ ‖Qf D‖ ≤ ρ ∧ 0 < (D0⁻¹ * D).trace / 2 ∧
      (((D0⁻¹ * D).trace / 2) • (1 : M₂) + Qf D).det = 1 := fun D hD =>
    normalized_near_one (hdet D hD) hdet0 hMi (hdiam D hD) hsmall
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hnear D0 hD0).2.1
  have hQsep : ∀ D ∈ S, ∀ D' ∈ S, D ≠ D' → σ ≤ ‖Qf D - Qf D'‖ := by
    intro D hD D' hD' hne
    have h1 := hsep D hD D' hD' hne
    have h2 := sep_tracelessPart (hdet D hD) (hdet D' hD') hdet0 hM hMi (hdiam D hD)
      (hdiam D' hD') hsmall
    rw [hσ, div_le_iff₀ (by positivity)]
    nlinarith
  set P := S.image fun D => sl2Coord (Qf D) with hP
  have hinj : Set.InjOn (fun D => sl2Coord (Qf D)) (S : Set M₂) := by
    intro D hD D' hD' h
    by_contra hne
    have h1 := hQsep D hD D' hD' hne
    have htr : (Qf D - Qf D').trace = 0 := by
      rw [Matrix.trace_sub, trace_tracelessPart, trace_tracelessPart, sub_zero]
    have h2 := sl2Coord_dot_self htr
    simp only at h
    rw [sl2Coord_sub, h, sub_self, zero_dotProduct] at h2
    have : ‖Qf D - Qf D'‖ = 0 := by nlinarith [norm_nonneg (Qf D - Qf D')]
    linarith
  have hPcard : P.card = S.card := Finset.card_image_of_injOn hinj
  have hball : ∀ p ∈ P, (p - 0) ⬝ᵥ (p - 0) ≤ ρ ^ 2 := by
    intro p hp
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hp
    rw [sub_zero, sl2Coord_dot_self (trace_tracelessPart _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnear D hD).2.1 2
  have hPsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → σ ^ 2 ≤ (q - p) ⬝ᵥ (q - p) := by
    intro p hp q hq hpq
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hp
    obtain ⟨D', hD', rfl⟩ := mem_image.1 hq
    have hne : D' ≠ D := fun h => hpq (by rw [h])
    have htr : (Qf D' - Qf D).trace = 0 := by
      rw [Matrix.trace_sub, trace_tracelessPart, trace_tracelessPart, sub_zero]
    rw [← sl2Coord_sub, sl2Coord_dot_self htr]
    exact pow_le_pow_left₀ hσpos.le (hQsep D' hD' D hD hne) 2
  have hPc : 64 * (1 + ρ / σ) ^ 2 < P.card := by rw [hPcard]; exact hcard
  obtain ⟨p₁, hp₁, q₁, hq₁, p₂, hp₂, q₂, hq₂, p₃, hp₃, q₃, hq₃, h₁, h₂, h₃, hdet3⟩ :=
    exists_three_secants P 0 hρ0 hσpos hball hPsep hPc
  obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 hp₁
  obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hq₁
  obtain ⟨a₂, ha₂, rfl⟩ := mem_image.1 hp₂
  obtain ⟨b₂, hb₂, rfl⟩ := mem_image.1 hq₂
  obtain ⟨a₃, ha₃, rfl⟩ := mem_image.1 hp₃
  obtain ⟨b₃, hb₃, rfl⟩ := mem_image.1 hq₃
  set a : Fin 3 → M₂ := ![a₁, a₂, a₃] with ha
  set b : Fin 3 → M₂ := ![b₁, b₂, b₃] with hb
  have hab : ∀ i, a i ∈ S ∧ b i ∈ S ∧ a i ≠ b i := by
    intro i
    fin_cases i
    · exact ⟨ha₁, hb₁, fun h => h₁ (by simp [a, b] at h; rw [h])⟩
    · exact ⟨ha₂, hb₂, fun h => h₂ (by simp [a, b] at h; rw [h])⟩
    · exact ⟨ha₃, hb₃, fun h => h₃ (by simp [a, b] at h; rw [h])⟩
  set t : Fin 3 → ℝ := fun i => ‖Qf (b i) - Qf (a i)‖ with ht
  set A : Fin 3 → M₂ := fun i => (t i)⁻¹ • (Qf (b i) - Qf (a i)) with hA
  have htσ : ∀ i, σ ≤ t i := fun i =>
    hQsep (b i) (hab i).2.1 (a i) (hab i).1 (hab i).2.2.symm
  have htpos : ∀ i, 0 < t i := fun i => hσpos.trans_le (htσ i)
  have hAtr : ∀ i, (A i).trace = 0 := by
    intro i
    simp only [hA, Matrix.trace_smul, Matrix.trace_sub, trace_tracelessPart, sub_zero, Qf,
      smul_zero]
  have hAn : ∀ i, ‖A i‖ = 1 := by
    intro i
    simp only [hA, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (htpos i)]
    exact inv_mul_cancel₀ (htpos i).ne'
  refine ⟨a, b, t, A, fun i => ⟨(hab i).1, (hab i).2.1⟩, fun i => ⟨hAtr i, hAn i⟩,
    fun i => ⟨htσ i, ?_⟩, ?_, ?_⟩
  · calc t i ≤ ‖Qf (b i)‖ + ‖Qf (a i)‖ := norm_sub_le _ _
      _ ≤ ρ + ρ := add_le_add (hnear _ (hab i).2.1).2.1 (hnear _ (hab i).1).2.1
      _ = 2 * ρ := by ring
  · have hcols : (Matrix.of fun i => sl2Coord (A i)) = Matrix.of ![secantDir (sl2Coord (Qf a₁))
        (sl2Coord (Qf b₁)), secantDir (sl2Coord (Qf a₂)) (sl2Coord (Qf b₂)),
        secantDir (sl2Coord (Qf a₃)) (sl2Coord (Qf b₃))] := by
      ext i k
      fin_cases i <;>
        simp [A, t, a, b, secantDir_sl2Coord (trace_tracelessPart _) (trace_tracelessPart _), Qf]
    rw [hcols]
    exact hdet3
  · intro i
    obtain ⟨-, hQα, haα, hdα⟩ := hnear _ (hab i).1
    obtain ⟨-, hQβ, haβ, hdβ⟩ := hnear _ (hab i).2.1
    have hstep : Qf (b i) - Qf (a i) = t i • A i := by
      simp only [hA, smul_smul, mul_inv_cancel₀ (htpos i).ne', one_smul]
    have key := step_matrix_bound (trace_tracelessPart _) (trace_tracelessPart _) hdα hdβ haα haβ
      (by linarith) hQα hQβ hstep (htpos i).le (hAn i)
    simp only [smul_one_add_tracelessPart] at key
    have hinv : (D0⁻¹ * a i)⁻¹ * (D0⁻¹ * b i) = (a i)⁻¹ * b i := by
      have hu' : IsUnit (D0⁻¹).det := by
        rw [Matrix.det_nonsing_inv]; exact hu.ringInverse
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D0⁻¹)⁻¹,
        Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
    rw [hinv] at key
    exact key

/-! ### Coarse boxes to three steps (L1096–1140 combined) -/

lemma norm_le_of_entries {X : M₂} {c : ℝ} (h : ∀ k l, |X k l| ≤ c) : ‖X‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 0)
  have hsq : ‖X‖ ^ 2 ≤ (2 * c) ^ 2 := by
    rw [frobenius_sq_fin_two]
    have e : ∀ k l, X k l ^ 2 ≤ c ^ 2 := fun k l => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h k l) 2
    nlinarith [e 0 0, e 0 1, e 1 0, e 1 1]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- For `|det D| = 1`, the inverse has the same Frobenius norm as `D`. -/
lemma norm_inv_eq_of_abs_det_one {D : M₂} (hD : |D.det| = 1) : ‖D⁻¹‖ = ‖D‖ := by
  have hne : D.det ≠ 0 := by intro h; rw [h, abs_zero] at hD; norm_num at hD
  rw [Matrix.inv_def, Ring.inverse_eq_inv', norm_smul, Real.norm_eq_abs, abs_inv, hD, inv_one,
    one_mul, Matrix.adjugate_fin_two]
  have h1 := frobenius_sq_fin_two (!![D 1 1, -D 0 1; -D 1 0, D 0 0])
  have h2 := frobenius_sq_fin_two D
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, even_two, Even.neg_pow] at h1
  have : ‖!![D 1 1, -D 0 1; -D 1 0, D 0 0]‖ ^ 2 = ‖D‖ ^ 2 := by rw [h1, h2]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **From good words to three steps** (L1096–1140). Words `w ∈ G` have coarse boxes
`g w ∈ Γ`, fine boxes `f w` with at most `m` words each, and derivative matrices `D w` in the
fine matrix cells of width `W` with index arrays `ι (f w)`, entries bounded by `M ≥ 1` and
`|det| = 1`. Two words in the same coarse box share the fine-box data other than the matrix
indices (`hcoarse`), the determinant, and a pivot `(i, j)` of modulus `≥ 1/√2`, and their
retained entries (row `i` and column `j`) differ by at most `w₀` (`hbox`). Put
`δ = 4 (1 + 3M²) w₀`, `ρ = 2M δ ≤ 1/2` and `σ = W/(8M)`. If `16 #Γ m · 64 (1 + ρ/σ)² < #G`, there
are three pairs of words `(aᵢ, bᵢ)` in one coarse box, steps `tᵢ ∈ [σ, 2ρ]` (eq:steps) and unit
trace-zero `Aᵢ` with coordinate determinant `≥ 1/4`, such that
`‖D(aᵢ)⁻¹ D(bᵢ) - I - tᵢ Aᵢ‖ ≤ 14 ρ tᵢ`. -/
theorem exists_three_word_steps {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (G : Finset α) (Γ : Finset γ) (g : α → γ) (hg : ∀ w ∈ G, g w ∈ Γ) (f : α → β)
    (ι : β → Fin 2 → Fin 2 → ℤ) (D : α → M₂) {W m M w0 : ℝ} (hW : 0 < W) (hM1 : 1 ≤ M)
    (hcell : ∀ w ∈ G, ∀ i j, ι (f w) i j * W ≤ D w i j ∧ D w i j < (ι (f w) i j + 1) * W)
    (hcoarse : ∀ w ∈ G, ∀ w' ∈ G, g w = g w' → ι (f w) = ι (f w') → f w = f w')
    (hm : ∀ b, ((G.filter fun w => f w = b).card : ℝ) ≤ m) (hm0 : 0 ≤ m)
    (hent : ∀ w ∈ G, ∀ k l, |D w k l| ≤ M) (hdet1 : ∀ w ∈ G, |(D w).det| = 1)
    (hbox : ∀ w ∈ G, ∀ w' ∈ G, g w = g w' → (D w).det = (D w').det ∧
      ∃ i j, 1 / √2 ≤ |D w i j| ∧ 1 / √2 ≤ |D w' i j| ∧
        ∀ k l, (k = i ∨ l = j) → |D w k l - D w' k l| ≤ w0)
    (hsmall : 2 * M * (4 * (1 + 3 * M ^ 2) * w0) ≤ 1 / 2)
    (hcard : 16 * Γ.card * m *
      (64 * (1 + 2 * M * (4 * (1 + 3 * M ^ 2) * w0) / (W / (8 * M))) ^ 2) < G.card) :
    ∃ (a b : Fin 3 → α) (t : Fin 3 → ℝ) (A : Fin 3 → M₂),
      (∀ i, a i ∈ G ∧ b i ∈ G ∧ g (a i) = g (b i)) ∧ (∀ i, (A i).trace = 0 ∧ ‖A i‖ = 1) ∧
      (∀ i, W / (8 * M) ≤ t i ∧ t i ≤ 2 * (2 * M * (4 * (1 + 3 * M ^ 2) * w0))) ∧
      1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i))ᵀ.det| ∧
      ∀ i, ‖(D (a i))⁻¹ * D (b i) - 1 - t i • A i‖ ≤
        14 * (2 * M * (4 * (1 + 3 * M ^ 2) * w0)) * t i := by
  classical
  have hG : G.Nonempty := by
    rw [← Finset.card_pos]
    have h0 : (0 : ℝ) ≤ 16 * Γ.card * m *
        (64 * (1 + 2 * M * (4 * (1 + 3 * M ^ 2) * w0) / (W / (8 * M))) ^ 2) := by
      positivity
    exact_mod_cast h0.trans_lt hcard
  obtain ⟨c, hc, S, hS, hcount, hsep⟩ :=
    exists_separated_words G Γ g hg f ι D hW hcell hcoarse hm hG
  have hSG : ∀ w ∈ S, w ∈ G ∧ g w = c := fun w hw => by
    have := hS hw; simp only [mem_filter] at this; exact this
  set δ := 4 * (1 + 3 * M ^ 2) * w0 with hδ
  -- `S` is large
  have hScard : 64 * (1 + 2 * M * δ / (W / (8 * M))) ^ 2 < S.card := by
    by_contra hle
    push Not at hle
    have hΓm : 0 ≤ 16 * (Γ.card : ℝ) * m := by positivity
    have := mul_le_mul_of_nonneg_left hle hΓm
    linarith
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) hScard
    exact_mod_cast this
  obtain ⟨w₀, hw₀⟩ := hSne
  set Dset := S.image D with hDset
  have hinjD : Set.InjOn D (S : Set α) := by
    intro w hw w' hw' h
    by_contra hne
    have := hsep w hw w' hw' hne
    rw [h, sub_self, norm_zero] at this
    linarith
  -- diameter of the coarse box
  have hdiam : ∀ w ∈ S, ‖D w - D w₀‖ ≤ δ := by
    intro w hw
    obtain ⟨hwG, hwc⟩ := hSG w hw
    obtain ⟨hw₀G, hw₀c⟩ := hSG w₀ hw₀
    obtain ⟨hdet, i, j, hp, hp', hret⟩ := hbox w hwG w₀ hw₀G (hwc.trans hw₀c.symm)
    have := pivot_box_diam i j hdet (le_of_eq (hdet1 w hwG)) hp hp' (hent w hwG) (hent w₀ hw₀G)
      hret
    have h2 := norm_le_of_entries (X := D w - D w₀) (fun k l => by simpa using this k l)
    rw [hδ]; linarith
  have hu : |(D w₀).det| = 1 := hdet1 w₀ (hSG w₀ hw₀).1
  have hdet0 : (D w₀).det ≠ 0 := by intro h; rw [h, abs_zero] at hu; norm_num at hu
  have hD0M : ‖D w₀‖ ≤ 2 * M := norm_le_of_entries (hent w₀ (hSG w₀ hw₀).1)
  have hD0Mi : ‖(D w₀)⁻¹‖ ≤ 2 * M := by rw [norm_inv_eq_of_abs_det_one hu]; exact hD0M
  have hσeq : W / (4 * (2 * M)) = W / (8 * M) := by ring_nf
  obtain ⟨a', b', t, A, hab', hA, ht, hdet3, hstep⟩ := exists_three_steps Dset
    (mem_image_of_mem D hw₀) hW (by linarith)
    (fun D' hD' => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hD'
      exact ((hbox w (hSG w hw).1 w₀ (hSG w₀ hw₀).1 ((hSG w hw).2.trans (hSG w₀ hw₀).2.symm)).1))
    hdet0 hD0M hD0Mi
    (fun D' hD' => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hD'; exact hdiam w hw)
    hsmall
    (fun D' hD' D'' hD'' hne => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hD'
      obtain ⟨w', hw', rfl⟩ := mem_image.1 hD''
      exact (hsep w hw w' hw' (fun h => hne (by rw [h]))).le)
    (by rw [hσeq, Finset.card_image_of_injOn hinjD]; exact hScard)
  -- pull the matrices back to words
  have hpre : ∀ P ∈ Dset, ∃ w ∈ S, D w = P := fun P hP => by
    obtain ⟨w, hw, h⟩ := mem_image.1 hP; exact ⟨w, hw, h⟩
  have : Nonempty α := ⟨w₀⟩
  choose! pre hpreS hpreD using hpre
  refine ⟨fun i => pre (a' i), fun i => pre (b' i), t, A, fun i => ?_, hA, fun i => ?_, hdet3,
    fun i => ?_⟩
  · obtain ⟨ha, hb⟩ := hab' i
    exact ⟨(hSG _ (hpreS _ ha)).1, (hSG _ (hpreS _ hb)).1,
      (hSG _ (hpreS _ ha)).2.trans (hSG _ (hpreS _ hb)).2.symm⟩
  · obtain ⟨h1, h2⟩ := ht i
    rw [hσeq] at h1
    exact ⟨h1, h2⟩
  · obtain ⟨ha, hb⟩ := hab' i
    simp only
    rw [hpreD _ ha, hpreD _ hb]
    exact hstep i

/-! ### Coarse matrix boxes (L1100–1107) -/

/-- The pivot rule: the first entry (in the order `00, 01, 10, 11`) of modulus `≥ 1/√2`. -/
noncomputable def pivotOf (D : M₂) : Fin 2 × Fin 2 :=
  if 1 / √2 ≤ |D 0 0| then (0, 0) else if 1 / √2 ≤ |D 0 1| then (0, 1)
  else if 1 / √2 ≤ |D 1 0| then (1, 0) else (1, 1)

lemma pivotOf_spec {D : M₂} (hD : |D.det| = 1) : 1 / √2 ≤ |D (pivotOf D).1 (pivotOf D).2| := by
  have hF := abs_det_le_half_frobenius_sq D
  rw [hD, frobenius_sq_fin_two] at hF
  have hs : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have key : ∀ x : ℝ, x ^ 2 ≥ 1 / 2 → 1 / √2 ≤ |x| := by
    intro x hx
    have h0 : 0 ≤ 1 / √2 := by positivity
    rw [← sq_le_sq₀ h0 (abs_nonneg x), sq_abs, hs]
    linarith
  unfold pivotOf
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · push Not at h1 h2 h3
    apply key
    have e : ∀ x : ℝ, |x| < 1 / √2 → x ^ 2 < 1 / 2 := by
      intro x hx
      rw [← hs, ← sq_abs]
      exact pow_lt_pow_left₀ hx (abs_nonneg _) two_ne_zero
    have := e _ h1; have := e _ h2; have := e _ h3
    show D 1 1 ^ 2 ≥ 1 / 2
    linarith

/-- The coarse data of a matrix (L1100–1103): the pivot, the determinant sign, and the bins of
width `w₀` of the retained entries (the pivot's row and column; the opposite entry is recorded
as `0`). -/
noncomputable def coarseMat (w0 : ℝ) (D : M₂) : (Fin 2 × Fin 2) × Bool × (Fin 2 → Fin 2 → ℤ) :=
  (pivotOf D, decide (0 < D.det),
    fun k l => if k = (pivotOf D).1 ∨ l = (pivotOf D).2 then ⌊D k l / w0⌋ else 0)

/-- Matrices with the same coarse data satisfy the hypotheses of `pivot_box_diam`. -/
theorem coarseMat_box {w0 : ℝ} (hw0 : 0 < w0) {D D' : M₂} (hD : |D.det| = 1)
    (hD' : |D'.det| = 1) (h : coarseMat w0 D = coarseMat w0 D') :
    D.det = D'.det ∧ ∃ i j, 1 / √2 ≤ |D i j| ∧ 1 / √2 ≤ |D' i j| ∧
      ∀ k l, (k = i ∨ l = j) → |D k l - D' k l| ≤ w0 := by
  simp only [coarseMat, Prod.mk.injEq] at h
  obtain ⟨hp, hs, hb⟩ := h
  refine ⟨?_, (pivotOf D).1, (pivotOf D).2, pivotOf_spec hD, ?_, ?_⟩
  · have hsign : (0 < D.det ↔ 0 < D'.det) := by simpa using hs
    rcases abs_eq (zero_le_one) |>.1 hD with h1 | h1 <;>
      rcases abs_eq (zero_le_one) |>.1 hD' with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hsign; norm_num at hsign
    · rw [h1, h2] at hsign; norm_num at hsign
    · rw [h1, h2]
  · rw [hp]; exact pivotOf_spec hD'
  · intro k l hkl
    have := congrFun (congrFun hb k) l
    rw [← hp] at this
    simp only [hkl, ↓reduceIte] at this
    have h1 := Int.floor_le (D k l / w0)
    have h2 := Int.lt_floor_add_one (D k l / w0)
    have h3 := Int.floor_le (D' k l / w0)
    have h4 := Int.lt_floor_add_one (D' k l / w0)
    rw [this] at h1 h2
    have e1 : D k l = D k l / w0 * w0 := by field_simp
    have e2 : D' k l = D' k l / w0 * w0 := by field_simp
    rw [abs_le]
    constructor <;> nlinarith

/-- The bin array with retained values `v` for the pivot `p`. -/
def retArr (p : Fin 2 × Fin 2) (v : Fin 3 → ℤ) : Fin 2 → Fin 2 → ℤ :=
  fun k l => if k = p.1 ∧ l = p.2 then v 0 else if k = p.1 then v 1 else if l = p.2 then v 2
    else 0

lemma retArr_eq (p : Fin 2 × Fin 2) (F : Fin 2 → Fin 2 → ℤ) :
    retArr p ![F p.1 p.2, F p.1 (p.2 + 1), F (p.1 + 1) p.2] =
      fun k l => if k = p.1 ∨ l = p.2 then F k l else 0 := by
  rcases p with ⟨a, b⟩
  ext k l
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;> simp [retArr]

/-- The possible coarse matrix data with bins in `[-L, L]`. -/
def coarseMatSet (L : ℕ) : Finset ((Fin 2 × Fin 2) × Bool × (Fin 2 → Fin 2 → ℤ)) :=
  ((Finset.univ : Finset (Fin 2 × Fin 2)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(L : ℤ)) L)).image
    fun x => (x.1, x.2.1, retArr x.1 x.2.2)

lemma card_coarseMatSet_le (L : ℕ) : (coarseMatSet L).card ≤ 8 * (2 * L + 1) ^ 3 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  have e2 : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
  simp [Finset.card_product, Fintype.card_piFinset, Int.card_Icc, e2]
  ring

lemma abs_floor_le_of_abs_le {y M : ℝ} (hy : |y| ≤ M) : |(⌊y⌋ : ℤ)| ≤ (⌊M⌋₊ + 1 : ℕ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hy
  have h1 := Nat.lt_floor_add_one M
  have h2 := Int.floor_le y
  have h3 := Int.lt_floor_add_one y
  have hy' := abs_le.1 hy
  rw [abs_le]
  constructor
  · have : (-(((⌊M⌋₊ + 1 : ℕ) : ℤ)) : ℝ) < (⌊y⌋ : ℝ) + 1 := by push_cast; linarith
    have : -(((⌊M⌋₊ + 1 : ℕ) : ℤ)) < ⌊y⌋ + 1 := by exact_mod_cast this
    omega
  · have : (⌊y⌋ : ℝ) < (((⌊M⌋₊ + 1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le

/-- Matrices with entries bounded by `M` have coarse data in `coarseMatSet (⌊M/w₀⌋ + 1)`; there
are at most `8 (2L + 1)³` of these (`card_coarseMatSet_le`), i.e. `e^{3T + o(T)}` for
`w₀ = e^{-T}` and `M = e^{o(T)}` (L1105–1106). -/
lemma coarseMat_mem {w0 M : ℝ} (hw0 : 0 < w0) {D : M₂} (hD : ∀ k l, |D k l| ≤ M) :
    coarseMat w0 D ∈ coarseMatSet (⌊M / w0⌋₊ + 1) := by
  set p := pivotOf D
  set F : Fin 2 → Fin 2 → ℤ := fun k l => ⌊D k l / w0⌋ with hF
  have hFb : ∀ k l, |F k l| ≤ ((⌊M / w0⌋₊ + 1 : ℕ) : ℤ) := by
    intro k l
    apply abs_floor_le_of_abs_le
    rw [abs_div, abs_of_pos hw0]
    exact div_le_div_of_nonneg_right (hD k l) hw0.le
  refine mem_image.2 ⟨(p, decide (0 < D.det), ![F p.1 p.2, F p.1 (p.2 + 1), F (p.1 + 1) p.2]),
    ?_, ?_⟩
  · simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_Icc]
    intro m
    have hb : ∀ k l, -((⌊M / w0⌋₊ : ℤ)) - 1 ≤ F k l ∧ F k l ≤ (⌊M / w0⌋₊ : ℤ) + 1 := by
      intro k l
      have := abs_le.1 (hFb k l)
      push_cast at this
      constructor <;> linarith [this.1, this.2]
    have h0 := hb p.1 p.2
    have h1 := hb p.1 (p.2 + 1)
    have h2 := hb (p.1 + 1) p.2
    fin_cases m <;> simp <;> omega
  · simp only [coarseMat]
    rw [retArr_eq]

/-- **The combinatorial core with the paper's coarse boxes** (L1096–1140). The coarse box of a
word is its endpoint cell `pos w ∈ P` together with `coarseMat w₀ (D w)` (pivot, determinant
sign, bins of width `w₀` of the three retained entries). There are at most
`#P · 8 (2L + 1)³` coarse boxes, `L = ⌊M/w₀⌋ + 1`. The fine box of a word is determined by its
endpoint cell, its determinant and its matrix indices (`hfine`). With `δ = 4 (1 + 3M²) w₀`,
`ρ = 2M δ ≤ 1/2`, `σ = W/(8M)`, if `16 #Γ m · 64 (1 + ρ/σ)² < #G`, then there are three pairs of
words with a common endpoint cell, steps `tᵢ ∈ [σ, 2ρ]`, unit trace-zero `Aᵢ` with coordinate
determinant `≥ 1/4`, and `‖D(aᵢ)⁻¹ D(bᵢ) - I - tᵢ Aᵢ‖ ≤ 14 ρ tᵢ`. -/
theorem exists_three_word_steps_coarse {α β π : Type*} [DecidableEq β] [DecidableEq π]
    (G : Finset α) (P : Finset π) (pos : α → π) (hpos : ∀ w ∈ G, pos w ∈ P) (f : α → β)
    (ι : β → Fin 2 → Fin 2 → ℤ) (D : α → M₂) {W m M w0 : ℝ} (hW : 0 < W) (hw0 : 0 < w0)
    (hM1 : 1 ≤ M)
    (hcell : ∀ w ∈ G, ∀ i j, ι (f w) i j * W ≤ D w i j ∧ D w i j < (ι (f w) i j + 1) * W)
    (hfine : ∀ w ∈ G, ∀ w' ∈ G, pos w = pos w' → (D w).det = (D w').det →
      ι (f w) = ι (f w') → f w = f w')
    (hm : ∀ b, ((G.filter fun w => f w = b).card : ℝ) ≤ m) (hm0 : 0 ≤ m)
    (hent : ∀ w ∈ G, ∀ k l, |D w k l| ≤ M) (hdet1 : ∀ w ∈ G, |(D w).det| = 1)
    (hsmall : 2 * M * (4 * (1 + 3 * M ^ 2) * w0) ≤ 1 / 2)
    (hcard : 16 * (P.card * (8 * (2 * (⌊M / w0⌋₊ + 1) + 1) ^ 3 : ℕ)) * m *
      (64 * (1 + 2 * M * (4 * (1 + 3 * M ^ 2) * w0) / (W / (8 * M))) ^ 2) < G.card) :
    ∃ (a b : Fin 3 → α) (t : Fin 3 → ℝ) (A : Fin 3 → M₂),
      (∀ i, a i ∈ G ∧ b i ∈ G ∧ pos (a i) = pos (b i)) ∧ (∀ i, (A i).trace = 0 ∧ ‖A i‖ = 1) ∧
      (∀ i, W / (8 * M) ≤ t i ∧ t i ≤ 2 * (2 * M * (4 * (1 + 3 * M ^ 2) * w0))) ∧
      1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i))ᵀ.det| ∧
      ∀ i, ‖(D (a i))⁻¹ * D (b i) - 1 - t i • A i‖ ≤
        14 * (2 * M * (4 * (1 + 3 * M ^ 2) * w0)) * t i := by
  classical
  set L := ⌊M / w0⌋₊ + 1 with hL
  set Γ := P ×ˢ coarseMatSet L with hΓ
  have hΓcard : (Γ.card : ℝ) ≤ (P.card * (8 * (2 * L + 1) ^ 3 : ℕ) : ℕ) := by
    rw [hΓ, Finset.card_product]
    exact_mod_cast Nat.mul_le_mul_left _ (card_coarseMatSet_le L)
  obtain ⟨a, b, t, A, hab, hA, ht, hdet3, hstep⟩ := exists_three_word_steps G Γ
    (fun w => (pos w, coarseMat w0 (D w))) (fun w hw => mem_product.2 ⟨hpos w hw,
      coarseMat_mem hw0 (hent w hw)⟩) f ι D hW hM1 hcell
    (fun w hw w' hw' hg hι => by
      simp only [Prod.mk.injEq] at hg
      exact hfine w hw w' hw' hg.1
        (coarseMat_box hw0 (hdet1 w hw) (hdet1 w' hw') hg.2).1 hι)
    hm hm0 hent hdet1
    (fun w hw w' hw' hg => by
      simp only [Prod.mk.injEq] at hg
      exact coarseMat_box hw0 (hdet1 w hw) (hdet1 w' hw') hg.2)
    hsmall
    (by
      refine lt_of_le_of_lt ?_ hcard
      have hX : 0 ≤ 64 * (1 + 2 * M * (4 * (1 + 3 * M ^ 2) * w0) / (W / (8 * M))) ^ 2 := by
        positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΓcard (by norm_num : (0 : ℝ) ≤ 16)) hm0) hX
      push_cast at this ⊢
      linarith)
  refine ⟨a, b, t, A, fun i => ⟨(hab i).1, (hab i).2.1, ?_⟩, hA, ht, hdet3, hstep⟩
  have := (hab i).2.2
  simp only [Prod.mk.injEq] at this
  exact this.1

/-! ### Composition near the source: rescaling (L1162–1175) -/

namespace ConservativePair

variable (F : ConservativePair)

/-- **Rescaling** (L1162–1175). If the lift `H` of `w` satisfies `|H(x̃) + n - x̃| ≤ e₀` and
`‖D_y H - I - tA‖ ≤ η` on the ball of radius `4ρ` about `x̃`, then for every `R ∈ (0, ρ]` the
rescaled return satisfies, on the ball of radius 4, `|G(z) - z - tAz| ≤ e₀/R + 4η` and
`‖D_z G - I - tA‖ ≤ η`. -/
lemma returnMap_estimates (x0 : R2) (w : List (Bool × Bool)) (n : Fin 2 → ℤ) {R t e0 η ρ : ℝ}
    (hR : 0 < R) (hRρ : R ≤ ρ) (A : R2 →L[ℝ] R2)
    (hval : ‖(F.signedCM w).toFun x0 + lat n - x0‖ ≤ e0)
    (hder : ∀ y ∈ Metric.closedBall x0 (4 * ρ),
      ‖fderiv ℝ (F.signedCM w).toFun y - ContinuousLinearMap.id ℝ R2 - t • A‖ ≤ η) :
    ∀ z ∈ Metric.closedBall (0 : R2) 4,
      ‖F.returnMap x0 w n R z - z - t • A z‖ ≤ e0 / R + 4 * η ∧
      ‖fderiv ℝ (F.returnMap x0 w n R) z - ContinuousLinearMap.id ℝ R2 - t • A‖ ≤ η := by
  have hfd : ∀ z, fderiv ℝ (F.returnMap x0 w n R) z =
      fderiv ℝ (F.signedCM w).toFun (x0 + R • z) := by
    intro z
    have := F.fderiv_returnMap_iterate x0 w n hR.ne' 1 z
    simpa only [Function.iterate_one] using this
  have hin : ∀ z ∈ Metric.closedBall (0 : R2) 4, x0 + R • z ∈ Metric.closedBall x0 (4 * ρ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) (hder x0 (Metric.mem_closedBall_self (by linarith)))
  have hGd : Differentiable ℝ (F.returnMap x0 w n R) := by
    have hH : Differentiable ℝ (F.signedCM w).toFun :=
      (F.signedCM w).contDiff_toFun.differentiable (by norm_num)
    have hin : Differentiable ℝ (fun z : R2 => x0 + R • z) :=
      (differentiable_id.const_smul R).const_add x0
    exact (((hH.comp hin).add_const (lat n)).sub_const x0).const_smul R⁻¹
  have hderG : ∀ z ∈ Metric.closedBall (0 : R2) 4,
      ‖fderiv ℝ (F.returnMap x0 w n R) z - ContinuousLinearMap.id ℝ R2 - t • A‖ ≤ η := by
    intro z hz
    rw [hfd]
    exact hder _ (hin z hz)
  intro z hz
  refine ⟨?_, hderG z hz⟩
  set ψ : R2 → R2 := fun z => F.returnMap x0 w n R z - z - (t • A) z with hψ
  have hψd : ∀ z, HasFDerivAt ψ (fderiv ℝ (F.returnMap x0 w n R) z -
      ContinuousLinearMap.id ℝ R2 - t • A) z := fun z =>
    (((hGd z).hasFDerivAt.sub (hasFDerivAt_id z)).sub (t • A).hasFDerivAt)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Metric.closedBall 0 4)
    (fun z _ => (hψd z).differentiableAt) (fun z hz => by rw [(hψd z).fderiv]; exact hderG z hz)
    (convex_closedBall 0 4) (Metric.mem_closedBall_self (by norm_num)) hz
  have hψ0 : ψ 0 = R⁻¹ • ((F.signedCM w).toFun x0 + lat n - x0) := by
    simp [hψ, returnMap]
  have hψ0n : ‖ψ 0‖ ≤ e0 / R := by
    rw [hψ0, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hval hR.le
  have hz4 : ‖z - 0‖ ≤ 4 := by rw [sub_zero]; exact mem_closedBall_zero_iff.1 hz
  have : ‖ψ z‖ ≤ e0 / R + 4 * η := by
    calc ‖ψ z‖ = ‖ψ 0 + (ψ z - ψ 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ψ 0‖ + ‖ψ z - ψ 0‖ := norm_add_le _ _
      _ ≤ e0 / R + η * 4 := add_le_add hψ0n (hmv.trans (mul_le_mul_of_nonneg_left hz4 hη0))
      _ = e0 / R + 4 * η := by ring
  simpa [hψ] using this

/-- **`ReturnsAt` from estimates on the lifts** (L1142–1175, after the choice of words). Suppose
that, for all large `r`, the lift `H_{i,r}` of `h_{i,r}` with the shift `n_{i,r}` satisfies
`|H(x̃) + n - x̃| ≤ e₀` and `‖D_y H - I - tA‖ ≤ η` on the ball of radius `4 e^{-5T/2}`, with
`e₀ / (e^{-7T/2} t) → 0` and `η / t → 0`. Then `ReturnsAt x̃`. -/
theorem returnsAt_of_estimates (x0 : R2) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (A : Fin 3 → (R2 →L[ℝ] R2)) (hA : LinearIndependent ℝ A)
    (htr : ∀ i, LinearMap.trace ℝ R2 (A i : R2 →ₗ[ℝ] R2) = 0)
    (h : Fin 3 → ℕ → List (Bool × Bool)) (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ)
    (ht : ∀ i r, 0 < t i r) (ht0 : ∀ i, Tendsto (t i) atTop (𝓝 0)) (e0 η : Fin 3 → ℕ → ℝ)
    (hval : ∀ i, ∀ᶠ r in atTop, ‖(F.signedCM (h i r)).toFun x0 + lat (n i r) - x0‖ ≤ e0 i r)
    (hder : ∀ i, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T r)),
      ‖fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 - t i r • A i‖ ≤
        η i r)
    (he0 : ∀ i, Tendsto (fun r => e0 i r / (Real.exp (-(7 / 2) * T r) * t i r)) atTop (𝓝 0))
    (hη : ∀ i, Tendsto (fun r => η i r / t i r) atTop (𝓝 0)) :
    F.ReturnsAt x0 := by
  refine ⟨T, A, h, n, t, hT, hA, htr, ht, ht0, ?_⟩
  intro R hRwin i ε hε
  have h1 := (he0 i).eventually (Iic_mem_nhds (half_pos hε))
  have h2 := (hη i).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  filter_upwards [hRwin, hval i, hder i, h1, h2] with r hRr hv hd h1 h2 z hz
  have hRpos : 0 < R r := lt_of_lt_of_le (Real.exp_pos _) hRr.1
  have htr' := ht i r
  obtain ⟨a1, a2⟩ := F.returnMap_estimates x0 (h i r) (n i r) hRpos hRr.2 (A i) hv hd z hz
  have he00 : 0 ≤ e0 i r := (norm_nonneg _).trans hv
  have hE := Real.exp_pos (-(7 / 2) * T r)
  have h1' : e0 i r ≤ ε / 2 * (Real.exp (-(7 / 2) * T r) * t i r) := by
    have h1'' : e0 i r / (Real.exp (-(7 / 2) * T r) * t i r) ≤ ε / 2 := h1
    have := (div_le_iff₀ (by positivity)).1 h1''
    linarith
  have h2' : η i r ≤ ε / 8 * t i r := by
    have h2'' : η i r / t i r ≤ ε / 8 := h2
    have := (div_le_iff₀ htr').1 h2''
    linarith
  have hdivR : e0 i r / R r ≤ e0 i r / Real.exp (-(7 / 2) * T r) :=
    div_le_div_of_nonneg_left he00 hE hRr.1
  have h3 : e0 i r / Real.exp (-(7 / 2) * T r) ≤ ε / 2 * t i r := by
    rw [div_le_iff₀ hE]; nlinarith
  refine ⟨?_, ?_⟩
  · calc _ ≤ e0 i r / R r + 4 * η i r := a1
      _ ≤ ε / 2 * t i r + 4 * (ε / 8 * t i r) := by linarith
      _ = t i r * ε := by ring
  · calc _ ≤ η i r := a2
      _ ≤ ε / 8 * t i r := h2'
      _ ≤ t i r * ε := by nlinarith

end ConservativePair

/-! ### Limits of the step directions -/

/-- The linear map of a matrix on `R2`. -/
noncomputable def matCLM (P : M₂) : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' P)

lemma trace_matCLM (P : M₂) : LinearMap.trace ℝ R2 (matCLM P : R2 →ₗ[ℝ] R2) = P.trace := by
  simp [matCLM]

/-- The trace-zero matrix with coordinates `v` (inverse of `sl2Coord`). -/
noncomputable def sl2MatL : (Fin 3 → ℝ) →ₗ[ℝ] M₂ where
  toFun v := !![v 0 / √2, v 1; v 2, -(v 0 / √2)]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma sl2MatL_sl2Coord {Q : M₂} (hQ : Q.trace = 0) : sl2MatL (sl2Coord Q) = Q := by
  rw [Matrix.trace_fin_two] at hQ
  have h2 : √2 ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2MatL, sl2Coord, h2]; linarith

lemma trace_sl2MatL (v : Fin 3 → ℝ) : (sl2MatL v).trace = 0 := by
  simp [sl2MatL, Matrix.trace_fin_two]

lemma sl2MatL_injective : Function.Injective sl2MatL := by
  intro v w h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h2 : √2 ≠ 0 := by positivity
  simp [sl2MatL, h2] at h00 h01 h10
  ext k; fin_cases k
  · exact h00
  · exact h01
  · exact h10

/-- The linear map `v ↦ matCLM (sl2MatL v)`. -/
noncomputable def sl2CLM : (Fin 3 → ℝ) →ₗ[ℝ] (R2 →L[ℝ] R2) :=
  (LinearMap.toContinuousLinearMap : (R2 →ₗ[ℝ] R2) ≃ₗ[ℝ] (R2 →L[ℝ] R2)).toLinearMap ∘ₗ
    (Matrix.toLin' : M₂ ≃ₗ[ℝ] (R2 →ₗ[ℝ] R2)).toLinearMap ∘ₗ sl2MatL

lemma sl2CLM_apply (v : Fin 3 → ℝ) : sl2CLM v = matCLM (sl2MatL v) := rfl

lemma sl2CLM_injective : Function.Injective sl2CLM := by
  intro v w h
  apply sl2MatL_injective
  apply Matrix.toLin'.injective
  apply LinearMap.toContinuousLinearMap.injective
  exact h

/-- **The limit basis** (L1146–1147). Unit trace-zero directions `A_{i,r}` whose coordinates
have determinant at least `1/4` in modulus have a common convergent subsequence; the limits are
trace-zero and linearly independent. -/
theorem exists_limit_basis (A : Fin 3 → ℕ → M₂) (htr : ∀ i r, (A i r).trace = 0)
    (hn : ∀ i r, ‖A i r‖ = 1)
    (hdet : ∀ r, 1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i r))ᵀ.det|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Fin 3 → (R2 →L[ℝ] R2),
      (∀ i, LinearMap.trace ℝ R2 (L i : R2 →ₗ[ℝ] R2) = 0) ∧ LinearIndependent ℝ L ∧
      ∀ i, Tendsto (fun r => matCLM (A i (φ r))) atTop (𝓝 (L i)) := by
  set y : ℕ → Fin 3 → Fin 3 → ℝ := fun r i => sl2Coord (A i r) with hy
  set K : Set (Fin 3 → Fin 3 → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-2) 2 with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hyK : ∀ r, y r ∈ K := by
    intro r i _ k _
    have h00 := abs_apply_le_frobenius (A i r) 0 0
    have h01 := abs_apply_le_frobenius (A i r) 0 1
    have h10 := abs_apply_le_frobenius (A i r) 1 0
    rw [hn] at h00 h01 h10
    have hs : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
    rw [Set.mem_Icc, ← abs_le]
    fin_cases k
    · simp only [hy, sl2Coord]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [abs_mul, abs_of_nonneg hs0]
      nlinarith [abs_nonneg (A i r 0 0)]
    · simp [hy, sl2Coord]; linarith
    · simp [hy, sl2Coord]; linarith
  obtain ⟨yL, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hyK
  refine ⟨φ, hφ, fun i => sl2CLM (yL i), fun i => ?_, ?_, fun i => ?_⟩
  · show LinearMap.trace ℝ R2 (sl2CLM (yL i) : R2 →ₗ[ℝ] R2) = 0
    rw [sl2CLM_apply, trace_matCLM, trace_sl2MatL]
  · -- the limit determinant is at least `1/4`
    have hcont : Continuous fun v : Fin 3 → Fin 3 → ℝ => |(Matrix.of v)ᵀ.det| :=
      continuous_abs.comp (Continuous.matrix_det (Continuous.matrix_transpose continuous_id))
    have hd : 1 / 4 ≤ |(Matrix.of yL)ᵀ.det| :=
      ge_of_tendsto ((hcont.tendsto _).comp hlim) (Eventually.of_forall fun r => hdet (φ r))
    have hne : (Matrix.of yL)ᵀ.det ≠ 0 := by
      intro h; rw [h, abs_zero] at hd; norm_num at hd
    have hli : LinearIndependent ℝ yL := Matrix.linearIndependent_cols_of_det_ne_zero hne
    exact hli.map' sl2CLM (LinearMap.ker_eq_bot.2 sl2CLM_injective)
  · have hc : Continuous sl2CLM := LinearMap.continuous_of_finiteDimensional _
    have h1 : Tendsto (fun r => y (φ r) i) atTop (𝓝 (yL i)) :=
      ((continuous_apply i).tendsto _).comp hlim
    have h2 := (hc.tendsto _).comp h1
    refine h2.congr fun r => ?_
    simp only [Function.comp, hy, sl2CLM_apply, sl2MatL_sl2Coord (htr i (φ r))]

/-! ### `ReturnsAt` from the step data -/

namespace ConservativePair

variable (F : ConservativePair)

/-- `ReturnsAt` from estimates in the approximate directions `A_{i,r} → Lᵢ`. -/
theorem returnsAt_of_approx (x0 : R2) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (A : Fin 3 → ℕ → (R2 →L[ℝ] R2)) (L : Fin 3 → (R2 →L[ℝ] R2)) (hL : LinearIndependent ℝ L)
    (htrL : ∀ i, LinearMap.trace ℝ R2 (L i : R2 →ₗ[ℝ] R2) = 0)
    (hAL : ∀ i, Tendsto (A i) atTop (𝓝 (L i)))
    (h : Fin 3 → ℕ → List (Bool × Bool)) (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ)
    (ht : ∀ i r, 0 < t i r) (ht0 : ∀ i, Tendsto (t i) atTop (𝓝 0)) (e0 η : Fin 3 → ℕ → ℝ)
    (hval : ∀ i, ∀ᶠ r in atTop, ‖(F.signedCM (h i r)).toFun x0 + lat (n i r) - x0‖ ≤ e0 i r)
    (hder : ∀ i, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T r)),
      ‖fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 - t i r • A i r‖ ≤
        η i r)
    (he0 : ∀ i, Tendsto (fun r => e0 i r / (Real.exp (-(7 / 2) * T r) * t i r)) atTop (𝓝 0))
    (hη : ∀ i, Tendsto (fun r => η i r / t i r) atTop (𝓝 0)) :
    F.ReturnsAt x0 := by
  refine F.returnsAt_of_estimates x0 T hT L hL htrL h n t ht ht0 e0
    (fun i r => η i r + t i r * ‖A i r - L i‖) hval (fun i => ?_) he0 (fun i => ?_)
  · filter_upwards [hder i] with r hr y hy
    have heq : fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 - t i r • L i =
        (fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 - t i r • A i r) +
          t i r • (A i r - L i) := by
      rw [smul_sub]; abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add (hr y hy) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht i r)]
  · have hAL' : Tendsto (fun r => ‖A i r - L i‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hAL i)
    have := (hη i).add hAL'
    rw [add_zero] at this
    refine this.congr fun r => ?_
    field_simp [(ht i r).ne']

/-- **`prop:returns`, final assembly** (L1142–1175). Along any sequence of indices, suppose
three unit trace-zero step directions `A_{i,r}` (Frobenius norm) whose coordinates have
determinant at least `1/4` in modulus (`lem:directions`), words `h_{i,r}` with shifts `n_{i,r}`,
and steps `t_{i,r} > 0`, `t_{i,r} → 0`, satisfy the value and derivative estimates of (eq:hess)
and `D_x h = I + tA + o(t)` in the form: `|H(x̃) + n - x̃| ≤ e₀`, `‖D_y H - I - tA_{i,r}‖ ≤ η` on
the ball of radius `4 e^{-5T/2}`, with `e₀/(e^{-7T/2} t) → 0` and `η/t → 0`. Then
`ReturnsAt x̃` (after passing to a subsequence on which the `A_{i,r}` converge). -/
theorem returnsAt_of_steps (x0 : R2) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (A : Fin 3 → ℕ → M₂) (htr : ∀ i r, (A i r).trace = 0) (hn : ∀ i r, ‖A i r‖ = 1)
    (hdet : ∀ r, 1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i r))ᵀ.det|)
    (h : Fin 3 → ℕ → List (Bool × Bool)) (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ)
    (ht : ∀ i r, 0 < t i r) (ht0 : ∀ i, Tendsto (t i) atTop (𝓝 0)) (e0 η : Fin 3 → ℕ → ℝ)
    (hval : ∀ i, ∀ᶠ r in atTop, ‖(F.signedCM (h i r)).toFun x0 + lat (n i r) - x0‖ ≤ e0 i r)
    (hder : ∀ i, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T r)),
      ‖fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 -
        t i r • matCLM (A i r)‖ ≤ η i r)
    (he0 : ∀ i, Tendsto (fun r => e0 i r / (Real.exp (-(7 / 2) * T r) * t i r)) atTop (𝓝 0))
    (hη : ∀ i, Tendsto (fun r => η i r / t i r) atTop (𝓝 0)) :
    F.ReturnsAt x0 := by
  obtain ⟨φ, hφ, L, htrL, hL, hAL⟩ := exists_limit_basis A htr hn hdet
  have hφt := hφ.tendsto_atTop
  exact F.returnsAt_of_approx x0 (fun r => T (φ r)) (hT.comp hφt)
    (fun i r => matCLM (A i (φ r))) L hL htrL hAL (fun i r => h i (φ r)) (fun i r => n i (φ r))
    (fun i r => t i (φ r)) (fun i r => ht i (φ r)) (fun i => (ht0 i).comp hφt)
    (fun i r => e0 i (φ r)) (fun i r => η i (φ r)) (fun i => hφt.eventually (hval i))
    (fun i => hφt.eventually (hder i)) (fun i => (he0 i).comp hφt) (fun i => (hη i).comp hφt)

end ConservativePair

/-! ### The exponent bookkeeping (eq:steps, eq:hess, L1162–1175) -/

/-- `Λ^k e^{-cT} → 0` when `Λ = e^{o(T)}`, `T → ∞` and `c > 0`. -/
lemma tendsto_pow_mul_exp_neg {T Λ : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hΛ1 : ∀ r, 1 ≤ Λ r)
    (hΛ : Tendsto (fun r => Real.log (Λ r) / T r) atTop (𝓝 0)) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r => Λ r ^ k * Real.exp (-c * T r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => T r * (k * (Real.log (Λ r) / T r) - c)) atTop atBot := by
    refine hT.atTop_mul_neg (C := -c) (by linarith) ?_
    have := (hΛ.const_mul (k : ℝ)).sub_const c
    simpa using this
  have h2 := Real.tendsto_exp_atBot.comp h1
  refine h2.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with r hr
  simp only [Function.comp]
  have e : T r * (k * (Real.log (Λ r) / T r) - c) = k * Real.log (Λ r) + (-c * T r) := by
    field_simp; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith [hΛ1 r])]

/-- **The count at the paper's scales** (L1096, L1105–1112, L1135–1137). Let `T → ∞`,
`M = e^{o(T)}`, `N ≤ 2 e^{6T}` cells per side, `w₀ = e^{-T}` and `W = e^{-2T}`. Then for all large
`r`, `ρ = 2M · 4(1 + 3M²) w₀ ≤ 1/2` and the count of `exists_three_word_steps_coarse`, normalized
by the number of words and with fine-box mass `e^{-35T/2}`, is below `1/2`: there are
`e^{15T + o(T)}` coarse boxes, and `e^{(5/2)T - o(T)}` beats the planar packing bound
`e^{2T + o(T)}`. -/
lemma eventually_count {T M : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hM1 : ∀ r, 1 ≤ M r)
    (hM : Tendsto (fun r => Real.log (M r) / T r) atTop (𝓝 0)) (N : ℕ → ℕ)
    (hN : ∀ r, (N r : ℝ) ≤ 2 * Real.exp (6 * T r)) :
    ∀ᶠ r in atTop, 2 * M r * (4 * (1 + 3 * M r ^ 2) * Real.exp (-T r)) ≤ 1 / 2 ∧
      16 * (((N r ^ 2 : ℕ) : ℝ) * (8 * (2 * (⌊M r / Real.exp (-T r)⌋₊ + 1) + 1) ^ 3 : ℕ)) *
        Real.exp (-(35 / 2) * T r) *
        (64 * (1 + 2 * M r * (4 * (1 + 3 * M r ^ 2) * Real.exp (-T r)) /
          (Real.exp (-2 * T r) / (8 * M r))) ^ 2) < 1 / 2 := by
  set C : ℝ := 16 * 4 * 8 * 125 * 64 * 257 ^ 2 with hC
  have h1 := tendsto_pow_mul_exp_neg hT hM1 hM 3 one_pos
  have h2 := tendsto_pow_mul_exp_neg hT hM1 hM 11 (c := 1 / 2) (by norm_num)
  have e1 := h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))
  have e2 := h2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C)))
  filter_upwards [e1, e2, hT.eventually_ge_atTop 0] with r hr1 hr2 hT0
  have hM0 : 0 < M r := lt_of_lt_of_le one_pos (hM1 r)
  set m := M r
  set E := Real.exp (T r) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hT0
  have hEn : Real.exp (-T r) = E⁻¹ := by rw [Real.exp_neg]
  have hE2 : Real.exp (-2 * T r) = (E ^ 2)⁻¹ := by
    rw [show -2 * T r = -(2 * T r) by ring, Real.exp_neg, show 2 * T r = (2 : ℕ) * T r by simp,
      Real.exp_nat_mul]
  have hE6 : Real.exp (6 * T r) = E ^ 6 := by
    rw [show 6 * T r = (6 : ℕ) * T r by simp, Real.exp_nat_mul]
  have hEh : Real.exp (-(35 / 2) * T r) = Real.exp (-(1 / 2) * T r) * (E ^ 17)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
  have hm3 : m ^ 3 * E⁻¹ < 1 / 64 := by rw [← hEn]; simpa using hr1
  have hEpos : 0 < E := by positivity
  have hm1 : 1 ≤ m := hM1 r
  -- `ρ ≤ 32 m³ e^{-T}`
  have hρ : 2 * m * (4 * (1 + 3 * m ^ 2) * E⁻¹) ≤ 32 * (m ^ 3 * E⁻¹) := by
    have : 1 + 3 * m ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    have hEi : 0 < E⁻¹ := inv_pos.2 hEpos
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 8 * m * E⁻¹)]
  refine ⟨by rw [hEn]; linarith, ?_⟩
  rw [hEn, hE2, hEh]
  -- the factors
  have hNr : ((N r ^ 2 : ℕ) : ℝ) ≤ 4 * E ^ 12 := by
    push_cast
    have := hN r
    rw [hE6] at this
    calc (N r : ℝ) ^ 2 ≤ (2 * E ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = 4 * E ^ 12 := by ring
  have hL : ((8 * (2 * (⌊m / E⁻¹⌋₊ + 1) + 1) ^ 3 : ℕ) : ℝ) ≤ 8 * (125 * (m ^ 3 * E ^ 3)) := by
    push_cast
    have hfl := Nat.floor_le (by positivity : 0 ≤ m / E⁻¹)
    rw [div_inv_eq_mul] at hfl
    have hmE : 1 ≤ m * E := one_le_mul_of_one_le_of_one_le hm1 hE1
    have hb : 2 * ((⌊m * E⌋₊ : ℝ) + 1) + 1 ≤ 5 * (m * E) := by linarith
    rw [div_inv_eq_mul]
    have := pow_le_pow_left₀ (by positivity) hb 3
    nlinarith
  have hrs : 1 + 2 * m * (4 * (1 + 3 * m ^ 2) * E⁻¹) / ((E ^ 2)⁻¹ / (8 * m)) ≤
      257 * (m ^ 4 * E) := by
    have hq : 2 * m * (4 * (1 + 3 * m ^ 2) * E⁻¹) / ((E ^ 2)⁻¹ / (8 * m)) =
        64 * m ^ 2 * (1 + 3 * m ^ 2) * E := by
      field_simp; ring
    rw [hq]
    have h4 : 1 ≤ m ^ 4 * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hE1
    have h24 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h24 hEpos.le]
  have hrs0 : 0 ≤ 1 + 2 * m * (4 * (1 + 3 * m ^ 2) * E⁻¹) / ((E ^ 2)⁻¹ / (8 * m)) := by
    positivity
  have hsq := pow_le_pow_left₀ hrs0 hrs 2
  have hX : Real.exp (-(1 / 2) * T r) * m ^ 11 < 1 / (2 * C) := by
    linarith [mul_comm (m ^ 11) (Real.exp (-(1 / 2) * T r))]
  have hEx : 0 < Real.exp (-(1 / 2) * T r) := Real.exp_pos _
  calc 16 * (((N r ^ 2 : ℕ) : ℝ) * ((8 * (2 * (⌊m / E⁻¹⌋₊ + 1) + 1) ^ 3 : ℕ) : ℝ)) *
        (Real.exp (-(1 / 2) * T r) * (E ^ 17)⁻¹) *
        (64 * (1 + 2 * m * (4 * (1 + 3 * m ^ 2) * E⁻¹) / ((E ^ 2)⁻¹ / (8 * m))) ^ 2)
      ≤ 16 * (4 * E ^ 12 * (8 * (125 * (m ^ 3 * E ^ 3)))) *
        (Real.exp (-(1 / 2) * T r) * (E ^ 17)⁻¹) * (64 * (257 * (m ^ 4 * E)) ^ 2) := by
        gcongr
    _ = C * (Real.exp (-(1 / 2) * T r) * m ^ 11) := by
        rw [hC]; field_simp
    _ < C * (1 / (2 * C)) := by gcongr
    _ = 1 / 2 := by field_simp

namespace ConservativePair

variable (F : ConservativePair)

/-- **Completion of `prop:returns`** (L1142–1175), in the paper's form. Let `T → ∞` and let
`Λ ≥ 1` be a factor `e^{o(T)}`. Suppose that along the indices there are unit trace-zero step
directions `A_{i,r}` with coordinate determinant `≥ 1/4` (`lem:directions`), words `h_{i,r}`
with shifts `n_{i,r}`, and steps with `e^{-2T}/Λ ≤ t ≤ Λ e^{-T}` (eq:steps), such that, for the
lift `H` of `h`:
* `|H(x̃) + n - x̃| ≤ Λ e^{-6T}` and `‖D_y H - D_x̃ H‖ ≤ Λ |y - x̃|` on the ball of radius
  `4 e^{-5T/2}` (eq:hess);
* `‖D_x̃ H - I - t A_{i,r}‖ ≤ ρ t + Λ e^{-6T}` with `ρ → 0` (`D_x h = I + tA + o(t)`).
Then `ReturnsAt x̃`. The exponents are those of L1170–1173: `-6 + 7/2 + 2 = -1/2` and
`-5/2 + 2 = -1/2`. -/
theorem returnsAt_of_scales (x0 : R2) (T Λ : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hΛ1 : ∀ r, 1 ≤ Λ r) (hΛ : Tendsto (fun r => Real.log (Λ r) / T r) atTop (𝓝 0))
    (A : Fin 3 → ℕ → M₂) (htr : ∀ i r, (A i r).trace = 0) (hn : ∀ i r, ‖A i r‖ = 1)
    (hdet : ∀ r, 1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i r))ᵀ.det|)
    (h : Fin 3 → ℕ → List (Bool × Bool)) (n : Fin 3 → ℕ → (Fin 2 → ℤ)) (t : Fin 3 → ℕ → ℝ)
    (hsteps : ∀ i r, Real.exp (-2 * T r) / Λ r ≤ t i r ∧ t i r ≤ Λ r * Real.exp (-T r))
    (ρ : ℕ → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ : Tendsto ρ atTop (𝓝 0))
    (hval : ∀ i, ∀ᶠ r in atTop,
      ‖(F.signedCM (h i r)).toFun x0 + lat (n i r) - x0‖ ≤ Λ r * Real.exp (-6 * T r))
    (hD0 : ∀ i, ∀ᶠ r in atTop,
      ‖fderiv ℝ (F.signedCM (h i r)).toFun x0 - ContinuousLinearMap.id ℝ R2 -
        t i r • matCLM (A i r)‖ ≤ ρ r * t i r + Λ r * Real.exp (-6 * T r))
    (hD2 : ∀ i, ∀ᶠ r in atTop, ∀ y ∈ Metric.closedBall x0 (4 * Real.exp (-(5 / 2) * T r)),
      ‖fderiv ℝ (F.signedCM (h i r)).toFun y - fderiv ℝ (F.signedCM (h i r)).toFun x0‖ ≤
        Λ r * ‖y - x0‖) :
    F.ReturnsAt x0 := by
  have hΛ0 : ∀ r, 0 < Λ r := fun r => lt_of_lt_of_le one_pos (hΛ1 r)
  have ht : ∀ i r, 0 < t i r := fun i r =>
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (hΛ0 r)) (hsteps i r).1
  have ht0 : ∀ i, Tendsto (t i) atTop (𝓝 0) := by
    intro i
    have := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 1 one_pos
    simp only [pow_one, neg_mul, one_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun r => (ht i r).le) (fun r => (hsteps i r).2)
  -- the error terms
  set η : Fin 3 → ℕ → ℝ := fun i r => ρ r * t i r + Λ r * Real.exp (-6 * T r) +
    Λ r * (4 * Real.exp (-(5 / 2) * T r)) with hη
  have hlow : ∀ i r, Real.exp (-2 * T r) ≤ Λ r * t i r := fun i r => by
    have := (div_le_iff₀ (hΛ0 r)).1 (hsteps i r).1; linarith
  refine F.returnsAt_of_steps x0 T hT A htr hn hdet h n t ht ht0
    (fun _ r => Λ r * Real.exp (-6 * T r)) η hval (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · filter_upwards [hD0 i, hD2 i] with r h0 h2 y hy
    have hy' : ‖y - x0‖ ≤ 4 * Real.exp (-(5 / 2) * T r) := by
      rw [← dist_eq_norm]; exact hy
    have heq : fderiv ℝ (F.signedCM (h i r)).toFun y - ContinuousLinearMap.id ℝ R2 -
        t i r • matCLM (A i r) = (fderiv ℝ (F.signedCM (h i r)).toFun x0 -
          ContinuousLinearMap.id ℝ R2 - t i r • matCLM (A i r)) +
          (fderiv ℝ (F.signedCM (h i r)).toFun y - fderiv ℝ (F.signedCM (h i r)).toFun x0) := by
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have := (h2 y hy).trans (mul_le_mul_of_nonneg_left hy' (hΛ0 r).le)
    simp only [hη]
    linarith
  · -- `Λ e^{-6T} / (e^{-7T/2} t) ≤ Λ² e^{-T/2}`
    have hlim := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 2 (c := 1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun r => div_nonneg (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (ht i r).le)) (fun r => ?_)
    have hE := Real.exp_pos (-(7 / 2) * T r)
    rw [div_le_iff₀ (mul_pos hE (ht i r))]
    have key : Real.exp (-6 * T r) = Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) *
        Real.exp (-2 * T r) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [key]
    have := hlow i r
    have hpos : 0 ≤ Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) :=
      mul_nonneg (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le) (Real.exp_pos _).le
    calc Λ r * (Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) * Real.exp (-2 * T r))
        = Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) *
          Real.exp (-2 * T r) := by ring
      _ ≤ Λ r * Real.exp (-(1 / 2) * T r) * Real.exp (-(7 / 2) * T r) * (Λ r * t i r) :=
          mul_le_mul_of_nonneg_left this hpos
      _ = Λ r ^ 2 * Real.exp (-(1 / 2) * T r) * (Real.exp (-(7 / 2) * T r) * t i r) := by ring
  · -- `η / t ≤ ρ + Λ² e^{-4T} + 4 Λ² e^{-T/2}`
    have hl1 := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 2 (c := 4) (by norm_num)
    have hl2 := tendsto_pow_mul_exp_neg hT hΛ1 hΛ 2 (c := 1 / 2) (by norm_num)
    have hsum := (hρ.add hl1).add (hl2.const_mul 4)
    simp only [add_zero, mul_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun r => div_nonneg (add_nonneg (add_nonneg (mul_nonneg (hρ0 r) (ht i r).le)
        (mul_nonneg (hΛ0 r).le (Real.exp_pos _).le))
        (mul_nonneg (hΛ0 r).le (by positivity))) (ht i r).le) (fun r => ?_)
    rw [div_le_iff₀ (ht i r)]
    have hlo := hlow i r
    have k1 : Real.exp (-6 * T r) = Real.exp (-4 * T r) * Real.exp (-2 * T r) := by
      rw [← Real.exp_add]; ring_nf
    have k2 : Real.exp (-(5 / 2) * T r) = Real.exp (-(1 / 2) * T r) * Real.exp (-2 * T r) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hη]
    rw [k1, k2]
    have p1 : 0 ≤ Λ r * Real.exp (-4 * T r) := mul_nonneg (hΛ0 r).le (Real.exp_pos _).le
    have p2 : 0 ≤ Λ r * Real.exp (-(1 / 2) * T r) := mul_nonneg (hΛ0 r).le (Real.exp_pos _).le
    have a1 := mul_le_mul_of_nonneg_left hlo p1
    have a2 := mul_le_mul_of_nonneg_left hlo p2
    nlinarith

end ConservativePair

/-! ### The concrete fine boxes and jets (L1011–1014) -/

/-- A representative in `[0,1)²` of a torus point. -/
noncomputable def torusRep (q : Torus) : R2 :=
  fun i => Int.fract ((QuotientAddGroup.mk_surjective q).choose i)

lemma tproj_torusRep (q : Torus) : tproj (torusRep q) = q := by
  have h0 : tproj (QuotientAddGroup.mk_surjective q).choose = q :=
    (QuotientAddGroup.mk_surjective q).choose_spec
  have : torusRep q = (QuotientAddGroup.mk_surjective q).choose +
      lat (fun i => -⌊(QuotientAddGroup.mk_surjective q).choose i⌋) := by
    funext i
    simp only [torusRep, lat, Pi.add_apply, Int.fract]
    push_cast
    ring
  rw [this, tproj_add_lat, h0]

/-- The rows of a frame as a matrix. -/
def jetMat (P : RowFrame) : M₂ := Matrix.of ![P.1, P.2]

lemma det_jetMat (P : RowFrame) : (jetMat P).det = rowCross P.1 P.2 := by
  simp [jetMat, Matrix.det_fin_two, rowCross]

lemma jetMat_frameOf (X : R2 →L[ℝ] R2) :
    jetMat (frameOf X) = LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) := by
  ext i j; fin_cases i <;> rfl

lemma det_jetMat_frameOf (X : R2 →L[ℝ] R2) : (jetMat (frameOf X)).det = X.det := by
  rw [jetMat_frameOf, LinearMap.det_toMatrix']

lemma abs_jetMat_frameOf_le (X : R2 →L[ℝ] R2) (i j : Fin 2) :
    |jetMat (frameOf X) i j| ≤ ‖X‖ := by
  rw [jetMat_frameOf, LinearMap.toMatrix'_apply]
  have h1 := norm_le_pi_norm (X (Pi.single j 1)) i
  have h2 := X.le_opNorm (Pi.single j 1)
  rw [Pi.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

/-- The fine box containing a jet (position cell in `[0, N)²`). -/
noncomputable def fineBoxOf (r : ℕ) (Jt : Torus × RowFrame) : FineBox where
  pos i := ⌊torusRep Jt.1 i * boxN r⌋
  row0 j := ⌊Jt.2.1 j / boxW r⌋
  row1 j := ⌊Jt.2.2 j / boxW r⌋
  sgn := decide (0 < rowCross Jt.2.1 Jt.2.2)

/-- The matrix indices of a fine box. -/
def fbIdx (b : FineBox) : Fin 2 → Fin 2 → ℤ := ![b.row0, b.row1]

lemma floor_div_mul_le {a W : ℝ} (hW : 0 < W) :
    (⌊a / W⌋ : ℝ) * W ≤ a ∧ a < ((⌊a / W⌋ : ℝ) + 1) * W := by
  have h1 := Int.floor_le (a / W)
  have h2 := Int.lt_floor_add_one (a / W)
  constructor
  · rwa [le_div_iff₀ hW] at h1
  · rwa [div_lt_iff₀ hW] at h2

lemma fineBoxOf_mem (r : ℕ) (Jt : Torus × RowFrame) : (fineBoxOf r Jt).mem r Jt := by
  have hN : (0 : ℝ) < boxN r := by exact_mod_cast boxN_pos r
  have hW : 0 < boxW r := Real.exp_pos _
  refine ⟨⟨torusRep Jt.1, tproj_torusRep _, fun i => ?_⟩, fun j => ?_, fun j => ?_, ?_⟩
  · have h1 := Int.floor_le (torusRep Jt.1 i * boxN r)
    have h2 := Int.lt_floor_add_one (torusRep Jt.1 i * boxN r)
    simp only [fineBoxOf]
    constructor
    · rw [div_le_iff₀ hN]; exact h1
    · rw [lt_div_iff₀ hN]; exact h2
  · exact floor_div_mul_le hW
  · exact floor_div_mul_le hW
  · simp [fineBoxOf]

lemma fineBoxOf_pos_mem (r : ℕ) (Jt : Torus × RowFrame) :
    (fineBoxOf r Jt).pos ∈ Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 : ℤ) (boxN r) := by
  have hN : (0 : ℝ) < boxN r := by exact_mod_cast boxN_pos r
  rw [Fintype.mem_piFinset]
  intro i
  have h0 : 0 ≤ torusRep Jt.1 i := Int.fract_nonneg _
  have h1 : torusRep Jt.1 i < 1 := Int.fract_lt_one _
  simp only [fineBoxOf, Finset.mem_Ico]
  constructor
  · exact Int.floor_nonneg.2 (by positivity)
  · rw [Int.floor_lt]; push_cast; nlinarith

lemma fineBoxOf_cell (r : ℕ) (Jt : Torus × RowFrame) (i j : Fin 2) :
    (fbIdx (fineBoxOf r Jt) i j : ℝ) * boxW r ≤ jetMat Jt.2 i j ∧
      jetMat Jt.2 i j < ((fbIdx (fineBoxOf r Jt) i j : ℝ) + 1) * boxW r := by
  have hW : 0 < boxW r := Real.exp_pos _
  fin_cases i
  · exact floor_div_mul_le hW
  · exact floor_div_mul_le hW

lemma fineBoxOf_eq {r : ℕ} {Jt Jt' : Torus × RowFrame}
    (hpos : (fineBoxOf r Jt).pos = (fineBoxOf r Jt').pos)
    (hdet : (jetMat Jt.2).det = (jetMat Jt'.2).det)
    (hι : fbIdx (fineBoxOf r Jt) = fbIdx (fineBoxOf r Jt')) :
    fineBoxOf r Jt = fineBoxOf r Jt' := by
  rw [det_jetMat, det_jetMat] at hdet
  have h0 := congrFun hι 0
  have h1 := congrFun hι 1
  simp only [fbIdx, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hp := hpos
  simp only [fineBoxOf] at hp h0 h1 ⊢
  rw [hp, h0, h1, hdet]

/-! ### From Frobenius matrices to linear maps on `R2` -/

lemma matCLM_apply (P : M₂) (v : R2) : matCLM P v = P.mulVec v := rfl

lemma matCLM_toMatrix' (X : R2 →L[ℝ] R2) : matCLM (LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2)) = X := by
  ext1 v
  simp [matCLM_apply, LinearMap.toMatrix'_mulVec]

lemma matCLM_jetMat_frameOf (X : R2 →L[ℝ] R2) : matCLM (jetMat (frameOf X)) = X := by
  rw [jetMat_frameOf, matCLM_toMatrix']

lemma matCLM_mul (P Q : M₂) : matCLM (P * Q) = (matCLM P).comp (matCLM Q) := by
  ext1 v; simp [matCLM_apply, Matrix.mulVec_mulVec]

lemma matCLM_sub (P Q : M₂) : matCLM (P - Q) = matCLM P - matCLM Q := by
  ext1 v; simp [matCLM_apply, Matrix.sub_mulVec]

lemma matCLM_smul (c : ℝ) (P : M₂) : matCLM (c • P) = c • matCLM P := by
  ext1 v; simp [matCLM_apply, Matrix.smul_mulVec]

lemma matCLM_one : matCLM (1 : M₂) = ContinuousLinearMap.id ℝ R2 := by
  ext1 v; simp [matCLM_apply]

/-- The operator norm on `R2` (sup norm) is at most twice the Frobenius norm. -/
lemma norm_matCLM_le (P : M₂) : ‖matCLM P‖ ≤ 2 * ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [matCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
  have h0 := abs_apply_le_frobenius P i 0
  have h1 := abs_apply_le_frobenius P i 1
  have v0 : |v 0| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v 0
  have v1 : |v 1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v 1
  calc |P i 0 * v 0 + P i 1 * v 1| ≤ |P i 0| * |v 0| + |P i 1| * |v 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖P‖ * ‖v‖ + ‖P‖ * ‖v‖ := by gcongr
    _ = 2 * ‖P‖ * ‖v‖ := by ring

/-- **The step matrix for the derivatives** (L1155–1160, in `R2`): if
`‖D_α⁻¹ D_β - I - tA‖ ≤ ε` in Frobenius norm for the matrices of `X = D_x α`, `Y = D_x β`, then
`‖X'⁻¹ ∘ Y - I - t A‖ ≤ 2ε` in operator norm, where `X'⁻¹ = matCLM D_α⁻¹`. -/
lemma step_clm_bound (X Y : R2 →L[ℝ] R2) (t : ℝ) (A : M₂) {ε : ℝ}
    (h : ‖(jetMat (frameOf X))⁻¹ * jetMat (frameOf Y) - 1 - t • A‖ ≤ ε) :
    ‖(matCLM (jetMat (frameOf X))⁻¹).comp Y - ContinuousLinearMap.id ℝ R2 - t • matCLM A‖ ≤
      2 * ε := by
  have := norm_matCLM_le ((jetMat (frameOf X))⁻¹ * jetMat (frameOf Y) - 1 - t • A)
  rw [matCLM_sub, matCLM_sub, matCLM_mul, matCLM_one, matCLM_smul, matCLM_jetMat_frameOf] at this
  linarith

/-- **`D_x h = I + tA + o(t)`** (L1153–1160). With `X = D_x α`, `Y = D_x β` and `Z = D_{β(x)} α⁻¹`,
if the step matrix satisfies `‖D_α⁻¹ D_β - I - tA‖ ≤ ε` (Frobenius) and `Z` is within `η` of
`D_α⁻¹`, then `‖Z ∘ Y - I - tA‖ ≤ 2ε + η ‖Y‖`. -/
lemma deriv_comp_step (X Y Z : R2 →L[ℝ] R2) (t : ℝ) (A : M₂) {ε η : ℝ}
    (hstep : ‖(jetMat (frameOf X))⁻¹ * jetMat (frameOf Y) - 1 - t • A‖ ≤ ε)
    (hZ : ‖Z - matCLM (jetMat (frameOf X))⁻¹‖ ≤ η) :
    ‖Z.comp Y - ContinuousLinearMap.id ℝ R2 - t • matCLM A‖ ≤ 2 * ε + η * ‖Y‖ := by
  have h1 := step_clm_bound X Y t A hstep
  have heq : Z.comp Y - ContinuousLinearMap.id ℝ R2 - t • matCLM A =
      ((matCLM (jetMat (frameOf X))⁻¹).comp Y - ContinuousLinearMap.id ℝ R2 - t • matCLM A) +
        (Z - matCLM (jetMat (frameOf X))⁻¹).comp Y := by
    rw [ContinuousLinearMap.sub_comp]; abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))

/-- The chain rule for the lift of a concatenated signed word (`u` acts first). -/
lemma ConservativePair.fderiv_signedCM_append (F : ConservativePair) (u v : List (Bool × Bool))
    (x : R2) :
    fderiv ℝ (F.signedCM (u ++ v)).toFun x =
      (fderiv ℝ (F.signedCM v).toFun ((F.signedCM u).toFun x)).comp
        (fderiv ℝ (F.signedCM u).toFun x) := by
  rw [F.signedCM_append_toFun]
  have hu : Differentiable ℝ (F.signedCM u).toFun :=
    (F.signedCM u).contDiff_toFun.differentiable (by norm_num)
  have hv : Differentiable ℝ (F.signedCM v).toFun :=
    (F.signedCM v).contDiff_toFun.differentiable (by norm_num)
  exact fderiv_comp x (hv _) (hu _)

namespace FactorScheme

variable (Sc : FactorScheme)

open Classical in
/-- **The combinatorial core and the packing at one index** (L1096–1140), for the jets
`J_x w = (w(x), D_x w)` of the good words at `x`. Assume (eq:jet) at scale `r` (`BoxBound`), good
mass at least `1/2`, and the two numerical conditions of `eventually_count` (true for all large
`r`). Then there are three pairs of good reduced words `(aᵢ, bᵢ)` whose endpoints lie in the same
position cell, steps `tᵢ ∈ [e^{-2T}/(8M), 2ρ]` with `ρ = 2M · 4(1 + 3M²) e^{-T}` (eq:steps), and
unit trace-zero `Aᵢ` with coordinate determinant `≥ 1/4` (`lem:directions`), such that the
derivative matrices satisfy `‖D(aᵢ)⁻¹ D(bᵢ) - I - tᵢ Aᵢ‖ ≤ 14 ρ tᵢ`. -/
theorem exists_three_jet_steps (B : ℝ) (J K : ℕ) (ω : ParamSpace) (r : ℕ) (x : Torus)
    (hbox : Sc.BoxBound B J K ω r)
    (hgood : (1 / 2 : ℝ) ≤ (((ConservativePair.reducedWords (3 ^ r)).filter fun w =>
        (Sc.pair ω).GoodW B J K r x w).card : ℝ) / (ConservativePair.reducedWords (3 ^ r)).card)
    (hsmall : 2 * boxM r * (4 * (1 + 3 * boxM r ^ 2) * Real.exp (-boxT r)) ≤ 1 / 2)
    (hcount : 16 * (((boxN r ^ 2 : ℕ) : ℝ) *
        (8 * (2 * (⌊boxM r / Real.exp (-boxT r)⌋₊ + 1) + 1) ^ 3 : ℕ)) *
        Real.exp (-(35 / 2) * boxT r) *
        (64 * (1 + 2 * boxM r * (4 * (1 + 3 * boxM r ^ 2) * Real.exp (-boxT r)) /
          (boxW r / (8 * boxM r))) ^ 2) < 1 / 2) :
    ∃ (a b : Fin 3 → List (Bool × Bool)) (t : Fin 3 → ℝ) (A : Fin 3 → M₂),
      (∀ i, (a i ∈ ConservativePair.reducedWords (3 ^ r) ∧ (Sc.pair ω).GoodW B J K r x (a i)) ∧
        (b i ∈ ConservativePair.reducedWords (3 ^ r) ∧ (Sc.pair ω).GoodW B J K r x (b i)) ∧
        (fineBoxOf r (Sc.pathJet ω (a i).reverse x)).pos =
          (fineBoxOf r (Sc.pathJet ω (b i).reverse x)).pos) ∧
      (∀ i, (A i).trace = 0 ∧ ‖A i‖ = 1) ∧
      (∀ i, boxW r / (8 * boxM r) ≤ t i ∧
        t i ≤ 2 * (2 * boxM r * (4 * (1 + 3 * boxM r ^ 2) * Real.exp (-boxT r)))) ∧
      1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i))ᵀ.det| ∧
      ∀ i, ‖(jetMat (Sc.pathJet ω (a i).reverse x).2)⁻¹ *
          jetMat (Sc.pathJet ω (b i).reverse x).2 - 1 - t i • A i‖ ≤
        14 * (2 * boxM r * (4 * (1 + 3 * boxM r ^ 2) * Real.exp (-boxT r))) * t i := by
  classical
  set RW := ConservativePair.reducedWords (3 ^ r) with hRW
  set G := RW.filter fun w => (Sc.pair ω).GoodW B J K r x w with hG
  set Jf : List (Bool × Bool) → Torus × RowFrame := fun w => Sc.pathJet ω w.reverse x with hJf
  have hRWpos : (0 : ℝ) < RW.card := by
    rcases Nat.eq_zero_or_pos RW.card with h | h
    · rw [h, Nat.cast_zero, div_zero] at hgood; norm_num at hgood
    · exact_mod_cast h
  set m : ℝ := Real.exp (-(35 / 2) * boxT r) * RW.card with hm
  have hm0 : 0 ≤ m := by positivity
  have hM1 : 1 ≤ boxM r := Real.one_le_exp (by positivity)
  set P := Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 : ℤ) (boxN r) with hP
  have hPcard : P.card = boxN r ^ 2 := by
    simp [hP, Fintype.card_piFinset, Int.card_Ico, sq]
  have hfib : ∀ b : FineBox, ((G.filter fun w => fineBoxOf r (Jf w) = b).card : ℝ) ≤ m := by
    intro b
    have hsub : (G.filter fun w => fineBoxOf r (Jf w) = b) ⊆
        RW.filter fun w => (Sc.pair ω).GoodW B J K r x w ∧ b.mem r (Sc.pathJet ω w.reverse x) := by
      intro w hw
      simp only [hG, mem_filter] at hw ⊢
      refine ⟨hw.1.1, hw.1.2, ?_⟩
      rw [← hw.2]
      exact fineBoxOf_mem r _
    have h1 := hbox x b
    simp only [pD] at h1
    rw [div_le_iff₀ hRWpos] at h1
    exact (Nat.cast_le.2 (card_le_card hsub)).trans h1
  have hent : ∀ w ∈ G, ∀ k l, |jetMat (Jf w).2 k l| ≤ boxM r := by
    intro w hw k l
    simp only [hG, mem_filter] at hw
    have hs := hw.2.1 0 (Nat.zero_le _)
    rw [List.drop_zero] at hs
    have hb : Real.exp ((((3 ^ r : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)) = boxM r := by
      rw [boxM]; push_cast; rfl
    rw [hb] at hs
    exact (abs_jetMat_frameOf_le _ k l).trans hs
  have hdet1 : ∀ w ∈ G, |(jetMat (Jf w).2).det| = 1 := by
    intro w _
    show |(jetMat (frameOf _)).det| = 1
    rw [det_jetMat_frameOf]
    exact ConservativeMap.abs_det_derT _ _
  have hGcard : (RW.card : ℝ) / 2 ≤ G.card := by
    have := (le_div_iff₀ hRWpos).1 hgood
    linarith
  obtain ⟨a, b, t, A, hab, hA, ht, hdet3, hstep⟩ := exists_three_word_steps_coarse G P
    (fun w => (fineBoxOf r (Jf w)).pos) (fun w _ => fineBoxOf_pos_mem r _)
    (fun w => fineBoxOf r (Jf w)) fbIdx (fun w => jetMat (Jf w).2) (W := boxW r) (m := m)
    (M := boxM r) (w0 := Real.exp (-boxT r)) (Real.exp_pos _) (Real.exp_pos _) hM1
    (fun w _ i j => fineBoxOf_cell r (Jf w) i j)
    (fun w _ w' _ hp hd hι => fineBoxOf_eq hp hd hι) hfib hm0 hent hdet1 hsmall
    (by
      rw [hPcard]
      have hW8 : boxW r / (8 * boxM r) = Real.exp (-2 * boxT r) / (8 * boxM r) := rfl
      calc _ = (16 * (((boxN r ^ 2 : ℕ) : ℝ) *
              (8 * (2 * (⌊boxM r / Real.exp (-boxT r)⌋₊ + 1) + 1) ^ 3 : ℕ)) *
            Real.exp (-(35 / 2) * boxT r) *
            (64 * (1 + 2 * boxM r * (4 * (1 + 3 * boxM r ^ 2) * Real.exp (-boxT r)) /
              (boxW r / (8 * boxM r))) ^ 2)) * RW.card := by
            rw [hm]; push_cast; ring
        _ < 1 / 2 * RW.card := mul_lt_mul_of_pos_right hcount hRWpos
        _ ≤ G.card := by linarith)
  refine ⟨a, b, t, A, fun i => ?_, hA, ht, hdet3, hstep⟩
  obtain ⟨ha, hb, hp⟩ := hab i
  simp only [hG, mem_filter] at ha hb
  exact ⟨ha, hb, hp⟩

lemma tendsto_boxT : Tendsto boxT atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))

lemma tendsto_log_boxM_div : Tendsto (fun r => Real.log (boxM r) / boxT r) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  refine h.congr fun r => ?_
  simp only [Function.comp, boxM, boxT, Real.log_exp]
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  rw [← Real.rpow_sub h3]
  norm_num

open Classical in
/-- **The combinatorial core along a subsequence** (L1094–1140). If (eq:jet) holds for all
large `r` and the good words at `x` have mass at least `1/2` for infinitely many `r`, there is a
strictly increasing sequence of indices `φ k` at each of which the conclusion of
`exists_three_jet_steps` holds. -/
theorem frequently_three_jet_steps (B : ℝ) (J K : ℕ) (ω : ParamSpace) (x : Torus)
    (hbox : ∀ᶠ r in atTop, Sc.BoxBound B J K ω r)
    (hgood : ∃ᶠ r in atTop, (1 / 2 : ℝ) ≤ (((ConservativePair.reducedWords (3 ^ r)).filter
        fun w => (Sc.pair ω).GoodW B J K r x w).card : ℝ) /
          (ConservativePair.reducedWords (3 ^ r)).card) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ (a b : Fin 3 → List (Bool × Bool)) (t : Fin 3 → ℝ)
      (A : Fin 3 → M₂),
      (∀ i, (a i ∈ ConservativePair.reducedWords (3 ^ φ k) ∧
          (Sc.pair ω).GoodW B J K (φ k) x (a i)) ∧
        (b i ∈ ConservativePair.reducedWords (3 ^ φ k) ∧ (Sc.pair ω).GoodW B J K (φ k) x (b i)) ∧
        (fineBoxOf (φ k) (Sc.pathJet ω (a i).reverse x)).pos =
          (fineBoxOf (φ k) (Sc.pathJet ω (b i).reverse x)).pos) ∧
      (∀ i, (A i).trace = 0 ∧ ‖A i‖ = 1) ∧
      (∀ i, boxW (φ k) / (8 * boxM (φ k)) ≤ t i ∧
        t i ≤ 2 * (2 * boxM (φ k) * (4 * (1 + 3 * boxM (φ k) ^ 2) * Real.exp (-boxT (φ k))))) ∧
      1 / 4 ≤ |(Matrix.of fun i => sl2Coord (A i))ᵀ.det| ∧
      ∀ i, ‖(jetMat (Sc.pathJet ω (a i).reverse x).2)⁻¹ *
          jetMat (Sc.pathJet ω (b i).reverse x).2 - 1 - t i • A i‖ ≤
        14 * (2 * boxM (φ k) * (4 * (1 + 3 * boxM (φ k) ^ 2) * Real.exp (-boxT (φ k)))) *
          t i := by
  have hev := eventually_count tendsto_boxT (fun r => Real.one_le_exp (by positivity))
    tendsto_log_boxM_div boxN (fun r => ceil_exp_le _ (by linarith [one_le_boxT r]))
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (hgood.and_eventually (hbox.and hev))
  refine ⟨φ, hφ, fun k => ?_⟩
  obtain ⟨hg, hb, hs, hc⟩ := hP k
  exact Sc.exists_three_jet_steps B J K ω (φ k) x hb hg hs hc

end FactorScheme

end TorusEoA

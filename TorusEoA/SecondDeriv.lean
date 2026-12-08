import TorusEoA.GridCount
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Second derivatives of compositions and inverses

Reusable `C²` estimates for milestone T6 (`T6_DESIGN.md`, §4, helper C of round R1, and risk 2).
The construction composes many `C²` maps of the plane and needs `C²` bounds for compositions
and inverses. The interface (`Scheme.lean`, field `deriv_lip`) asks for *Lipschitz bounds on the
derivative*, so the main statements are of that form. They are proved from first derivatives
only, which avoids elaborating `fderiv ℝ (fderiv ℝ _)` (risk 2).

General normed spaces:

* `dist_le_of_norm_fderiv_le`: mean value inequality, `‖Df‖ ≤ A` makes `f` `A`-Lipschitz.
* `norm_sub_fderiv_comp_le`: **Lipschitz chain rule.** If `Du` is `L_u`-Lipschitz, `Dv` is
  `L_v`-Lipschitz, `‖Du‖ ≤ A_u` and `‖Dv‖ ≤ A_v`, then `D(u ∘ v)` is
  `(L_u A_v² + A_u L_v)`-Lipschitz.
* `hasFDerivAt_fderiv_comp`, `norm_fderiv_fderiv_comp_le`: the second-order chain rule
  `D²(u ∘ v)(x) h = D²u(v x)(Dv(x) h) ∘ Dv(x) + Du(v x) ∘ D²v(x) h` and the bound
  `‖D²(u ∘ v)(x)‖ ≤ ‖D²u(v x)‖ ‖Dv(x)‖² + ‖Du(v x)‖ ‖D²v(x)‖`, for `C²` maps.
* `lip_fderiv_of_norm_fderiv_fderiv_le`, `norm_fderiv_fderiv_le_of_lip`: a bound on `D²f` and a
  Lipschitz constant for `Df` are interchangeable.
* `compList`, `norm_fderiv_compList_le`, `norm_sub_fderiv_compList_le`: **iterated version.**
  For maps `f i` with `‖D f i‖ ≤ a i`, `1 ≤ a i` and `D f i` `ℓ i`-Lipschitz, the derivative of
  the composite of a list is `(∏ a)² (∑ ℓ)`-Lipschitz, and its norm is at most `∏ a`.
  `norm_sub_fderiv_compList_const_le` is the uniform case `n L A^{2n}`
  (`differentiable_compList`, `contDiff_compList`, `compList_append` are the bookkeeping).
* `norm_sub_fderiv_inv_le`: **inverse.** If `g` is the inverse of `h`, `‖Dg‖ ≤ A` and `Dh` is
  `L`-Lipschitz, then `Dg` is `A³ L`-Lipschitz (generalizes `FactorScheme.letter_fderiv_lip`).

The plane `R2` (sup norm):

* `opNorm_le_two_mul_of_comp_eq_id`, `ContinuousLinearEquiv.norm_symm_le_two_mul`: the `2 × 2`
  adjugate bound `‖M⁻¹‖ ≤ 2 ‖M‖` for `|det M| = 1` (from
  `norm_le_two_mul_opNorm_mul_norm_apply`, `GridCount.lean`).
* `norm_fderiv_inv_le_two_mul`, `norm_sub_fderiv_inv_le_of_det`: for an area-preserving
  inverse pair, `‖Dg(y)‖ ≤ 2 ‖Dh(g y)‖`, so `‖Dh‖ ≤ A` and `Lip(Dh) ≤ L` give
  `Lip(Dg) ≤ (2A)³ L`.
-/

open Set

noncomputable section

namespace TorusEoA

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Mean value inequality: a differentiable map with `‖Df‖ ≤ A` everywhere is `A`-Lipschitz. -/
lemma dist_le_of_norm_fderiv_le {f : E → F} (hf : Differentiable ℝ f) {A : ℝ}
    (hA : ∀ x, ‖fderiv ℝ f x‖ ≤ A) (x y : E) : dist (f x) (f y) ≤ A * dist x y := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hA z)
    (mem_univ y) (mem_univ x)
  rwa [← dist_eq_norm, ← dist_eq_norm] at this

/-! ### The Lipschitz chain rule -/

/-- **Lipschitz chain rule.** If `Du` is `L_u`-Lipschitz, `Dv` is `L_v`-Lipschitz,
`‖Du‖ ≤ A_u` and `‖Dv‖ ≤ A_v`, then `D(u ∘ v)` is `(L_u A_v² + A_u L_v)`-Lipschitz. -/
theorem norm_sub_fderiv_comp_le {u : F → G} {v : E → F} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) {Au Av Lu Lv : ℝ} (hLu : 0 ≤ Lu)
    (hAu : ∀ y, ‖fderiv ℝ u y‖ ≤ Au) (hAv : ∀ x, ‖fderiv ℝ v x‖ ≤ Av)
    (hlipu : ∀ y y', ‖fderiv ℝ u y - fderiv ℝ u y'‖ ≤ Lu * dist y y')
    (hlipv : ∀ x x', ‖fderiv ℝ v x - fderiv ℝ v x'‖ ≤ Lv * dist x x') (x x' : E) :
    ‖fderiv ℝ (u ∘ v) x - fderiv ℝ (u ∘ v) x'‖ ≤ (Lu * Av ^ 2 + Au * Lv) * dist x x' := by
  rw [fderiv_comp x (hu _) (hv _), fderiv_comp x' (hu _) (hv _)]
  have hAv0 : 0 ≤ Av := (norm_nonneg _).trans (hAv x)
  have hAu0 : 0 ≤ Au := (norm_nonneg _).trans (hAu (v x))
  have hd : dist (v x) (v x') ≤ Av * dist x x' := dist_le_of_norm_fderiv_le hv hAv x x'
  have e : (fderiv ℝ u (v x)).comp (fderiv ℝ v x) - (fderiv ℝ u (v x')).comp (fderiv ℝ v x') =
      (fderiv ℝ u (v x) - fderiv ℝ u (v x')).comp (fderiv ℝ v x) +
        (fderiv ℝ u (v x')).comp (fderiv ℝ v x - fderiv ℝ v x') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  have h1 : ‖fderiv ℝ u (v x) - fderiv ℝ u (v x')‖ ≤ Lu * (Av * dist x x') :=
    (hlipu _ _).trans (mul_le_mul_of_nonneg_left hd hLu)
  calc _ ≤ ‖(fderiv ℝ u (v x) - fderiv ℝ u (v x')).comp (fderiv ℝ v x)‖ +
        ‖(fderiv ℝ u (v x')).comp (fderiv ℝ v x - fderiv ℝ v x')‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ u (v x) - fderiv ℝ u (v x')‖ * ‖fderiv ℝ v x‖ +
        ‖fderiv ℝ u (v x')‖ * ‖fderiv ℝ v x - fderiv ℝ v x'‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (Lu * (Av * dist x x')) * Av + Au * (Lv * dist x x') :=
      add_le_add (mul_le_mul h1 (hAv x) (norm_nonneg _) ((norm_nonneg _).trans h1))
        (mul_le_mul (hAu _) (hlipv _ _) (norm_nonneg _) hAu0)
    _ = (Lu * Av ^ 2 + Au * Lv) * dist x x' := by ring

/-! ### The second-order chain rule -/

/-- The derivative of `D(u ∘ v) = (Du ∘ v) · Dv` for `C²` maps:
`D²(u ∘ v)(x) h = D²u(v x)(Dv(x) h) ∘ Dv(x) + Du(v x) ∘ D²v(x) h`. -/
theorem hasFDerivAt_fderiv_comp {u : F → G} {v : E → F} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : E) :
    HasFDerivAt (fderiv ℝ (u ∘ v))
      ((ContinuousLinearMap.compL ℝ E F G (fderiv ℝ u (v x))).comp (fderiv ℝ (fderiv ℝ v) x) +
        ((ContinuousLinearMap.compL ℝ E F G).flip (fderiv ℝ v x)).comp
          ((fderiv ℝ (fderiv ℝ u) (v x)).comp (fderiv ℝ v x))) x := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hv2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (u ∘ v) = fun y => (fderiv ℝ u (v y)).comp (fderiv ℝ v y) :=
    funext fun y => fderiv_comp y (hu1 _) (hv1 _)
  rw [e]
  exact ((hu2 (v x)).hasFDerivAt.comp x (hv1 x).hasFDerivAt).clm_comp (hv2 x).hasFDerivAt

/-- **Second-order chain rule bound** for `C²` maps:
`‖D²(u ∘ v)(x)‖ ≤ ‖D²u(v x)‖ ‖Dv(x)‖² + ‖Du(v x)‖ ‖D²v(x)‖`. -/
theorem norm_fderiv_fderiv_comp_le {u : F → G} {v : E → F} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ v)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) (v x)‖ * ‖fderiv ℝ v x‖ ^ 2 +
        ‖fderiv ℝ u (v x)‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ := by
  rw [(hasFDerivAt_fderiv_comp hu hv x).fderiv]
  set P := fderiv ℝ u (v x)
  set Q := fderiv ℝ v x
  set P' := fderiv ℝ (fderiv ℝ u) (v x)
  set Q' := fderiv ℝ (fderiv ℝ v) x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have h1 : ‖P.comp (Q' h)‖ ≤ ‖P‖ * (‖Q'‖ * ‖h‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (Q'.le_opNorm h) (norm_nonneg _))
  have h2 : ‖(P' (Q h)).comp Q‖ ≤ ‖P'‖ * (‖Q‖ * ‖h‖) * ‖Q‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (P'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Q.le_opNorm h) (norm_nonneg _))
  calc _ ≤ ‖P.comp (Q' h)‖ + ‖(P' (Q h)).comp Q‖ := norm_add_le _ _
    _ ≤ ‖P‖ * (‖Q'‖ * ‖h‖) + ‖P'‖ * (‖Q‖ * ‖h‖) * ‖Q‖ := add_le_add h1 h2
    _ = (‖P'‖ * ‖Q‖ ^ 2 + ‖P‖ * ‖Q'‖) * ‖h‖ := by ring

/-- Uniform form of `norm_fderiv_fderiv_comp_le`. -/
theorem norm_fderiv_fderiv_comp_le_of_bound {u : F → G} {v : E → F} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {Au Av Bu Bv : ℝ} (hAu : ∀ y, ‖fderiv ℝ u y‖ ≤ Au)
    (hAv : ∀ x, ‖fderiv ℝ v x‖ ≤ Av) (hBu : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ Bu)
    (hBv : ∀ x, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ Bv) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ v)) x‖ ≤ Bu * Av ^ 2 + Au * Bv := by
  refine (norm_fderiv_fderiv_comp_le hu hv x).trans ?_
  have hBu0 : 0 ≤ Bu := (norm_nonneg (fderiv ℝ (fderiv ℝ u) (v x))).trans (hBu (v x))
  have hAu0 : 0 ≤ Au := (norm_nonneg (fderiv ℝ u (v x))).trans (hAu (v x))
  gcongr
  · exact hBu _
  · exact hAv x
  · exact hAu _
  · exact hBv x

/-- A bound on `D²f` is a Lipschitz constant for `Df`. -/
lemma lip_fderiv_of_norm_fderiv_fderiv_le {f : E → F} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x y : E) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * dist x y := by
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [← dist_eq_norm]
  exact dist_le_of_norm_fderiv_le hf2 hB x y

/-- A Lipschitz constant for `Df` bounds `D²f` (no differentiability needed: `fderiv` is `0` at
non-differentiable points). -/
lemma norm_fderiv_fderiv_le_of_lip {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L := by
  have hL' : LipschitzWith ⟨L, hL⟩ (fderiv ℝ f) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [dist_eq_norm]
    exact hlip z z'
  exact norm_fderiv_le_of_lipschitz ℝ hL'

/-! ### Iterated compositions -/

/-- Composition of a list of maps, first element applied first (the convention of
`composeList`). -/
def compList {E : Type*} : List (E → E) → E → E
  | [] => id
  | h :: rest => compList rest ∘ h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma compList_nil : compList ([] : List (E → E)) = id := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma compList_cons (h : E → E) (l : List (E → E)) :
    compList (h :: l) = compList l ∘ h := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma compList_append (l l' : List (E → E)) : compList (l ++ l') = compList l' ∘ compList l := by
  induction l with
  | nil => rfl
  | cons h l ih => simp only [List.cons_append, compList_cons, ih]; rfl

lemma one_le_list_prod_map {ι : Type*} (a : ι → ℝ) (l : List ι) (h : ∀ i ∈ l, 1 ≤ a i) :
    1 ≤ (l.map a).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := h i (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    nlinarith

lemma list_sum_map_nonneg {ι : Type*} (a : ι → ℝ) (l : List ι) (h : ∀ i ∈ l, 0 ≤ a i) :
    0 ≤ (l.map a).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i hi

lemma differentiable_compList {ι : Type*} (f : ι → E → E) (l : List ι)
    (hf : ∀ i ∈ l, Differentiable ℝ (f i)) : Differentiable ℝ (compList (l.map f)) := by
  induction l with
  | nil => exact differentiable_id
  | cons i l ih =>
    simp only [List.map_cons, compList_cons]
    exact (ih fun j hj => hf j (by simp [hj])).comp (hf i (by simp))

lemma contDiff_compList {ι : Type*} {n : WithTop ℕ∞} (f : ι → E → E) (l : List ι)
    (hf : ∀ i ∈ l, ContDiff ℝ n (f i)) : ContDiff ℝ n (compList (l.map f)) := by
  induction l with
  | nil => exact contDiff_id
  | cons i l ih =>
    simp only [List.map_cons, compList_cons]
    exact (ih fun j hj => hf j (by simp [hj])).comp (hf i (by simp))

/-- `C¹` bound for a composite: `‖D(f_{i_n} ∘ ⋯ ∘ f_{i_1})‖ ≤ ∏ a`. -/
theorem norm_fderiv_compList_le {ι : Type*} (f : ι → E → E) (a : ι → ℝ) (l : List ι)
    (hf : ∀ i ∈ l, Differentiable ℝ (f i)) (ha : ∀ i ∈ l, ∀ x, ‖fderiv ℝ (f i) x‖ ≤ a i)
    (x : E) : ‖fderiv ℝ (compList (l.map f)) x‖ ≤ (l.map a).prod := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, compList_nil, fderiv_id, List.prod_nil]
    exact ContinuousLinearMap.norm_id_le
  | cons i l ih =>
    have hf' : ∀ j ∈ l, Differentiable ℝ (f j) := fun j hj => hf j (by simp [hj])
    have ha' : ∀ j ∈ l, ∀ x, ‖fderiv ℝ (f j) x‖ ≤ a j := fun j hj => ha j (by simp [hj])
    simp only [List.map_cons, compList_cons, List.prod_cons]
    rw [fderiv_comp x (differentiable_compList f l hf' _) (hf i (by simp) x), mul_comm (a i)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (ih hf' ha' _) (ha i (by simp) x) (norm_nonneg _)
      ((norm_nonneg _).trans (ih hf' ha' (f i x)))

/-- **Iterated Lipschitz chain rule.** If `‖D f i‖ ≤ a i` with `1 ≤ a i`, and `D f i` is
`ℓ i`-Lipschitz, then the derivative of the composite of `l` is `(∏ a)² (∑ ℓ)`-Lipschitz. -/
theorem norm_sub_fderiv_compList_le {ι : Type*} (f : ι → E → E) (a ℓ : ι → ℝ) (l : List ι)
    (hf : ∀ i ∈ l, Differentiable ℝ (f i)) (ha1 : ∀ i ∈ l, 1 ≤ a i)
    (ha : ∀ i ∈ l, ∀ x, ‖fderiv ℝ (f i) x‖ ≤ a i) (hℓ : ∀ i ∈ l, 0 ≤ ℓ i)
    (hlip : ∀ i ∈ l, ∀ x y, ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ ℓ i * dist x y) (x y : E) :
    ‖fderiv ℝ (compList (l.map f)) x - fderiv ℝ (compList (l.map f)) y‖ ≤
      (l.map a).prod ^ 2 * (l.map ℓ).sum * dist x y := by
  induction l generalizing x y with
  | nil => simp
  | cons i l ih =>
    have hf' : ∀ j ∈ l, Differentiable ℝ (f j) := fun j hj => hf j (by simp [hj])
    have ha1' : ∀ j ∈ l, 1 ≤ a j := fun j hj => ha1 j (by simp [hj])
    have ha' : ∀ j ∈ l, ∀ x, ‖fderiv ℝ (f j) x‖ ≤ a j := fun j hj => ha j (by simp [hj])
    have hℓ' : ∀ j ∈ l, 0 ≤ ℓ j := fun j hj => hℓ j (by simp [hj])
    have hlip' : ∀ j ∈ l, ∀ x y, ‖fderiv ℝ (f j) x - fderiv ℝ (f j) y‖ ≤ ℓ j * dist x y :=
      fun j hj => hlip j (by simp [hj])
    have hP1 : 1 ≤ (l.map a).prod := one_le_list_prod_map a l ha1'
    have hS0 : 0 ≤ (l.map ℓ).sum := list_sum_map_nonneg ℓ l hℓ'
    have hai : 1 ≤ a i := ha1 i (by simp)
    have hℓi : 0 ≤ ℓ i := hℓ i (by simp)
    simp only [List.map_cons, compList_cons, List.prod_cons, List.sum_cons]
    refine (norm_sub_fderiv_comp_le (differentiable_compList f l hf') (hf i (by simp))
      (by positivity) (norm_fderiv_compList_le f a l hf' ha') (ha i (by simp))
      (ih hf' ha1' ha' hℓ' hlip') (hlip i (by simp)) x y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    set P := (l.map a).prod
    set S := (l.map ℓ).sum
    have key : P ≤ a i ^ 2 * P ^ 2 := by
      have ha2 : 1 ≤ a i ^ 2 := one_le_pow₀ hai
      calc P ≤ 1 * P ^ 2 := by nlinarith
        _ ≤ a i ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg P)
    have := mul_le_mul_of_nonneg_right key hℓi
    nlinarith

/-- Uniform `C¹` bound: `‖D(h_n ∘ ⋯ ∘ h_1)‖ ≤ A^n`. -/
theorem norm_fderiv_compList_const_le (l : List (E → E)) {A : ℝ}
    (hf : ∀ h ∈ l, Differentiable ℝ h) (hA : ∀ h ∈ l, ∀ x, ‖fderiv ℝ h x‖ ≤ A) (x : E) :
    ‖fderiv ℝ (compList l) x‖ ≤ A ^ l.length := by
  have := norm_fderiv_compList_le id (fun _ => A) l hf hA x
  rwa [List.map_id, List.map_const', List.prod_replicate] at this

/-- Uniform iterated Lipschitz chain rule: if `‖D h‖ ≤ A`, `1 ≤ A` and `D h` is `L`-Lipschitz for
every `h` in the list, the derivative of the composite is `n L A^{2n}`-Lipschitz. -/
theorem norm_sub_fderiv_compList_const_le (l : List (E → E)) {A L : ℝ} (hA1 : 1 ≤ A)
    (hL : 0 ≤ L) (hf : ∀ h ∈ l, Differentiable ℝ h) (hA : ∀ h ∈ l, ∀ x, ‖fderiv ℝ h x‖ ≤ A)
    (hlip : ∀ h ∈ l, ∀ x y, ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ L * dist x y) (x y : E) :
    ‖fderiv ℝ (compList l) x - fderiv ℝ (compList l) y‖ ≤
      l.length * L * A ^ (2 * l.length) * dist x y := by
  have := norm_sub_fderiv_compList_le id (fun _ => A) (fun _ => L) l hf (fun _ _ => hA1) hA
    (fun _ _ => hL) hlip x y
  rw [List.map_id, List.map_const', List.map_const', List.prod_replicate,
    List.sum_replicate, nsmul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  ring

/-! ### Inverses -/

/-- `D h (g y) ∘ D g (y) = id` when `h ∘ g = id`. -/
lemma fderiv_comp_fderiv_of_rightInverse {h : E → F} {g : F → E} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (hhg : Function.RightInverse g h) (y : F) :
    (fderiv ℝ h (g y)).comp (fderiv ℝ g y) = ContinuousLinearMap.id ℝ F := by
  rw [← fderiv_comp y (hh _) (hg _), hhg.comp_eq_id, fderiv_id]

/-- `D g (y) ∘ D h (g y) = id` when `g` and `h` are inverse to each other. -/
lemma fderiv_inv_comp_fderiv_of_leftInverse {h : E → F} {g : F → E} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (hgh : Function.LeftInverse g h)
    (hhg : Function.RightInverse g h) (y : F) :
    (fderiv ℝ g y).comp (fderiv ℝ h (g y)) = ContinuousLinearMap.id ℝ E := by
  have e := fderiv_comp (g y) (hg (h (g y))) (hh (g y))
  rw [hgh.comp_eq_id, fderiv_id, hhg y] at e
  exact e.symm

/-- **Lipschitz bound for the derivative of an inverse.** If `g` is the inverse of `h`,
`‖Dg‖ ≤ A` and `Dh` is `L`-Lipschitz, then `Dg` is `A³ L`-Lipschitz, because
`Dg(y) - Dg(y') = Dg(y) ∘ (Dh(g y') - Dh(g y)) ∘ Dg(y')`. -/
theorem norm_sub_fderiv_inv_le {h : E → F} {g : F → E} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (hgh : Function.LeftInverse g h) (hhg : Function.RightInverse g h)
    {A L : ℝ} (hL : 0 ≤ L) (hA : ∀ y, ‖fderiv ℝ g y‖ ≤ A)
    (hlip : ∀ x x', ‖fderiv ℝ h x - fderiv ℝ h x'‖ ≤ L * dist x x') (y y' : F) :
    ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ A ^ 3 * L * dist y y' := by
  have hA0 : 0 ≤ A := (norm_nonneg (fderiv ℝ g y)).trans (hA y)
  have hd : dist (g y') (g y) ≤ A * dist y y' := by
    rw [dist_comm y y']
    exact dist_le_of_norm_fderiv_le hg hA y' y
  have e : fderiv ℝ g y - fderiv ℝ g y' =
      ((fderiv ℝ g y).comp (fderiv ℝ h (g y') - fderiv ℝ h (g y))).comp (fderiv ℝ g y') := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      fderiv_inv_comp_fderiv_of_leftInverse hh hg hgh hhg y, ContinuousLinearMap.comp_assoc,
      fderiv_comp_fderiv_of_rightInverse hh hg hhg y', ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  rw [e]
  have h1 : ‖fderiv ℝ h (g y') - fderiv ℝ h (g y)‖ ≤ L * (A * dist y y') :=
    (hlip _ _).trans (mul_le_mul_of_nonneg_left hd hL)
  calc _ ≤ ‖fderiv ℝ g y‖ * ‖fderiv ℝ h (g y') - fderiv ℝ h (g y)‖ * ‖fderiv ℝ g y'‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ A * (L * (A * dist y y')) * A :=
        mul_le_mul (mul_le_mul (hA y) h1 (norm_nonneg _) hA0) (hA y') (norm_nonneg _)
          (mul_nonneg hA0 (mul_nonneg hL (mul_nonneg hA0 dist_nonneg)))
    _ = A ^ 3 * L * dist y y' := by ring

end General

/-! ### The plane: the `2 × 2` adjugate bound -/

/-- **Adjugate bound.** For `|det M| = 1`, any right inverse `N` of `M` satisfies
`‖N‖ ≤ 2 ‖M‖` in the sup-operator norm. -/
lemma opNorm_le_two_mul_of_comp_eq_id (M N : R2 →L[ℝ] R2) (hM : |M.det| = 1)
    (hMN : M.comp N = ContinuousLinearMap.id ℝ R2) : ‖N‖ ≤ 2 * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h := norm_le_two_mul_opNorm_mul_norm_apply M hM (N y)
  have e : M (N y) = y := by
    have := congrArg (fun T : R2 →L[ℝ] R2 => T y) hMN
    simpa using this
  rwa [e] at h

/-- **Adjugate bound** for a linear equivalence: `‖M⁻¹‖ ≤ 2 ‖M‖` when `|det M| = 1`. -/
lemma norm_symm_le_two_mul (M : R2 ≃L[ℝ] R2) (hM : |(M : R2 →L[ℝ] R2).det| = 1) :
    ‖(M.symm : R2 →L[ℝ] R2)‖ ≤ 2 * ‖(M : R2 →L[ℝ] R2)‖ :=
  opNorm_le_two_mul_of_comp_eq_id _ _ hM (by ext x; simp)

/-- For an area-preserving map `h` with inverse `g`: `‖Dg(y)‖ ≤ 2 ‖Dh(g y)‖`. -/
lemma norm_fderiv_inv_le_two_mul {h g : R2 → R2} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (hhg : Function.RightInverse g h)
    (hdet : ∀ x, |(fderiv ℝ h x).det| = 1) (y : R2) :
    ‖fderiv ℝ g y‖ ≤ 2 * ‖fderiv ℝ h (g y)‖ :=
  opNorm_le_two_mul_of_comp_eq_id _ _ (hdet _) (fderiv_comp_fderiv_of_rightInverse hh hg hhg y)

/-- **Inverse of an area-preserving map.** If `‖Dh‖ ≤ A`, `|det Dh| = 1` and `Dh` is
`L`-Lipschitz, then `D(h⁻¹)` is `(2A)³ L`-Lipschitz. -/
theorem norm_sub_fderiv_inv_le_of_det {h g : R2 → R2} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (hgh : Function.LeftInverse g h) (hhg : Function.RightInverse g h)
    (hdet : ∀ x, |(fderiv ℝ h x).det| = 1) {A L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x, ‖fderiv ℝ h x‖ ≤ A)
    (hlip : ∀ x x', ‖fderiv ℝ h x - fderiv ℝ h x'‖ ≤ L * dist x x') (y y' : R2) :
    ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ (2 * A) ^ 3 * L * dist y y' :=
  norm_sub_fderiv_inv_le hh hg hgh hhg hL
    (fun z => (norm_fderiv_inv_le_two_mul hh hg hhg hdet z).trans (by linarith [hA (g z)]))
    hlip y y'

end TorusEoA

import TorusEoA.LiftMap
import TorusEoA.Planar
import TorusEoA.Markov
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# The torus and its unit-direction bundle

Section 3 of the torus paper works on `N_S = 𝕋² × ℙ¹` (L123). We use the bundle of
directions `𝕋² × Dir`, where `Dir` is the unit sphere of the sup norm on `ℝ²`. A direction
`d` and its negative are different points, so this is the double cover of `N_S`. All
quantities used in Section 3 (the stretch `log ‖D_x h v‖ / ‖v‖`, stationary lifts, common
lifts) pass between the two bundles, and only positivity statements are used downstream.
Using vectors rather than lines avoids trigonometry.

* `lattice` is `ℤ² ⊂ ℝ²`, and `Torus = ℝ² ⧸ ℤ²` is a compact metric space.
* `ConservativeMap.torusMap h` is the map induced on the torus.
* `ConservativeMap.bundleMap h` is `ĥ (x, d) = (h x, D_x h d / ‖D_x h d‖)`.
* `stretch M v = log (|M v| / |v|)` with the Euclidean length `|·|`, and
  `ConservativeMap.gamma h (x, d) = stretch (D_x h) d` is `γ_h` (L294).
* `drift F = (γ_f + γ_g)/2` is `Γ_{1/2}` (L296).

The main result, `sum_log_eq_sum_iterate`, rewrites the average in `ExpandingOnAverage` as
`Σ_{j<N} P^j Γ` evaluated on the bundle.
-/

open MeasureTheory

namespace TorusEoA

/-! ### The lattice and the torus -/

/-- The integer lattice `ℤ² ⊂ ℝ²`. -/
def lattice : AddSubgroup R2 := (AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin 2)).range

lemma lat_mem_lattice (n : Fin 2 → ℤ) : lat n ∈ lattice := ⟨n, rfl⟩

lemma mem_lattice_iff (x : R2) : x ∈ lattice ↔ ∃ n : Fin 2 → ℤ, x = lat n := by
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact lat_mem_lattice n

instance lattice_isClosed : IsClosed (lattice : Set R2) := by
  have h : (lattice : Set R2) = Set.pi Set.univ (fun _ => Set.range ((↑) : ℤ → ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, mem_lattice_iff, Set.mem_pi, Set.mem_univ, Set.mem_range,
      true_implies]
    constructor
    · rintro ⟨n, rfl⟩ i; exact ⟨n i, rfl⟩
    · intro hx
      choose n hn using hx
      exact ⟨n, funext fun i => (hn i).symm⟩
  rw [h]
  exact isClosed_set_pi fun _ _ => Real.isClosed_range_intCast

/-- The flat torus `𝕋² = ℝ² ⧸ ℤ²`. -/
abbrev Torus := R2 ⧸ lattice

/-- The projection `ℝ² → 𝕋²`. -/
abbrev tproj : R2 → Torus := QuotientAddGroup.mk

lemma tproj_add_lat (x : R2) (n : Fin 2 → ℤ) : tproj (x + lat n) = tproj x := by
  rw [QuotientAddGroup.eq]
  simpa using lattice.neg_mem (lat_mem_lattice n)

lemma tproj_eq_iff (x y : R2) : tproj x = tproj y ↔ ∃ n : Fin 2 → ℤ, y = x + lat n := by
  rw [QuotientAddGroup.eq, mem_lattice_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; abel⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by abel⟩

lemma continuous_tproj : Continuous tproj := continuous_quotient_mk'

instance : CompactSpace Torus := by
  refine ⟨?_⟩
  have h : (Set.univ : Set Torus) = tproj '' Set.Icc (0 : R2) 1 := by
    refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨x - lat (floorVec x), sub_floorVec_mem x, ?_⟩
      rw [show x - lat (floorVec x) = x + lat (-floorVec x) by funext i; simp [lat, sub_eq_add_neg], tproj_add_lat]
  rw [h]
  exact isCompact_Icc.image continuous_tproj

/-- Descend a `ℤ²`-periodic function on `ℝ²` to the torus. -/
def descend {Y : Type*} (φ : R2 → Y) (hφ : ∀ x n, φ (x + lat n) = φ x) : Torus → Y :=
  Quotient.lift φ (by
    intro a b hab
    have : tproj a = tproj b := Quotient.sound hab
    obtain ⟨n, rfl⟩ := (tproj_eq_iff a b).1 this
    exact (hφ a n).symm)

@[simp] lemma descend_tproj {Y : Type*} (φ : R2 → Y) (hφ) (x : R2) :
    descend φ hφ (tproj x) = φ x := rfl

lemma continuous_descend {Y : Type*} [TopologicalSpace Y] (φ : R2 → Y) (hφ)
    (hc : Continuous φ) : Continuous (descend φ hφ) :=
  hc.quotient_lift _

/-! ### Directions -/

/-- Directions: the unit sphere of the sup norm on `ℝ²`. -/
abbrev Dir := Metric.sphere (0 : R2) 1

/-- The direction bundle `𝕋² × Dir`. -/
abbrev Bundle := Torus × Dir

lemma Dir.ne_zero (d : Dir) : (d : R2) ≠ 0 := by
  intro h
  have := d.2
  rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
  exact zero_ne_one this

/-- Normalization of a nonzero vector to a direction. -/
noncomputable def toDir (v : R2) (hv : v ≠ 0) : Dir :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

@[simp] lemma coe_toDir (v : R2) (hv : v ≠ 0) : (toDir v hv : R2) = ‖v‖⁻¹ • v := rfl

/-! ### Euclidean length and the stretch -/

lemma euclNorm_smul (c : ℝ) (v : R2) : euclNorm (c • v) = |c| * euclNorm v := by
  unfold euclNorm
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (c * v 0) ^ 2 + (c * v 1) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclNorm_pos {v : R2} (hv : v ≠ 0) : 0 < euclNorm v := by
  rcases (euclNorm_nonneg v).eq_or_lt with h | h
  · exfalso
    have h1 := norm_le_euclNorm v
    rw [← h] at h1
    exact hv (norm_le_zero_iff.mp h1)
  · exact h

lemma continuous_euclNorm : Continuous euclNorm := by
  unfold euclNorm
  fun_prop

/-- `stretch M v = log (|M v| / |v|)`, the logarithmic stretch of `v` (Euclidean length). -/
noncomputable def stretch (M : R2 →L[ℝ] R2) (v : R2) : ℝ :=
  Real.log (euclNorm (M v) / euclNorm v)

lemma stretch_smul (M : R2 →L[ℝ] R2) (v : R2) {c : ℝ} (hc : c ≠ 0) :
    stretch M (c • v) = stretch M v := by
  unfold stretch
  rw [map_smul, euclNorm_smul, euclNorm_smul]
  rcases eq_or_ne (euclNorm v) 0 with h | h
  · simp [h]
  · rw [mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

lemma stretch_comp (M N : R2 →L[ℝ] R2) (v : R2) (hv : v ≠ 0) (hMv : M v ≠ 0)
    (hNMv : N (M v) ≠ 0) :
    stretch (N.comp M) v = stretch M v + stretch N (M v) := by
  unfold stretch
  have h1 := euclNorm_pos hv
  have h2 := euclNorm_pos hMv
  have h3 := euclNorm_pos hNMv
  rw [← Real.log_mul (by positivity) (by positivity), ContinuousLinearMap.comp_apply]
  congr 1
  field_simp

lemma stretch_of_euclNorm_eq_one (M : R2 →L[ℝ] R2) {v : R2} (hv : euclNorm v = 1) :
    stretch M v = Real.log (euclNorm (M v)) := by
  rw [stretch, hv, div_one]

/-! ### Invertibility of derivatives -/

lemma apply_ne_zero_of_abs_det (M : R2 →L[ℝ] R2) (hM : |M.det| = 1) {v : R2} (hv : v ≠ 0) :
    M v ≠ 0 := by
  have hdet : IsUnit (LinearMap.det (M : R2 →ₗ[ℝ] R2)) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have : |M.det| = 0 := by rw [ContinuousLinearMap.det, h0, abs_zero]
    rw [hM] at this
    exact one_ne_zero this
  have hunit := (LinearMap.isUnit_iff_isUnit_det _).mpr hdet
  have hinj : Function.Injective (M : R2 →ₗ[ℝ] R2) :=
    (Module.End.isUnit_iff _).mp hunit |>.injective
  intro h
  apply hv
  apply hinj
  simpa using h

/-! ### Maps induced on the torus and on the direction bundle -/

lemma toDir_smul_pos (v : R2) (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) (hcv : c • v ≠ 0) :
    toDir (c • v) hcv = toDir v hv := by
  apply Subtype.ext
  simp only [coe_toDir, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

namespace ConservativeMap

variable (h : ConservativeMap)

/-- The map induced by `h` on the torus. -/
def torusMap : Torus → Torus :=
  descend (fun x => tproj (h.toFun x)) (fun x n => by
    show tproj (h.toFun (x + lat n)) = tproj (h.toFun x)
    rw [h.toFun_add_lat, tproj_add_lat])

@[simp] lemma torusMap_tproj (x : R2) : h.torusMap (tproj x) = tproj (h.toFun x) := rfl

lemma continuous_torusMap : Continuous h.torusMap :=
  continuous_descend _ _ (continuous_tproj.comp h.contDiff_toFun.continuous)

/-- The derivative of `h`, as a function on the torus. -/
noncomputable def derT : Torus → (R2 →L[ℝ] R2) :=
  descend (fderiv ℝ h.toFun) (fun x n => h.toLift.fderiv_add_lat x n)

@[simp] lemma derT_tproj (x : R2) : h.derT (tproj x) = fderiv ℝ h.toFun x := rfl

lemma continuous_derT : Continuous h.derT :=
  continuous_descend _ _ h.toLift.continuous_fderiv

lemma derT_apply_ne_zero (q : Torus) {v : R2} (hv : v ≠ 0) : h.derT q v ≠ 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact apply_ne_zero_of_abs_det _ (h.abs_det x) hv

/-- `|det D h| = 1` everywhere on the torus. -/
lemma abs_det_derT (q : Torus) : |(h.derT q).det| = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact h.abs_det x

/-- The lifted map `ĥ (x, d) = (h x, D_x h d / ‖D_x h d‖)` on the direction bundle. -/
noncomputable def bundleMap (z : Bundle) : Bundle :=
  (h.torusMap z.1, toDir (h.derT z.1 z.2) (h.derT_apply_ne_zero z.1 (Dir.ne_zero z.2)))

lemma continuous_bundleMap : Continuous h.bundleMap := by
  have hM : Continuous fun z : Bundle => h.derT z.1 (z.2 : R2) :=
    (h.continuous_derT.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  refine (h.continuous_torusMap.comp continuous_fst).prodMk ?_
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_norm.comp hM).inv₀ fun z =>
    norm_ne_zero_iff.mpr (h.derT_apply_ne_zero z.1 (Dir.ne_zero z.2))).smul hM

/-- `γ_h (x, d) = log (|D_x h d| / |d|)` (L294). -/
noncomputable def gamma (z : Bundle) : ℝ := stretch (h.derT z.1) z.2

lemma continuous_gamma : Continuous h.gamma := by
  have hM : Continuous fun z : Bundle => h.derT z.1 (z.2 : R2) :=
    (h.continuous_derT.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  unfold gamma stretch
  refine Continuous.log ?_ fun z => ?_
  · exact (continuous_euclNorm.comp hM).div
      (continuous_euclNorm.comp (continuous_subtype_val.comp continuous_snd))
      fun z => (euclNorm_pos (Dir.ne_zero z.2)).ne'
  · exact (div_pos (euclNorm_pos (h.derT_apply_ne_zero z.1 (Dir.ne_zero z.2)))
      (euclNorm_pos (Dir.ne_zero z.2))).ne'

end ConservativeMap

namespace ConservativePair

variable (F : ConservativePair)

/-- The generator selected by a letter: `true ↦ f`, `false ↦ g`. -/
def sel (b : Bool) : ConservativeMap := if b then F.1 else F.2

lemma gen_eq_sel (b : Bool) : F.gen b = (F.sel b).toFun := by cases b <;> rfl

/-- `Γ_{1/2} = (γ_f + γ_g)/2` (L296). -/
noncomputable def drift (z : Bundle) : ℝ := (F.1.gamma z + F.2.gamma z) / 2

lemma continuous_drift : Continuous F.drift :=
  (F.1.continuous_gamma.add F.2.continuous_gamma).div_const 2

/-- The Markov operator `P_{1/2}` of the lifted pair on functions on the bundle. -/
noncomputable abbrev P : (Bundle → ℝ) → Bundle → ℝ := markovOp F.1.bundleMap F.2.bundleMap

/-- `S_w (z) = log ‖D W_w|_d‖`, defined recursively along the word (L296). -/
noncomputable def wordStretch : List Bool → Bundle → ℝ
  | [] => fun _ => 0
  | b :: w => fun z => (F.sel b).gamma z + wordStretch w ((F.sel b).bundleMap z)

/-- The cocycle identity: `S_w` computes the stretch of the derivative of the word map. -/
theorem wordStretch_tproj (w : List Bool) (x v : R2) (hv : v ≠ 0) :
    F.wordStretch w (tproj x, toDir v hv) = stretch (fderiv ℝ (wordMap F w) x) v := by
  induction w generalizing x v with
  | nil =>
    simp only [wordStretch, wordMap, fderiv_id, stretch, ContinuousLinearMap.id_apply]
    rw [div_self (euclNorm_pos hv).ne', Real.log_one]
  | cons b w ih =>
    set h := F.sel b
    have hD : fderiv ℝ h.toFun x v ≠ 0 := apply_ne_zero_of_abs_det _ (h.abs_det x) hv
    have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hmap : h.bundleMap (tproj x, toDir v hv) = (tproj (h.toFun x), toDir _ hD) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      have hDn : ‖fderiv ℝ h.toFun x v‖ ≠ 0 := norm_ne_zero_iff.mpr hD
      show ‖fderiv ℝ h.toFun x (‖v‖⁻¹ • v)‖⁻¹ • fderiv ℝ h.toFun x (‖v‖⁻¹ • v) =
        ‖fderiv ℝ h.toFun x v‖⁻¹ • fderiv ℝ h.toFun x v
      simp only [map_smul, norm_smul, norm_inv, norm_norm, smul_smul]
      congr 1
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp
    have hdiff : DifferentiableAt ℝ (wordMap F w) (h.toFun x) :=
      (differentiable_wordMap F w) _
    have hdiffh : DifferentiableAt ℝ h.toFun x :=
      (h.contDiff_toFun.differentiable (by norm_num)) x
    have hcomp : wordMap F (b :: w) = wordMap F w ∘ h.toFun := by
      rw [wordMap, F.gen_eq_sel]
    have hW : fderiv ℝ (wordMap F w) (h.toFun x) (fderiv ℝ h.toFun x v) ≠ 0 :=
      apply_ne_zero_of_abs_det _ (abs_det_fderiv_wordMap F w _) hD
    simp only [wordStretch]
    rw [hmap, ih, hcomp, fderiv_comp x hdiff hdiffh, stretch_comp _ _ _ hv hD hW]
    congr 1
    change stretch (fderiv ℝ h.toFun x) (‖v‖⁻¹ • v) = _
    exact stretch_smul _ _ hpos.ne'

lemma sel_true : F.sel true = F.1 := rfl
lemma sel_false : F.sel false = F.2 := rfl

/-- Averaging `S_w` over all words of length `N` gives `Σ_{j<N} P^j Γ` (L297). -/
theorem sum_wordStretch (N : ℕ) (z : Bundle) :
    ∑ w : Fin N → Bool, F.wordStretch (List.ofFn w) z =
      (2 : ℝ) ^ N * ∑ j ∈ Finset.range N, (F.P)^[j] F.drift z := by
  induction N generalizing z with
  | zero => simp [wordStretch]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      wordStretch, Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [ih, ih, Finset.sum_range_succ', Function.iterate_zero, id]
    have hshift : ∀ j, (F.P)^[j + 1] F.drift z =
        ((F.P)^[j] F.drift (F.1.bundleMap z) + (F.P)^[j] F.drift (F.2.bundleMap z)) / 2 := by
      intro j
      rw [Function.iterate_succ_apply']
      rfl
    simp only [hshift, ← Finset.sum_div, Finset.sum_add_distrib, sel_true, sel_false, drift]
    push_cast
    ring

/-- **Bridge to `(eq:av)`.** A uniform lower bound for the Cesàro averages of `P^j Γ` on the
bundle gives expansion on average. -/
theorem expandingOnAverage_of_bundle (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (hχ : 0 < χ)
    (hbound : ∀ z : Bundle, χ ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (F.P)^[j] F.drift z) :
    ExpandingOnAverage F := by
  refine ⟨N, hN, χ, hχ, fun x v hv => ?_⟩
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0] at hv; simp [euclNorm] at hv
  have hsum : ∑ w : Fin N → Bool, Real.log (euclNorm (fderiv ℝ (wordMap F (List.ofFn w)) x v))
      = (2 : ℝ) ^ N * ∑ j ∈ Finset.range N, (F.P)^[j] F.drift (tproj x, toDir v hv0) := by
    rw [← sum_wordStretch]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordStretch_tproj, stretch_of_euclNorm_eq_one _ hv]
  rw [hsum]
  convert hbound (tproj x, toDir v hv0) using 1
  field_simp

end ConservativePair

end TorusEoA

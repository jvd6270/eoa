import TorusEoA.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Lifts of torus maps: periodic bounds and stability of compositions

Internal infrastructure for the openness half of the main theorem (paper, proof of
`lem:exp`, last sentence: for fixed `N` the expansion average is `C¹`-continuous).

A `LiftMap` is a `C¹` lift of a (not necessarily invertible) torus map. Derivatives of
lifts are `ℤ²`-periodic, hence bounded and uniformly continuous with respect to the torus
distance; lifts are Lipschitz for the torus distance. The main result, `near_word`, says that
the composition along a fixed word depends `C¹`-continuously on the pair of generators.
-/

namespace TorusEoA

/-! ### Integer vectors -/

@[simp] lemma lat_zero : lat 0 = 0 := by funext i; simp [lat]

lemma lat_add (m n : Fin 2 → ℤ) : lat (m + n) = lat m + lat n := by
  funext i; simp [lat]

lemma lat_sub (m n : Fin 2 → ℤ) : lat (m - n) = lat m - lat n := by
  funext i; simp [lat]

/-- Integer parts of the coordinates. -/
noncomputable def floorVec (x : R2) : Fin 2 → ℤ := fun i => ⌊x i⌋

lemma sub_floorVec_mem (x : R2) : x - lat (floorVec x) ∈ Set.Icc (0 : R2) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Pi.zero_apply, Pi.sub_apply, lat, floorVec]
    exact sub_nonneg.mpr (Int.floor_le _)
  · simp only [Pi.one_apply, Pi.sub_apply, lat, floorVec]
    linarith [Int.lt_floor_add_one (x i)]

/-! ### The torus distance -/

lemma TorusClose.mono {δ δ' : ℝ} {a b : R2} (h : TorusClose δ a b) (hδ : δ ≤ δ') :
    TorusClose δ' a b := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.trans_le hδ⟩

lemma TorusClose.refl {δ : ℝ} (hδ : 0 < δ) (a : R2) : TorusClose δ a a :=
  ⟨0, by simpa using hδ⟩

lemma TorusClose.trans {δ₁ δ₂ : ℝ} {a b c : R2} (h₁ : TorusClose δ₁ a b)
    (h₂ : TorusClose δ₂ b c) : TorusClose (δ₁ + δ₂) a c := by
  obtain ⟨m₁, h₁⟩ := h₁
  obtain ⟨m₂, h₂⟩ := h₂
  refine ⟨m₁ + m₂, ?_⟩
  have : a - c - lat (m₁ + m₂) = (a - b - lat m₁) + (b - c - lat m₂) := by
    rw [lat_add]; abel
  rw [this]
  exact (norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)

/-! ### Lifts -/

/-- A `C¹` lift of a torus map: `toFun (x + n) = toFun x + A n` for an integer matrix `A`. -/
structure LiftMap where
  toFun : R2 → R2
  contDiff : ContDiff ℝ 1 toFun
  A : Matrix (Fin 2) (Fin 2) ℤ
  add_lat : ∀ x n, toFun (x + lat n) = toFun x + lat (A.mulVec n)

namespace LiftMap

variable (u : LiftMap)

lemma differentiable : Differentiable ℝ u.toFun := u.contDiff.differentiable one_ne_zero

lemma continuous_fderiv : Continuous (fderiv ℝ u.toFun) :=
  u.contDiff.continuous_fderiv one_ne_zero

/-- Derivatives of lifts are `ℤ²`-periodic. -/
lemma fderiv_add_lat (x : R2) (n : Fin 2 → ℤ) :
    fderiv ℝ u.toFun (x + lat n) = fderiv ℝ u.toFun x := by
  have h : (fun y => u.toFun (y + lat n)) = fun y => u.toFun y + lat (u.A.mulVec n) := by
    funext y; exact u.add_lat y n
  rw [← fderiv_comp_add_right, h, fderiv_add_const]

/-- Derivatives of lifts are uniformly bounded. -/
lemma exists_bound : ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ u.toFun x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : R2)) (b := 1)).exists_bound_of_continuousOn
    u.continuous_fderiv.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  calc ‖fderiv ℝ u.toFun x‖
      = ‖fderiv ℝ u.toFun (x - lat (floorVec x) + lat (floorVec x))‖ := by
        rw [sub_add_cancel]
    _ = ‖fderiv ℝ u.toFun (x - lat (floorVec x))‖ := by rw [u.fderiv_add_lat]
    _ ≤ C := hC _ (sub_floorVec_mem x)
    _ ≤ max C 0 := le_max_left _ _

/-- Derivatives of lifts are uniformly continuous for the torus distance. -/
lemma uniform_fderiv : ∀ ε > 0, ∃ δ > 0, ∀ a b : R2, TorusClose δ a b →
    ‖fderiv ℝ u.toFun a - fderiv ℝ u.toFun b‖ < ε := by
  intro ε hε
  have hK : IsCompact (Set.Icc (-1 : R2) 2) := isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous u.continuous_fderiv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun a b hab => ?_⟩
  obtain ⟨m, hm⟩ := hab
  set n := floorVec a with hn
  set a₀ := a - lat n with ha₀
  set b₀ := b + lat m - lat n with hb₀
  have ha₀mem : a₀ ∈ Set.Icc (0 : R2) 1 := sub_floorVec_mem a
  have hdiff : a₀ - b₀ = a - b - lat m := by rw [ha₀, hb₀]; abel
  have hclose : ‖a₀ - b₀‖ < min δ 1 := by rw [hdiff]; exact hm
  have hcoord : ∀ i, |a₀ i - b₀ i| < 1 := fun i => by
    have h1 := norm_le_pi_norm (a₀ - b₀) i
    rw [Real.norm_eq_abs, Pi.sub_apply] at h1
    linarith [min_le_right δ 1]
  have ha₀K : a₀ ∈ Set.Icc (-1 : R2) 2 := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := ha₀mem.1 i; simp only [Pi.zero_apply] at this
      show (-1 : ℝ) ≤ a₀ i; linarith
    · have := ha₀mem.2 i; simp only [Pi.one_apply] at this
      show a₀ i ≤ (2 : ℝ); linarith
  have hb₀K : b₀ ∈ Set.Icc (-1 : R2) 2 := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 := ha₀mem.1 i; simp only [Pi.zero_apply] at h0
      have := (abs_lt.mp (hcoord i)).2
      show (-1 : ℝ) ≤ b₀ i; linarith
    · have h1 := ha₀mem.2 i; simp only [Pi.one_apply] at h1
      have := (abs_lt.mp (hcoord i)).1
      show b₀ i ≤ (2 : ℝ); linarith
  have ea : fderiv ℝ u.toFun a = fderiv ℝ u.toFun a₀ := by
    rw [← u.fderiv_add_lat a₀ n, ha₀, sub_add_cancel]
  have eb : fderiv ℝ u.toFun b = fderiv ℝ u.toFun b₀ := by
    rw [← u.fderiv_add_lat b₀ (n - m), hb₀, lat_sub]
    congr 1; abel
  rw [ea, eb, ← dist_eq_norm]
  exact h a₀ ha₀K b₀ hb₀K (by rw [dist_eq_norm]; exact hclose.trans_le (min_le_left _ _))

/-- Lifts are Lipschitz for the torus distance. -/
lemma torus_lipschitz : ∃ L, 0 < L ∧ ∀ (δ : ℝ) (a b : R2), TorusClose δ a b →
    TorusClose (L * δ) (u.toFun a) (u.toFun b) := by
  obtain ⟨C, hC0, hC⟩ := u.exists_bound
  refine ⟨C + 1, by linarith, fun δ a b hab => ?_⟩
  obtain ⟨m, hm⟩ := hab
  refine ⟨u.A.mulVec m, ?_⟩
  have key : u.toFun a - u.toFun b - lat (u.A.mulVec m) = u.toFun a - u.toFun (b + lat m) := by
    rw [u.add_lat]; abel
  rw [key]
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => u.differentiable x) (fun x _ => hC x) (Set.mem_univ (b + lat m)) (Set.mem_univ a)
  have e : a - (b + lat m) = a - b - lat m := by abel
  rw [e] at hmv
  calc ‖u.toFun a - u.toFun (b + lat m)‖ ≤ C * ‖a - b - lat m‖ := hmv
    _ ≤ (C + 1) * ‖a - b - lat m‖ := by nlinarith [norm_nonneg (a - b - lat m)]
    _ < (C + 1) * δ := mul_lt_mul_of_pos_left hm (by linarith)

/-- Composition of lifts. -/
def comp (u h : LiftMap) : LiftMap where
  toFun := u.toFun ∘ h.toFun
  contDiff := u.contDiff.comp h.contDiff
  A := u.A * h.A
  add_lat x n := by simp only [Function.comp, h.add_lat, u.add_lat, Matrix.mulVec_mulVec]

/-- The identity lift. -/
def id : LiftMap where
  toFun := _root_.id
  contDiff := contDiff_id
  A := 1
  add_lat x n := by simp [Matrix.one_mulVec]

end LiftMap

/-! ### `C¹`-closeness of lifts and its stability under composition -/

/-- `u` and `u'` are within `ε` in the `C¹` sense: values within `ε` on the torus and
derivatives within `ε`, at every point. -/
def Near (ε : ℝ) (u u' : R2 → R2) : Prop :=
  ∀ x, TorusClose ε (u x) (u' x) ∧ ‖fderiv ℝ u x - fderiv ℝ u' x‖ < ε

lemma Near.mono {ε ε' : ℝ} {u u' : R2 → R2} (h : Near ε u u') (hε : ε ≤ ε') : Near ε' u u' :=
  fun x => ⟨(h x).1.mono hε, (h x).2.trans_le hε⟩

/-- Composition is `C¹`-continuous at a fixed pair of lifts. -/
theorem near_comp (u h : LiftMap) : ∀ ε > 0, ∃ δ > 0, ∀ u' h' : LiftMap,
    Near δ u.toFun u'.toFun → Near δ h.toFun h'.toFun →
      Near ε (u.toFun ∘ h.toFun) (u'.toFun ∘ h'.toFun) := by
  intro ε hε
  obtain ⟨Cu, hCu0, hCu⟩ := u.exists_bound
  obtain ⟨Ch, hCh0, hCh⟩ := h.exists_bound
  obtain ⟨L, hL0, hL⟩ := u.torus_lipschitz
  set K := Cu + Ch + L + 1 with hK
  have hKpos : 0 < K := by linarith
  obtain ⟨ω, hω0, hω⟩ := u.uniform_fderiv (ε / (4 * K)) (by positivity)
  refine ⟨min (min ω 1) (ε / (4 * K)), by positivity, fun u' h' hu hh x => ?_⟩
  set δ := min (min ω 1) (ε / (4 * K)) with hδ
  have hδω : δ ≤ ω := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / (4 * K) := min_le_right _ _
  have hδ0 : 0 < δ := by positivity
  have hKδ : K * δ ≤ ε / 4 := by
    calc K * δ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hδε hKpos.le
      _ = ε / 4 := by field_simp
  obtain ⟨hhx, hhd⟩ := hh x
  obtain ⟨hux, hud⟩ := hu (h'.toFun x)
  refine ⟨?_, ?_⟩
  · -- values
    have h1 := hL δ _ _ hhx
    have h2 := h1.trans hux
    refine h2.mono ?_
    nlinarith
  · -- derivatives
    have hdu := u.differentiable
    have hdh := h.differentiable
    have hdu' := u'.differentiable
    have hdh' := h'.differentiable
    rw [fderiv_comp x (hdu _) (hdh _), fderiv_comp x (hdu' _) (hdh' _)]
    set P := fderiv ℝ u.toFun (h.toFun x)
    set P' := fderiv ℝ u.toFun (h'.toFun x)
    set Q := fderiv ℝ u'.toFun (h'.toFun x)
    set R := fderiv ℝ h.toFun x
    set R' := fderiv ℝ h'.toFun x
    have hPP' : ‖P - P'‖ < ε / (4 * K) := hω _ _ (hhx.mono hδω)
    have hQ : ‖Q‖ ≤ Cu + 1 := by
      have : ‖Q‖ ≤ ‖P'‖ + ‖P' - Q‖ := by
        calc ‖Q‖ = ‖P' - (P' - Q)‖ := by abel_nf
          _ ≤ ‖P'‖ + ‖P' - Q‖ := norm_sub_le _ _
      linarith [hCu (h'.toFun x)]
    have split : P.comp R - Q.comp R' = (P - P').comp R + (P' - Q).comp R + Q.comp (R - R') := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [split]
    have t1 : ‖(P - P').comp R‖ ≤ ε / (4 * K) * Ch :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hPP'.le (hCh x) (norm_nonneg _) (by positivity))
    have t2 : ‖(P' - Q).comp R‖ ≤ δ * Ch :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hud.le (hCh x) (norm_nonneg _) hδ0.le)
    have t3 : ‖Q.comp (R - R')‖ ≤ (Cu + 1) * δ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hQ hhd.le (norm_nonneg _) (by linarith))
    have e1 : ε / (4 * K) * Ch ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : δ * Ch ≤ ε / 4 := by nlinarith
    have e3 : (Cu + 1) * δ ≤ ε / 4 := by nlinarith
    calc ‖(P - P').comp R + (P' - Q).comp R + Q.comp (R - R')‖
        ≤ ‖(P - P').comp R‖ + ‖(P' - Q).comp R‖ + ‖Q.comp (R - R')‖ := norm_add₃_le
      _ < ε := by linarith

/-! ### Words -/

/-- A conservative map as a lift. -/
def ConservativeMap.toLift (f : ConservativeMap) : LiftMap :=
  ⟨f.toFun, f.contDiff_toFun.of_le (by norm_num), f.A, f.toFun_add_lat⟩

/-- The generator selected by a letter, as a lift. -/
def genLift (F : ConservativePair) (b : Bool) : LiftMap :=
  if b then F.1.toLift else F.2.toLift

lemma genLift_toFun (F : ConservativePair) (b : Bool) : (genLift F b).toFun = F.gen b := by
  cases b <;> rfl

/-- The composition along a word, as a lift. -/
def wordLift (F : ConservativePair) : List Bool → LiftMap
  | [] => LiftMap.id
  | b :: w => (wordLift F w).comp (genLift F b)

lemma wordLift_toFun (F : ConservativePair) (w : List Bool) :
    (wordLift F w).toFun = wordMap F w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [wordLift, wordMap, ← ih, ← genLift_toFun]
    rfl

lemma differentiable_wordMap (F : ConservativePair) (w : List Bool) :
    Differentiable ℝ (wordMap F w) := by
  rw [← wordLift_toFun]; exact (wordLift F w).differentiable

lemma C1Close.near {δ : ℝ} {f g : ConservativeMap} (h : C1Close δ f g) :
    Near δ f.toFun g.toFun := h

lemma C1Close.mono {δ δ' : ℝ} {f g : ConservativeMap} (h : C1Close δ f g) (hδ : δ ≤ δ') :
    C1Close δ' f g := Near.mono h hδ

/-- **Compositions along a fixed word depend `C¹`-continuously on the pair.** -/
theorem near_word (F : ConservativePair) (w : List Bool) : ∀ ε > 0, ∃ δ > 0,
    ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      Near ε (wordMap F w) (wordMap G w) := by
  induction w with
  | nil =>
    intro ε hε
    refine ⟨1, one_pos, fun G _ _ x => ⟨TorusClose.refl hε _, ?_⟩⟩
    simpa [wordMap] using hε
  | cons b w ih =>
    intro ε hε
    obtain ⟨δ₁, hδ₁, hc⟩ := near_comp (wordLift F w) (genLift F b) ε hε
    obtain ⟨δ₂, hδ₂, hw⟩ := ih δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun G h₁ h₂ => ?_⟩
    have hu : Near δ₁ (wordLift F w).toFun (wordLift G w).toFun := by
      rw [wordLift_toFun, wordLift_toFun]
      exact hw G (h₁.mono (min_le_right _ _)) (h₂.mono (min_le_right _ _))
    have hh : Near δ₁ (genLift F b).toFun (genLift G b).toFun := by
      rw [genLift_toFun, genLift_toFun]
      cases b
      · exact (h₂.mono (min_le_left _ _)).near
      · exact (h₁.mono (min_le_left _ _)).near
    have := hc (wordLift G w) (genLift G b) hu hh
    simpa only [wordLift_toFun, genLift_toFun, wordMap] using this

/-- Words in conservative maps have Jacobian of absolute value one. -/
theorem abs_det_fderiv_wordMap (F : ConservativePair) (w : List Bool) (x : R2) :
    |(fderiv ℝ (wordMap F w) x).det| = 1 := by
  induction w generalizing x with
  | nil =>
    simp only [wordMap, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id, abs_one]
  | cons b w ih =>
    have hg : Differentiable ℝ (F.gen b) := by
      rw [← genLift_toFun]; exact (genLift F b).differentiable
    have hdet : ∀ y, |(fderiv ℝ (F.gen b) y).det| = 1 := by
      intro y; cases b
      · exact F.2.abs_det y
      · exact F.1.abs_det y
    simp only [wordMap]
    rw [fderiv_comp x (differentiable_wordMap F w _) (hg x)]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul]
    rw [← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ih, hdet, one_mul]

end TorusEoA

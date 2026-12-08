import TorusEoA.Bundle
import Mathlib.MeasureTheory.Function.Floor

/-!
# A partition of the direction bundle with two resolutions

Torus paper L355–358 ("a partition with two resolutions"): the partition `P_j` of the bundle
into products of half-open base squares of side `1/(j+1)²` and direction cells of side
`1/(j+1)` (here: `Dir ∩` sup-norm cubes, since `Dir` is the sup-norm unit sphere rather than
the projective line). Cells are indexed by a finite type, are measurable, and have base
diameter `≤ 1/(j+1)²` and direction diameter `≤ 1/(j+1)`.
-/

open MeasureTheory

namespace TorusEoA

/-- Two reals whose `c`-multiples are nonnegative with equal natural floors are `1/c`-close. -/
lemma abs_sub_le_of_floor_eq {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ c * a) (hb : 0 ≤ c * b)
    (h : ⌊c * a⌋₊ = ⌊c * b⌋₊) : |a - b| ≤ 1 / c := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one (c * a)
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one (c * b)
  rw [h] at h1 h2
  have hlt : |c * a - c * b| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← mul_sub, abs_mul, abs_of_pos hc] at hlt
  rw [le_div_iff₀ hc]
  linarith [mul_comm c |a - b|]

/-- A `Fin`-valued natural floor is measurable. -/
lemma measurable_finFloor {α : Type*} [MeasurableSpace α] {n : ℕ} {g : α → ℝ}
    (hg : Measurable g) (hlt : ∀ x, ⌊g x⌋₊ < n) :
    Measurable fun x => (⟨⌊g x⌋₊, hlt x⟩ : Fin n) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x => (⟨⌊g x⌋₊, hlt x⟩ : Fin n)) ⁻¹' {k} = (fun x => ⌊g x⌋₊) ⁻¹' {(k : ℕ)} := by
    ext x
    simp [Fin.ext_iff]
  rw [this]
  exact (Nat.measurable_floor.comp hg) (measurableSet_singleton _)

lemma baseFloor_lt (j : ℕ) (t : ℝ) : ⌊((j : ℝ) + 1) ^ 2 * Int.fract t⌋₊ < (j + 1) ^ 2 := by
  rw [Nat.floor_lt' (by positivity)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one t)

/-- Base cell coordinate `i` of a point of `ℝ²`. -/
noncomputable def baseFloor (j : ℕ) (x : R2) (i : Fin 2) : Fin ((j + 1) ^ 2) :=
  ⟨⌊((j : ℝ) + 1) ^ 2 * Int.fract (x i)⌋₊, baseFloor_lt j (x i)⟩

/-- Base cell index of a point of `ℝ²`; it is `ℤ²`-periodic. -/
noncomputable def baseIdxR (j : ℕ) (x : R2) : Fin ((j + 1) ^ 2) × Fin ((j + 1) ^ 2) :=
  (baseFloor j x 0, baseFloor j x 1)

lemma baseIdxR_add_lat (j : ℕ) (x : R2) (n : Fin 2 → ℤ) :
    baseIdxR j (x + lat n) = baseIdxR j x := by
  simp [baseIdxR, baseFloor, lat, Int.fract_add_intCast]

/-- Base cells: squares of side `1/(j+1)^2`. -/
noncomputable def baseIdx (j : ℕ) : Torus → Fin ((j + 1) ^ 2) × Fin ((j + 1) ^ 2) :=
  descend (baseIdxR j) (baseIdxR_add_lat j)

lemma dirFloor_lt (j : ℕ) (d : Dir) (i : Fin 2) :
    ⌊((j : ℝ) + 1) * ((d : R2) i + 1)⌋₊ < 2 * j + 3 := by
  rw [Nat.floor_lt' (by omega)]
  have hn : ‖(d : R2)‖ = 1 := by simp
  have hd : |(d : R2) i| ≤ 1 := by
    have := norm_le_pi_norm (d : R2) i
    rw [Real.norm_eq_abs] at this
    linarith
  have := (abs_le.1 hd).2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  nlinarith

lemma dir_add_one_nonneg (d : Dir) (i : Fin 2) : 0 ≤ (d : R2) i + 1 := by
  have hn : ‖(d : R2)‖ = 1 := by simp
  have := norm_le_pi_norm (d : R2) i
  rw [Real.norm_eq_abs] at this
  linarith [neg_abs_le ((d : R2) i)]

/-- Direction cell coordinate `i`. -/
noncomputable def dirFloor (j : ℕ) (d : Dir) (i : Fin 2) : Fin (2 * j + 3) :=
  ⟨⌊((j : ℝ) + 1) * ((d : R2) i + 1)⌋₊, dirFloor_lt j d i⟩

/-- Direction cells: `Dir ∩` cubes of side `1/(j+1)`. -/
noncomputable def dirIdx (j : ℕ) (d : Dir) : Fin (2 * j + 3) × Fin (2 * j + 3) :=
  (dirFloor j d 0, dirFloor j d 1)

/-- The cell of `P_j` containing a point of the bundle. -/
noncomputable def cellIdx (j : ℕ) (z : Bundle) :
    (Fin ((j + 1) ^ 2) × Fin ((j + 1) ^ 2)) × (Fin (2 * j + 3) × Fin (2 * j + 3)) :=
  (baseIdx j z.1, dirIdx j z.2)

lemma measurable_baseIdxR (j : ℕ) : Measurable (baseIdxR j) := by
  have h : ∀ i : Fin 2, Measurable fun x : R2 => baseFloor j x i := fun i =>
    measurable_finFloor (g := fun x : R2 => ((j : ℝ) + 1) ^ 2 * Int.fract (x i))
      (measurable_const.mul (measurable_fract.comp (measurable_pi_apply i)))
      (fun x => baseFloor_lt j (x i))
  exact Measurable.prodMk (f := fun x => baseFloor j x 0) (h 0) (h 1)

lemma measurable_baseIdx (j : ℕ) : Measurable (baseIdx j) :=
  measurable_from_quotient.2 (measurable_baseIdxR j)

lemma measurable_dirIdx (j : ℕ) : Measurable (dirIdx j) := by
  have h : ∀ i : Fin 2, Measurable fun d : Dir => dirFloor j d i := fun i =>
    measurable_finFloor (g := fun d : Dir => ((j : ℝ) + 1) * ((d : R2) i + 1))
      (measurable_const.mul
        (((measurable_pi_apply i).comp measurable_subtype_coe).add measurable_const))
      (fun d => dirFloor_lt j d i)
  exact Measurable.prodMk (f := fun d => dirFloor j d 0) (h 0) (h 1)

lemma measurable_cellIdx (j : ℕ) : Measurable (cellIdx j) :=
  ((measurable_baseIdx j).comp measurable_fst).prodMk ((measurable_dirIdx j).comp measurable_snd)

theorem measurableSet_cellIdx (j : ℕ) (i) : MeasurableSet (cellIdx j ⁻¹' {i}) :=
  measurable_cellIdx j (measurableSet_singleton i)

lemma dist_tproj_le (j : ℕ) (x y : R2) (h : baseIdx j (tproj x) = baseIdx j (tproj y)) :
    dist (tproj x) (tproj y) ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  have h' : baseIdxR j x = baseIdxR j y := h
  have hi : ∀ i : Fin 2, baseFloor j x i = baseFloor j y i := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst h'
    · exact congrArg Prod.snd h'
  set fx : R2 := fun i => Int.fract (x i) with hfx
  set fy : R2 := fun i => Int.fract (y i) with hfy
  have hx : tproj x = tproj fx := by
    rw [← tproj_add_lat fx (fun i => ⌊x i⌋)]
    congr 1
    funext i
    simp [hfx, lat, Int.fract_add_floor]
  have hy : tproj y = tproj fy := by
    rw [← tproj_add_lat fy (fun i => ⌊y i⌋)]
    congr 1
    funext i
    simp [hfy, lat, Int.fract_add_floor]
  have hN : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
  have hcoord : ‖fx - fy‖ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have hfl := congrArg Fin.val (hi i)
    simp only [baseFloor] at hfl
    exact abs_sub_le_of_floor_eq hN
      (mul_nonneg hN.le (Int.fract_nonneg _)) (mul_nonneg hN.le (Int.fract_nonneg _)) hfl
  rw [hx, hy, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.norm_mk_le_norm).trans hcoord

/-- Cells of `P_j` have base diameter `≤ 1/(j+1)^2` and direction diameter `≤ 1/(j+1)`. -/
theorem dist_fst_le_of_cellIdx_eq (j : ℕ) {z z' : Bundle} (h : cellIdx j z = cellIdx j z') :
    dist z.1 z'.1 ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  have hb : baseIdx j z.1 = baseIdx j z'.1 := congrArg Prod.fst h
  obtain ⟨q, d⟩ := z
  obtain ⟨q', d'⟩ := z'
  simp only at hb ⊢
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    induction q' using QuotientAddGroup.induction_on with
    | H y => exact dist_tproj_le j x y hb

theorem dist_snd_le_of_cellIdx_eq (j : ℕ) {z z' : Bundle} (h : cellIdx j z = cellIdx j z') :
    dist z.2 z'.2 ≤ 1 / ((j : ℝ) + 1) := by
  have hd : dirIdx j z.2 = dirIdx j z'.2 := congrArg Prod.snd h
  have hi : ∀ i : Fin 2, dirFloor j z.2 i = dirFloor j z'.2 i := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst hd
    · exact congrArg Prod.snd hd
  have hN : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  have hfl := congrArg Fin.val (hi i)
  simp only [dirFloor] at hfl
  have := abs_sub_le_of_floor_eq hN (mul_nonneg hN.le (dir_add_one_nonneg _ i))
    (mul_nonneg hN.le (dir_add_one_nonneg _ i)) hfl
  rwa [add_sub_add_right_eq_sub] at this

theorem dist_le_of_cellIdx_eq (j : ℕ) {z z' : Bundle} (h : cellIdx j z = cellIdx j z') :
    dist z z' ≤ 1 / ((j : ℝ) + 1) := by
  have hN : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hsq : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [Prod.dist_eq]
  exact max_le ((dist_fst_le_of_cellIdx_eq j h).trans hsq) (dist_snd_le_of_cellIdx_eq j h)

end TorusEoA

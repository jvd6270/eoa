import TorusEoA.BundlePartition
import TorusEoA.GridCount

/-!
# The base count in the counting step of `lem:entropy`

Torus paper L364–368: "The base projection of `Ŵ⁻¹Q` meets at most `C(1+L_u(y))²` base squares,
by its diameter." Here: the image under a lift map `g` of a set within `u = 1/(j+1)²` of a point
`y` meets at most `(4Λ + 2)²` base cells of `P_j`, where `Λ` bounds `‖Dg‖` on the `2u`-ball
around `y`.

Proof: pick representatives within `2u` of `y` (quotient norm), apply the mean value inequality
(images have diameter `≤ 4Λu`), and count grid squares of side `u` (`ncard_grid_le`), through
which the base index factors (`⌊m · fract t⌋₊` is a function of `⌊m t⌋`).
-/

open Filter Topology

namespace TorusEoA

namespace LiftMap

/-- The map induced on the torus by a periodic lift (`LiftMap`, LiftMap.lean). -/
noncomputable def torusMap (g : LiftMap) : Torus → Torus :=
  descend (fun x => tproj (g.toFun x)) (fun x n => by
    show tproj (g.toFun (x + lat n)) = tproj (g.toFun x)
    rw [g.add_lat, tproj_add_lat])

lemma torusMap_tproj (g : LiftMap) (x : R2) : g.torusMap (tproj x) = tproj (g.toFun x) := rfl

end LiftMap

/-- `⌊s⌋` is recovered from `⌊m s⌋` for a positive integer `m`. -/
lemma floor_eq_floor_floor_mul_div (m : ℕ) (hm : 0 < m) (s : ℝ) :
    ⌊s⌋ = ⌊(⌊(m : ℝ) * s⌋ : ℝ) / m⌋ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  symm
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hmR]
    have h1 : ((m : ℤ) * ⌊s⌋ : ℤ) ≤ ⌊(m : ℝ) * s⌋ := by
      rw [Int.le_floor]
      push_cast
      nlinarith [Int.floor_le s]
    have h2 : (((m : ℤ) * ⌊s⌋ : ℤ) : ℝ) ≤ (⌊(m : ℝ) * s⌋ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  · rw [div_lt_iff₀ hmR]
    have h1 := Int.floor_le ((m : ℝ) * s)
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one s) hmR
    nlinarith

/-- `⌊m · fract t⌋₊` is a function of `⌊m t⌋`. -/
lemma natFloor_mul_fract_eq (m : ℕ) (hm : 0 < m) {t t' : ℝ}
    (h : ⌊(m : ℝ) * t⌋ = ⌊(m : ℝ) * t'⌋) :
    ⌊(m : ℝ) * Int.fract t⌋₊ = ⌊(m : ℝ) * Int.fract t'⌋₊ := by
  have hfl : ⌊t⌋ = ⌊t'⌋ := by
    rw [floor_eq_floor_floor_mul_div m hm t, floor_eq_floor_floor_mul_div m hm t', h]
  have e : ∀ s : ℝ, (m : ℝ) * Int.fract s = (m : ℝ) * s - (((m : ℤ) * ⌊s⌋ : ℤ) : ℝ) := by
    intro s
    rw [Int.fract]
    push_cast
    ring
  rw [e t, e t', ← Int.floor_toNat, ← Int.floor_toNat, Int.floor_sub_intCast,
    Int.floor_sub_intCast, h, hfl]

/-- The base index of a point of `ℝ²` factors through its grid index at scale `1/(j+1)²`. -/
lemma baseIdxR_eq_of_grid_eq (j : ℕ) {z z' : R2}
    (h : (⌊z 0 / (1 / ((j : ℝ) + 1) ^ 2)⌋, ⌊z 1 / (1 / ((j : ℝ) + 1) ^ 2)⌋) =
      (⌊z' 0 / (1 / ((j : ℝ) + 1) ^ 2)⌋, ⌊z' 1 / (1 / ((j : ℝ) + 1) ^ 2)⌋)) :
    baseIdxR j z = baseIdxR j z' := by
  have hc : ((j : ℝ) + 1) ^ 2 = (((j + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hdiv : ∀ t : ℝ, t / (1 / ((j : ℝ) + 1) ^ 2) = (((j + 1) ^ 2 : ℕ) : ℝ) * t := by
    intro t
    rw [div_div_eq_mul_div, div_one, mul_comm, hc]
  have hm : 0 < (j + 1) ^ 2 := by positivity
  obtain ⟨h0, h1⟩ := Prod.mk.inj h
  rw [hdiv, hdiv] at h0 h1
  simp only [baseIdxR, baseFloor, Prod.mk.injEq, Fin.mk.injEq, hc]
  exact ⟨natFloor_mul_fract_eq _ hm h0, natFloor_mul_fract_eq _ hm h1⟩

/-- If `f` factors through `k` on `T`, then `f '' T` has at most as many points as `k '' T`. -/
lemma ncard_image_le_of_factor {α β γ : Type*} [Nonempty γ] (f : α → β) (k : α → γ)
    (T : Set α) (hfin : (k '' T).Finite) (h : ∀ a ∈ T, ∀ b ∈ T, k a = k b → f a = f b) :
    (f '' T).ncard ≤ (k '' T).ncard := by
  classical
  let ψ : β → γ := fun b =>
    if hb : ∃ a ∈ T, f a = b then k (Classical.choose hb) else Classical.arbitrary γ
  refine Set.ncard_le_ncard_of_injOn ψ ?_ ?_ hfin
  · rintro _ ⟨a, ha, rfl⟩
    have hb : ∃ a' ∈ T, f a' = f a := ⟨a, ha, rfl⟩
    simp only [ψ, hb, dite_true]
    exact ⟨_, (Classical.choose_spec hb).1, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have ha' : ∃ a' ∈ T, f a' = f a := ⟨a, ha, rfl⟩
    have hb' : ∃ a' ∈ T, f a' = f b := ⟨b, hb, rfl⟩
    simp only [ψ, ha', hb', dite_true] at hab
    have := h _ (Classical.choose_spec ha').1 _ (Classical.choose_spec hb').1 hab
    rw [(Classical.choose_spec ha').2, (Classical.choose_spec hb').2] at this
    exact this

/-- The image under a lift map of a set within `u = 1/(j+1)²` of a point meets at most
`(4Λ + 2)²` base cells, where `Λ` bounds the derivative near the point. -/
theorem ncard_baseIdx_image_le (g : LiftMap) (j : ℕ) (y : R2) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x, dist x y ≤ 2 / ((j:ℝ)+1)^2 → ‖fderiv ℝ g.toFun x‖ ≤ Λ) (S : Set Torus)
    (hS : ∀ s ∈ S, dist s (tproj y) ≤ 1 / ((j:ℝ)+1)^2) :
    ((baseIdx j '' (g.torusMap '' S)).ncard : ℝ) ≤ (4 * Λ + 2) ^ 2 := by
  set u : ℝ := 1 / ((j : ℝ) + 1) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have h2u : 2 * u = 2 / ((j : ℝ) + 1) ^ 2 := by rw [hu]; ring
  -- Representatives within `2u` of `y`.
  set R : Set R2 := {x | dist x y ≤ 2 * u ∧ tproj x ∈ S} with hR
  have hrep : ∀ s ∈ S, ∃ x ∈ R, tproj x = s := by
    intro s hs
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨n, hn, hlt⟩ := QuotientAddGroup.exists_norm_add_lt lattice (x₀ - y) hu0
    have hq : ‖(QuotientAddGroup.mk' lattice (x₀ - y))‖ ≤ u := by
      have := hS _ hs
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub] at this
      exact this
    have htx : tproj (x₀ + n) = tproj x₀ := by
      show ((x₀ + n : R2) : R2 ⧸ lattice) = ((x₀ : R2) : R2 ⧸ lattice)
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff n).2 hn, add_zero]
    refine ⟨x₀ + n, ⟨?_, ?_⟩, htx⟩
    · rw [dist_eq_norm, show x₀ + n - y = x₀ - y + n by abel]
      linarith
    · show tproj (x₀ + n) ∈ S
      rw [htx]
      exact hs
  -- Mean value inequality on the `2u`-ball.
  have hmvt : ∀ x ∈ R, ‖g.toFun x - g.toFun y‖ ≤ Λ * (2 * u) := by
    intro x hx
    have hball : ∀ z ∈ Metric.closedBall y (2 * u), ‖fderiv ℝ g.toFun z‖ ≤ Λ := by
      intro z hz
      apply hΛ
      rw [← h2u]
      exact hz
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => g.differentiable z)
      hball (convex_closedBall y (2 * u)) (Metric.mem_closedBall_self (by positivity))
      (show x ∈ Metric.closedBall y (2 * u) from hx.1)
    calc ‖g.toFun x - g.toFun y‖ ≤ Λ * ‖x - y‖ := hmv
      _ ≤ Λ * (2 * u) := by
          gcongr
          rw [← dist_eq_norm]
          exact hx.1
  set T : Set R2 := g.toFun '' R with hT
  have hTdiam : ∀ a ∈ T, ∀ b ∈ T, dist a b ≤ 4 * Λ * u := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    calc dist (g.toFun x) (g.toFun x')
        ≤ dist (g.toFun x) (g.toFun y) + dist (g.toFun x') (g.toFun y) :=
          dist_triangle_right _ _ _
      _ = ‖g.toFun x - g.toFun y‖ + ‖g.toFun x' - g.toFun y‖ := by
          rw [dist_eq_norm, dist_eq_norm]
      _ ≤ Λ * (2 * u) + Λ * (2 * u) := add_le_add (hmvt x hx) (hmvt x' hx')
      _ = 4 * Λ * u := by ring
  have hsub : baseIdx j '' (g.torusMap '' S) ⊆ baseIdxR j '' T := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hrep s hs
    exact ⟨g.toFun x, ⟨x, hx, rfl⟩, rfl⟩
  set grid : R2 → ℤ × ℤ := fun z => (⌊z 0 / u⌋, ⌊z 1 / u⌋) with hgrid
  have hfin : (grid '' T).Finite := by
    refine (Set.finite_Icc
      (⌊(g.toFun y 0 - Λ * (2 * u)) / u⌋, ⌊(g.toFun y 1 - Λ * (2 * u)) / u⌋)
      (⌊(g.toFun y 0 + Λ * (2 * u)) / u⌋, ⌊(g.toFun y 1 + Λ * (2 * u)) / u⌋)).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hb := hmvt x hx
    have hc : ∀ i, |g.toFun x i - g.toFun y i| ≤ Λ * (2 * u) := fun i => by
      have := norm_le_pi_norm (g.toFun x - g.toFun y) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans hb
    have hlo : ∀ i, ⌊(g.toFun y i - Λ * (2 * u)) / u⌋ ≤ ⌊g.toFun x i / u⌋ := fun i =>
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hc i)).1]) hu0.le)
    have hhi : ∀ i, ⌊g.toFun x i / u⌋ ≤ ⌊(g.toFun y i + Λ * (2 * u)) / u⌋ := fun i =>
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hc i)).2]) hu0.le)
    exact ⟨Prod.mk_le_mk.2 ⟨hlo 0, hlo 1⟩, Prod.mk_le_mk.2 ⟨hhi 0, hhi 1⟩⟩
  have h1 : (baseIdx j '' (g.torusMap '' S)).ncard ≤ (baseIdxR j '' T).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (baseIdxR j '' T).ncard ≤ (grid '' T).ncard :=
    ncard_image_le_of_factor _ _ T hfin fun a _ b _ hab => baseIdxR_eq_of_grid_eq j hab
  have h3 := ncard_grid_le u (4 * Λ * u) hu0 (by positivity) T hTdiam
  have h4 : 4 * Λ * u / u + 2 = 4 * Λ + 2 := by field_simp
  calc ((baseIdx j '' (g.torusMap '' S)).ncard : ℝ) ≤ ((grid '' T).ncard : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ (4 * Λ * u / u + 2) ^ 2 := h3
    _ = (4 * Λ + 2) ^ 2 := by rw [h4]

end TorusEoA

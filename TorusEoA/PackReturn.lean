import TorusEoA.OrbitTree
import TorusEoA.DerivLipschitz
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A packing bound for short returns (`lem:packreturn`, L633–638)

Fix a pair whose nonempty reduced words have finitely many fixed points, each nondegenerate
(`D_x w − I` invertible; the conclusion of `lem:graph`). For a length `D` and `c > 0`, a
`δ`-separated set contains at most `C(F, D, c)` points `y` with `dist(w y, y) ≤ c δ` for some
nonempty reduced `w` of length at most `D`, uniformly in `0 < δ < 1`.

* `card_filter_dist_le_of_sep`: a `δ`-separated set has at most `(2⌈R⌉ + 1)²` points in a
  closed ball of radius `R δ` (grid count on lifts).
* `ConservativeMap.exists_local_dist_le`: near a nondegenerate fixed point `z`,
  `dist(y, z) ≤ K dist(h y, y)` (linear estimate with the derivative of the lifted displacement).
* `ConservativeMap.exists_dist_fix_le`: off small balls at the fixed points the displacement
  has a positive minimum, so small displacements are linearly close to a fixed point.
* `ConservativePair.exists_card_nearReturn_le`: the lemma.
-/

open Filter Topology

namespace TorusEoA

/-! ### Packing on the torus -/

lemma dist_tproj_le_dist (a b : R2) : dist (tproj a) (tproj b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma floor_div_mem_Icc {a δ R : ℝ} (hδ : 0 < δ) (ha : |a| ≤ R * δ) :
    ⌊a / δ⌋ ∈ Finset.Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊ := by
  have hR := Nat.le_ceil R
  have h1 : a / δ ≤ R := by rw [div_le_iff₀ hδ]; linarith [le_abs_self a]
  have h2 : -R ≤ a / δ := by rw [le_div_iff₀ hδ]; linarith [neg_abs_le a]
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · have := Int.floor_le (a / δ)
    have : (⌊a / δ⌋ : ℝ) ≤ ((⌈R⌉₊ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma abs_sub_lt_of_floor_div_eq {a b δ : ℝ} (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊b / δ⌋) :
    |a - b| < δ := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this

/-- **Packing.** A `δ`-separated set has at most `(2⌈R⌉ + 1)²` points in a closed ball of radius
`R δ`. -/
lemma card_filter_dist_le_of_sep (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (S : Finset Torus)
    (hS : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') (z : Torus) :
    (S.filter fun y => dist y z ≤ R * δ).card ≤ (2 * ⌈R⌉₊ + 1) ^ 2 := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hrep : ∀ y : Torus, ∃ x : R2, tproj x = y ∧ dist x x₀ = dist y (tproj x₀) := by
    intro y
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, hn⟩ := exists_rep_dist_eq x₀ x'
    exact ⟨x' + lat n, tproj_add_lat x' n, by rw [dist_comm, hn, dist_comm]⟩
  choose rep hrep1 hrep2 using hrep
  set N := ⌈R⌉₊
  let cell : Torus → ℤ × ℤ := fun y =>
    (⌊(rep y 0 - x₀ 0) / δ⌋, ⌊(rep y 1 - x₀ 1) / δ⌋)
  have hcoord : ∀ y : Torus, ∀ i : Fin 2, |rep y i - x₀ i| ≤ dist y (tproj x₀) := by
    intro y i
    rw [← hrep2, ← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  have hmaps : ∀ y ∈ S.filter (fun y => dist y (tproj x₀) ≤ R * δ),
      cell y ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_product]
    exact ⟨floor_div_mem_Icc hδ ((hcoord y 0).trans hy.2),
      floor_div_mem_Icc hδ ((hcoord y 1).trans hy.2)⟩
  have hinj : Set.InjOn cell (S.filter fun y => dist y (tproj x₀) ≤ R * δ) := by
    intro y hy y' hy' hyy
    rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
    by_contra hne
    have hsep := hS y hy.1 y' hy'.1 hne
    have hlt : dist (rep y) (rep y') < δ := by
      rw [dist_pi_lt_iff hδ, Fin.forall_fin_two, Real.dist_eq, Real.dist_eq]
      simp only [cell, Prod.mk.injEq] at hyy
      constructor
      · have := abs_sub_lt_of_floor_div_eq hδ hyy.1
        rwa [show rep y 0 - x₀ 0 - (rep y' 0 - x₀ 0) = rep y 0 - rep y' 0 by ring] at this
      · have := abs_sub_lt_of_floor_div_eq hδ hyy.2
        rwa [show rep y 1 - x₀ 1 - (rep y' 1 - x₀ 1) = rep y 1 - rep y' 1 by ring] at this
    have hle : dist y y' ≤ dist (rep y) (rep y') := by
      have := dist_tproj_le_dist (rep y) (rep y')
      rwa [hrep1, hrep1] at this
    linarith
  calc _ ≤ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).card :=
        Finset.card_le_card_of_injOn cell (fun y hy => hmaps y hy) hinj
    _ = (2 * N + 1) ^ 2 := by
      rw [Finset.card_product, Int.card_Icc]
      have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [this, sq]

/-! ### Near-returns are linearly close to fixed points -/

lemma one_le_norm_lat_sub {m n : Fin 2 → ℤ} (h : m ≠ n) : 1 ≤ ‖lat m - lat n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : (1 : ℝ) ≤ |((m i - n i : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  calc (1 : ℝ) ≤ |((m i - n i : ℤ) : ℝ)| := h1
    _ = ‖(lat m - lat n) i‖ := by simp [lat, Real.norm_eq_abs]
    _ ≤ ‖lat m - lat n‖ := norm_le_pi_norm _ i

namespace ConservativeMap

variable (h : ConservativeMap)

/-- **Local estimate.** Near a nondegenerate fixed point `z`, `dist(y, z) ≤ K dist(h y, y)`. -/
lemma exists_local_dist_le (z : Torus) (hz : h.torusMap z = z)
    (hinj : Function.Injective (h.derT z - ContinuousLinearMap.id ℝ R2)) :
    ∃ r > 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ y : Torus, dist y z < r → dist y z ≤ K * dist (h.torusMap y) y := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [torusMap_tproj] at hz
  obtain ⟨n, hn⟩ := (tproj_eq_iff x₀ (h.toFun x₀)).1 hz.symm
  set A : R2 →L[ℝ] R2 := fderiv ℝ h.toFun x₀ - ContinuousLinearMap.id ℝ R2 with hA
  have hinj' : Function.Injective (A : R2 →ₗ[ℝ] R2) := hinj
  obtain ⟨M, hMpos, hM⟩ := (A : R2 →ₗ[ℝ] R2).injective_iff_antilipschitz.mp hinj'
  have hbound : ∀ v, ‖v‖ ≤ (M : ℝ) * ‖A v‖ := fun v => A.bound_of_antilipschitz hM v
  have hMpos' : (0 : ℝ) < M := hMpos
  set g : R2 → R2 := fun x => h.toFun x - x with hg_def
  have hg : HasFDerivAt g A x₀ :=
    (h.toLift.differentiable x₀).hasFDerivAt.sub (hasFDerivAt_id x₀)
  have hgx₀ : g x₀ = lat n := by simp only [g, hn]; abel
  have hε : (0 : ℝ) < 1 / (2 * M) := by positivity
  have h1 := hg.isLittleO.def hε
  have h2 := hg.continuousAt.eventually (Metric.ball_mem_nhds (g x₀) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨r, hr, 2 * M, by positivity, fun y hy => ?_⟩
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨m, hm⟩ := exists_rep_dist_eq x₀ x'
  set x := x' + lat m
  have hxy : tproj x = tproj x' := tproj_add_lat x' m
  have hdx : dist x x₀ = dist (tproj x') (tproj x₀) := by rw [dist_comm, hm, dist_comm]
  obtain ⟨hlo, hcont⟩ := hball (show dist x x₀ < r by rw [hdx]; exact hy)
  rw [dist_eq_norm, hgx₀] at hcont
  -- the displacement on the torus equals the lifted displacement from `lat n`
  have hdisp : ‖g x - lat n‖ ≤ dist (h.torusMap (tproj x')) (tproj x') := by
    rw [← hxy, torusMap_tproj]
    obtain ⟨m', hm'⟩ := exists_rep_dist_eq (h.toFun x) x
    rw [← hm', dist_eq_norm]
    have e : h.toFun x - (x + lat m') = g x - lat m' := by simp only [g]; abel
    rw [e]
    by_cases hmn : m' = n
    · rw [hmn]
    · have h3 := one_le_norm_lat_sub hmn
      have h4 : ‖lat m' - lat n‖ ≤ ‖g x - lat m'‖ + ‖g x - lat n‖ := by
        calc ‖lat m' - lat n‖ = ‖(g x - lat n) - (g x - lat m')‖ := by congr 1; abel
          _ ≤ ‖g x - lat n‖ + ‖g x - lat m'‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
  have hlin : ‖A (x - x₀)‖ ≤ ‖g x - lat n‖ + 1 / (2 * M) * ‖x - x₀‖ := by
    rw [← hgx₀]
    calc ‖A (x - x₀)‖ = ‖(g x - g x₀) - (g x - g x₀ - A (x - x₀))‖ := by congr 1; abel
      _ ≤ ‖g x - g x₀‖ + ‖g x - g x₀ - A (x - x₀)‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have hkey : ‖x - x₀‖ ≤ 2 * M * ‖g x - lat n‖ := by
    have h5 := hbound (x - x₀)
    have h6 : (M : ℝ) * (1 / (2 * M) * ‖x - x₀‖) = ‖x - x₀‖ / 2 := by
      field_simp
    have h7 : (M : ℝ) * ‖A (x - x₀)‖ ≤ M * ‖g x - lat n‖ + ‖x - x₀‖ / 2 := by
      rw [← h6, ← mul_add]
      exact mul_le_mul_of_nonneg_left hlin hMpos'.le
    linarith
  calc dist (tproj x') (tproj x₀) = ‖x - x₀‖ := by rw [← hdx, dist_eq_norm]
    _ ≤ 2 * M * ‖g x - lat n‖ := hkey
    _ ≤ 2 * M * dist (h.torusMap (tproj x')) (tproj x') := by gcongr

/-- **Near-returns.** If the fixed points of `h` are finitely many and nondegenerate, there are
`ρ > 0` and `K` such that every `y` with `dist(h y, y) < ρ` lies within
`K dist(h y, y)` of a fixed point. -/
lemma exists_dist_fix_le (hfin : {x : Torus | h.torusMap x = x}.Finite)
    (hnd : ∀ x, h.torusMap x = x →
      Function.Injective (h.derT x - ContinuousLinearMap.id ℝ R2)) :
    ∃ ρ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Torus, dist (h.torusMap y) y < ρ →
      ∃ z ∈ hfin.toFinset, dist y z ≤ K * dist (h.torusMap y) y := by
  have hloc : ∀ z : Torus, ∃ r > 0, ∃ K : ℝ, 0 ≤ K ∧ (h.torusMap z = z →
      ∀ y : Torus, dist y z < r → dist y z ≤ K * dist (h.torusMap y) y) := by
    intro z
    by_cases hz : h.torusMap z = z
    · obtain ⟨r, hr, K, hK, hloc⟩ := h.exists_local_dist_le z hz (hnd z hz)
      exact ⟨r, hr, K, hK, fun _ => hloc⟩
    · exact ⟨1, one_pos, 0, le_rfl, fun h' => absurd h' hz⟩
  choose r hr K hK hloc using hloc
  set Z := hfin.toFinset
  set U : Set Torus := ⋃ z ∈ Z, Metric.ball z (r z) with hU
  have hUo : IsOpen U := isOpen_biUnion fun z _ => Metric.isOpen_ball
  have hc : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hcont : Continuous fun y => dist (h.torusMap y) y :=
    h.continuous_torusMap.dist continuous_id
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ > 0, ∀ y ∈ Uᶜ, ρ ≤ dist (h.torusMap y) y := by
    rcases (Uᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
      refine ⟨dist (h.torusMap y₀) y₀, ?_, fun y hy => isMinOn_iff.1 hmin y hy⟩
      rcases (dist_nonneg (x := h.torusMap y₀) (y := y₀)).eq_or_lt with h0 | h0
      · exfalso
        have hfix : h.torusMap y₀ = y₀ := dist_eq_zero.1 h0.symm
        apply hy₀
        exact Set.mem_iUnion₂.2 ⟨y₀, hfin.mem_toFinset.2 hfix, Metric.mem_ball_self (hr y₀)⟩
      · exact h0
  refine ⟨ρ, hρ, ∑ z ∈ Z, K z, Finset.sum_nonneg fun z _ => hK z, fun y hy => ?_⟩
  have hyU : y ∈ U := by
    by_contra hyU
    exact absurd (hρle y hyU) (not_le.2 hy)
  obtain ⟨z, hzZ, hyz⟩ := Set.mem_iUnion₂.1 hyU
  refine ⟨z, hzZ, ?_⟩
  have hfix : h.torusMap z = z := hfin.mem_toFinset.1 hzZ
  calc dist y z ≤ K z * dist (h.torusMap y) y := hloc z hfix y hyz
    _ ≤ (∑ z ∈ Z, K z) * dist (h.torusMap y) y := by
      gcongr
      exact Finset.single_le_sum (fun z _ => hK z) hzZ

/-- **One word.** For small `δ`, a `δ`-separated set has a bounded number of points displaced by
at most `c δ`. -/
lemma exists_card_nearReturn_word_le (hfin : {x : Torus | h.torusMap x = x}.Finite)
    (hnd : ∀ x, h.torusMap x = x →
      Function.Injective (h.derT x - ContinuousLinearMap.id ℝ R2)) (c : ℝ) (hc : 0 < c) :
    ∃ δ₁ > 0, ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∀ S : Finset Torus,
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') →
      (S.filter fun y => dist (h.torusMap y) y ≤ c * δ).card ≤ C := by
  classical
  obtain ⟨ρ, hρ, K, hK, hnear⟩ := h.exists_dist_fix_le hfin hnd
  refine ⟨ρ / c, div_pos hρ hc, hfin.toFinset.card * (2 * ⌈K * c⌉₊ + 1) ^ 2,
    fun δ hδ hδ₁ S hS => ?_⟩
  have hsub : S.filter (fun y => dist (h.torusMap y) y ≤ c * δ) ⊆
      hfin.toFinset.biUnion fun z => S.filter fun y => dist y z ≤ (K * c) * δ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hlt : dist (h.torusMap y) y < ρ := by
      have : δ * c < ρ := (lt_div_iff₀ hc).1 hδ₁
      linarith [hy.2]
    obtain ⟨z, hz, hyz⟩ := hnear y hlt
    rw [Finset.mem_biUnion]
    refine ⟨z, hz, Finset.mem_filter.2 ⟨hy.1, ?_⟩⟩
    calc dist y z ≤ K * dist (h.torusMap y) y := hyz
      _ ≤ K * (c * δ) := by gcongr; exact hy.2
      _ = K * c * δ := by ring
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ hfin.toFinset, (S.filter fun y => dist y z ≤ (K * c) * δ).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ hfin.toFinset, (2 * ⌈K * c⌉₊ + 1) ^ 2 :=
      Finset.sum_le_sum fun z _ => card_filter_dist_le_of_sep _ hδ S hS z
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end ConservativeMap

namespace ConservativePair

variable (F : ConservativePair)

/-- The fixed-point conclusion of `lem:graph`: for every nonempty reduced word, the fixed points
are finitely many and nondegenerate (`D_x w − I` is injective, equivalently invertible). -/
def FixNondegenerate : Prop :=
  ∀ w : List (Bool × Bool), w ≠ [] → IsReducedWord w →
    {x : Torus | F.wordLoc w x = x}.Finite ∧
    ∀ x, F.wordLoc w x = x →
      Function.Injective ((F.signedCM w.reverse).derT x - ContinuousLinearMap.id ℝ R2)

open Classical in
/-- **`lem:packreturn`** (L633). -/
theorem exists_card_nearReturn_le (hF : F.FixNondegenerate) (D : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ S : Finset Torus,
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') →
      (S.filter fun y => ∃ w : List (Bool × Bool), w ≠ [] ∧ IsReducedWord w ∧ w.length ≤ D ∧
        dist (F.wordLoc w y) y ≤ c * δ).card ≤ C := by
  classical
  have hword : ∀ w : List (Bool × Bool), ∃ δ₁ > 0, ∃ C : ℕ, (w ≠ [] → IsReducedWord w →
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∀ S : Finset Torus,
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') →
      (S.filter fun y => dist (F.wordLoc w y) y ≤ c * δ).card ≤ C) := by
    intro w
    by_cases hw : w ≠ [] ∧ IsReducedWord w
    · obtain ⟨hfin, hnd⟩ := hF w hw.1 hw.2
      obtain ⟨δ₁, hδ₁, C, hC⟩ :=
        (F.signedCM w.reverse).exists_card_nearReturn_word_le hfin hnd c hc
      exact ⟨δ₁, hδ₁, C, fun _ _ => hC⟩
    · exact ⟨1, one_pos, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose δw hδw Cw hCw using hword
  set T : Finset (List (Bool × Bool)) :=
    (List.finite_length_le (Bool × Bool) D).toFinset.filter fun w => w ≠ [] ∧ IsReducedWord w
  have hT : ∀ w, w ∈ T ↔ (w ≠ [] ∧ IsReducedWord w) ∧ w.length ≤ D := by
    intro w
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_comm]
  set δ₀ : ℝ := (insert 1 (T.image δw)).min' (Finset.insert_nonempty _ _)
  have hδ₀mem : δ₀ ∈ insert 1 (T.image δw) := Finset.min'_mem _ _
  have hδ₀pos : 0 < δ₀ := by
    rcases Finset.mem_insert.1 hδ₀mem with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h1
      rw [← hw]; exact hδw w
  have hδ₀le : ∀ w ∈ T, δ₀ ≤ δw w := fun w hw =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
  set Dm := Metric.diam (Set.univ : Set Torus)
  have hDm : ∀ y z : Torus, dist y z ≤ Dm := fun y z =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hDm0 : 0 ≤ Dm := Metric.diam_nonneg
  refine ⟨∑ w ∈ T, Cw w + (2 * ⌈Dm / δ₀⌉₊ + 1) ^ 2, fun δ hδ _ S hS => ?_⟩
  rcases lt_or_ge δ δ₀ with hlt | hge
  · -- small scales: sum over the finitely many words
    have hsub : (S.filter fun y => ∃ w : List (Bool × Bool), w ≠ [] ∧ IsReducedWord w ∧
        w.length ≤ D ∧ dist (F.wordLoc w y) y ≤ c * δ) ⊆
        T.biUnion fun w => S.filter fun y => dist (F.wordLoc w y) y ≤ c * δ := by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨w, hw0, hwr, hwD, hwd⟩ := hy.2
      rw [Finset.mem_biUnion]
      exact ⟨w, (hT w).2 ⟨⟨hw0, hwr⟩, hwD⟩, Finset.mem_filter.2 ⟨hy.1, hwd⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ T, (S.filter fun y => dist (F.wordLoc w y) y ≤ c * δ).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ w ∈ T, Cw w := Finset.sum_le_sum fun w hw => by
        have hw' := (hT w).1 hw
        exact hCw w hw'.1.1 hw'.1.2 δ hδ (hlt.trans_le (hδ₀le w hw)) S hS
      _ ≤ _ := Nat.le_add_right _ _
  · -- large scales: pack the whole torus
    have hsub : S ⊆ S.filter fun y => dist y 0 ≤ Dm / δ₀ * δ := by
      intro y hy
      refine Finset.mem_filter.2 ⟨hy, (hDm y 0).trans ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀pos]
      exact mul_le_mul_of_nonneg_left hge hDm0
    calc _ ≤ S.card := Finset.card_filter_le _ _
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (2 * ⌈Dm / δ₀⌉₊ + 1) ^ 2 := card_filter_dist_le_of_sep _ hδ S hS 0
      _ ≤ _ := Nat.le_add_left _ _

end ConservativePair

end TorusEoA

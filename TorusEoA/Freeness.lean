import TorusEoA.MarksSigned

/-!
# Freeness of typical points (`lem:graph`, last two paragraphs, L615–621)

* `countable_not_free` (L615–617): if every nonempty reduced word has finitely many fixed
  points, the nonfree points are countable. Two distinct reduced words with the same value at
  `x` give, after cancelling their common last-applied letters, a nonempty reduced return
  `v'⁻¹ u'` at `x`.
* `measure_singleton_eq_zero` (L618–621): without a finite joint orbit, stationary laws are
  atomless. The atoms of maximal mass form a nonempty finite set, mapped into itself by both
  inverse maps, hence by both maps.
* `ae_free`: consequently almost every point is free.
-/

open MeasureTheory

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- A finite joint orbit: a nonempty finite set mapped into itself by both torus maps. -/
def HasFiniteJointOrbit : Prop :=
  ∃ A : Finset Torus, A.Nonempty ∧ (∀ x ∈ A, F.1.torusMap x ∈ A) ∧ (∀ x ∈ A, F.2.torusMap x ∈ A)

/-! ### Inverse words -/

/-- The inverse of a signed word (head = last applied letter). -/
def wordInvF (w : List (Bool × Bool)) : List (Bool × Bool) := w.reverse.map letterInv

lemma letterInv_letterInv_F (a : Bool × Bool) : letterInv (letterInv a) = a := by
  rcases a with ⟨b, s⟩
  simp [letterInv]

lemma letterCM_letterInv_torusMap (a : Bool × Bool) (q : Torus) :
    (F.letterCM (letterInv a)).torusMap ((F.letterCM a).torusMap q) = q := by
  rcases a with ⟨b, s⟩
  cases s
  · exact (F.sel b).inv.inv_torusMap_torusMap q
  · exact (F.sel b).inv_torusMap_torusMap q

lemma letterCM_torusMap_injective (a : Bool × Bool) :
    Function.Injective (F.letterCM a).torusMap :=
  Function.LeftInverse.injective (F.letterCM_letterInv_torusMap a)

lemma wordLoc_wordInvF (w : List (Bool × Bool)) (y : Torus) :
    F.wordLoc (wordInvF w) (F.wordLoc w y) = y := by
  induction w generalizing y with
  | nil => simp [wordInvF, wordLoc_nil]
  | cons a w ih =>
    rw [wordInvF, List.reverse_cons, List.map_append, F.wordLoc_append, List.map_singleton,
      F.wordLoc_cons, F.wordLoc_cons, wordLoc_nil, F.letterCM_letterInv_torusMap]
    exact ih y

lemma isReducedWord_wordInvF {w : List (Bool × Bool)} (hw : IsReducedWord w) :
    IsReducedWord (wordInvF w) := by
  unfold IsReducedWord wordInvF at *
  rw [List.isChain_map, List.isChain_reverse]
  refine hw.imp fun a b hab => ?_
  intro h
  apply hab
  rw [h, letterInv_letterInv_F]

/-- **Cancellation** (L616–617): two distinct reduced words with the same value at `x` give a
nonempty reduced word fixing `x`. -/
theorem exists_reduced_return {x : Torus} :
    ∀ u v : List (Bool × Bool), IsReducedWord u → IsReducedWord v → u ≠ v →
      F.wordLoc u x = F.wordLoc v x → ∃ w, w ≠ [] ∧ IsReducedWord w ∧ F.wordLoc w x = x := by
  intro u
  induction u with
  | nil =>
    intro v _ hv hne h
    exact ⟨v, fun h' => hne h'.symm, hv, by rw [← h, wordLoc_nil]⟩
  | cons a u ih =>
    intro v hu hv hne h
    cases v with
    | nil => exact ⟨a :: u, List.cons_ne_nil _ _, hu, by rw [h, wordLoc_nil]⟩
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        rw [F.wordLoc_cons, F.wordLoc_cons] at h
        exact ih v hu.tail hv.tail (fun h' => hne (by rw [h'])) (F.letterCM_torusMap_injective a h)
      · refine ⟨wordInvF (b :: v) ++ a :: u, by simp, ?_, ?_⟩
        · refine List.IsChain.append (isReducedWord_wordInvF hv) hu ?_
          intro c hc d hd
          simp only [wordInvF, List.reverse_cons, List.map_append, List.map_singleton,
            List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
            Option.some.injEq] at hc
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          subst hc hd
          intro h'
          apply hab
          rw [h', letterInv_letterInv_F]
        · rw [F.wordLoc_append, h, F.wordLoc_wordInvF]

/-- **Nonfree points are countable** (L615–617), given finitely many fixed points for every
nonempty reduced word. -/
theorem countable_not_free
    (hfix : ∀ w, w ≠ [] → IsReducedWord w → {x : Torus | F.wordLoc w x = x}.Finite) :
    {x : Torus | ¬ F.IsFree x}.Countable := by
  have hsub : {x : Torus | ¬ F.IsFree x} ⊆
      ⋃ w : {w : List (Bool × Bool) // w ≠ [] ∧ IsReducedWord w},
        {x : Torus | F.wordLoc w.1 x = x} := by
    intro x hx
    simp only [IsFree, Set.mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨u, v, hu, hv, hne, h⟩ := hx
    obtain ⟨w, hw0, hw, hwx⟩ := F.exists_reduced_return u v hu hv hne h
    exact Set.mem_iUnion.2 ⟨⟨w, hw0, hw⟩, hwx⟩
  exact (Set.countable_iUnion fun w : {w : List (Bool × Bool) // w ≠ [] ∧ IsReducedWord w} =>
    (hfix w.1 w.2.1 w.2.2).countable).mono hsub

/-! ### Atoms of stationary laws -/

lemma torusMap_inv_torusMap (h : ConservativeMap) (q : Torus) :
    h.torusMap (h.inv.torusMap q) = q :=
  h.inv.inv_torusMap_torusMap q

lemma preimage_torusMap_singleton (h : ConservativeMap) (y : Torus) :
    h.torusMap ⁻¹' {y} = {h.inv.torusMap y} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro rfl; exact (h.inv_torusMap_torusMap z).symm
  · rintro rfl; exact torusMap_inv_torusMap h y

/-- Stationarity on singletons: `ν{y} = (ν{f⁻¹y} + ν{g⁻¹y})/2`. -/
lemma measure_singleton_stationary (ν : Measure Torus)
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) (y : Torus) :
    ν {y} = (2 : ENNReal)⁻¹ * (ν {F.1.inv.torusMap y} + ν {F.2.inv.torusMap y}) := by
  conv_lhs => rw [← hν]
  simp only [markovDual, smul_apply, add_apply, smul_eq_mul]
  rw [Measure.map_apply F.1.continuous_torusMap.measurable (measurableSet_singleton y),
    Measure.map_apply F.2.continuous_torusMap.measurable (measurableSet_singleton y),
    preimage_torusMap_singleton, preimage_torusMap_singleton]

/-- Only finitely many points carry mass at least `c > 0`. -/
lemma finite_setOf_le_measure_singleton (ν : Measure Torus) [IsProbabilityMeasure ν]
    {c : ENNReal} (hc : c ≠ 0) : {y : Torus | c ≤ ν {y}}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c⁻¹ < n := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hc)
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hsum : (n : ENNReal) * c ≤ ν (T : Set Torus) := by
    rw [← sum_measure_singleton]
    calc (n : ENNReal) * c = ∑ _y ∈ T, c := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, ν {y} := Finset.sum_le_sum fun y hy => hTsub hy
  have hle : (n : ENNReal) * c ≤ 1 := hsum.trans prob_le_one
  have : (n : ENNReal) ≤ c⁻¹ := ENNReal.le_inv_iff_mul_le.2 hle
  exact absurd hn (not_lt.2 this)

/-- If `a, b ≤ M < ∞` and `M = (a + b)/2`, then `a = M`. -/
lemma eq_of_half_add {a b M : ENNReal} (hM : M ≠ ⊤) (ha : a ≤ M) (hb : b ≤ M)
    (h : M = (2 : ENNReal)⁻¹ * (a + b)) : a = M := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h2 : a + b < M + M := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hM hb) hlt hb
  have h3 : M + M = 2 * M := (two_mul M).symm
  rw [h3] at h2
  have : 2 * M = a + b := by
    rw [h, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact absurd (this ▸ h2) (lt_irrefl _)

/-- A map sending a finite set injectively into itself also hits every point of it. -/
lemma exists_mem_eq_of_mapsTo_finset {A : Finset Torus} {φ : Torus → Torus}
    (hφ : Function.Injective φ) (hA : ∀ y ∈ A, φ y ∈ A) (y : Torus) (hy : y ∈ A) :
    ∃ z ∈ A, φ z = y := by
  classical
  have hsub : A.image φ ⊆ A := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact hA w hw
  have heq : A.image φ = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hφ])
  rw [← heq] at hy
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy
  exact ⟨z, hz, hzy⟩

lemma mapsTo_of_inv_mapsTo (h : ConservativeMap) {A : Finset Torus}
    (hA : ∀ y ∈ A, h.inv.torusMap y ∈ A) : ∀ y ∈ A, h.torusMap y ∈ A := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := exists_mem_eq_of_mapsTo_finset
    (Function.LeftInverse.injective (torusMap_inv_torusMap h)) hA y hy
  rw [← hzy, torusMap_inv_torusMap]
  exact hz

/-- **Stationary laws are atomless** (L618–621). -/
theorem measure_singleton_eq_zero (hno : ¬ F.HasFiniteJointOrbit) (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : IsStationary F.1.torusMap F.2.torusMap ν)
    (x : Torus) :
    ν {x} = 0 := by
  classical
  by_contra hx
  -- the atoms of mass at least `ν{x}`
  have hS := finite_setOf_le_measure_singleton ν hx
  obtain ⟨y₀, hy₀S, hy₀max⟩ := hS.toFinset.exists_max_image (fun y => ν {y})
    ⟨x, hS.mem_toFinset.2 (le_refl (ν {x}))⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy₀S
  set M := ν {y₀} with hMdef
  have hM0 : M ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ hy₀S) (zero_le))
  have hMtop : M ≠ ⊤ := measure_ne_top ν _
  have hmax : ∀ y, ν {y} ≤ M := by
    intro y
    by_cases hy : ν {x} ≤ ν {y}
    · exact hy₀max y (hS.mem_toFinset.2 hy)
    · exact (not_le.1 hy).le.trans hy₀S
  -- the atoms of maximal mass
  have hA := finite_setOf_le_measure_singleton ν hM0
  set A := hA.toFinset
  have hmemA : ∀ y, y ∈ A ↔ ν {y} = M := by
    intro y
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => le_antisymm (hmax y) h, fun h => h.ge⟩
  have hinv : ∀ y ∈ A, F.1.inv.torusMap y ∈ A ∧ F.2.inv.torusMap y ∈ A := by
    intro y hy
    have hst := F.measure_singleton_stationary ν hν y
    rw [(hmemA y).1 hy] at hst
    refine ⟨(hmemA _).2 (eq_of_half_add hMtop (hmax _) (hmax _) hst), (hmemA _).2 ?_⟩
    rw [add_comm] at hst
    exact eq_of_half_add hMtop (hmax _) (hmax _) hst
  refine hno ⟨A, ⟨y₀, (hmemA y₀).2 rfl⟩, ?_, ?_⟩
  · exact mapsTo_of_inv_mapsTo F.1 fun y hy => (hinv y hy).1
  · exact mapsTo_of_inv_mapsTo F.2 fun y hy => (hinv y hy).2

/-- Consequently almost every point is free. -/
theorem ae_free (hfix : ∀ w, w ≠ [] → IsReducedWord w → {x : Torus | F.wordLoc w x = x}.Finite)
    (hno : ¬ F.HasFiniteJointOrbit) (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    ∀ᵐ x ∂ν, F.IsFree x := by
  have : NullSingletonClass ν := ⟨fun x => F.measure_singleton_eq_zero hno ν hν x⟩
  exact ae_iff.2 ((F.countable_not_free hfix).measure_zero ν)

end ConservativePair

end TorusEoA

import TorusEoA.Reversible
import TorusEoA.FrameBound
import TorusEoA.StoppedWord
import TorusEoA.WalkPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The slow part of `prop:slow` (torus paper L914–975)

A reduced signed word `w` of length `n` is *slow* at `q` if every prefix of its path has
derivative norm at most `M` (L916). We show that, under a common lift `ρ`, the `𝐏_n`-probability
that a word is slow at `q`, averaged over the marginal of `ρ`, tends to one when
`M = exp(n^{2/3})`.

The proof follows the paper:
* `freeStretch_eq_log`: the cumulative stretch `S_j` of the free walk is the log-stretch of the
  derivative of the walk word (telescoping, L936).
* `walkDer_prodMap`: that derivative is the product of the letter derivatives along the orbit.
* `norm_walkDer_le`: the frame bound turns `max_{j ≤ l} |S_j| ≤ λ` into a bound on every
  prefix (L944–958).
* `mem_slowStop_of_good`: on `{max_{j≤5n} |S_j| ≤ λ, σ_n ≤ 5n}`, the stopped reduced word is slow
  (L960–968).
* `freeWalk_slowStop_le`: by symmetry of the stopped word (`freeWalk_stopsAt_eq`),
  `freeWalk{the walk stops within 5n at a slow word} ≤ 𝐏_n(slow)` (L966).
* `tendsto_integral_slow`: integrate, using `lem:rev` and escape (L969–975).
-/

open MeasureTheory Filter Topology

namespace TorusEoA

namespace ConservativeMap

lemma derT_congr {h h' : ConservativeMap} (e : h.toFun = h'.toFun) : h.derT = h'.derT := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rw [derT_tproj, derT_tproj, e]

lemma torusMap_congr {h h' : ConservativeMap} (e : h.toFun = h'.toFun) :
    h.torusMap = h'.torusMap := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rw [torusMap_tproj, torusMap_tproj, e]

/-- Chain rule on the torus. -/
lemma derT_comp (g f : ConservativeMap) (q : Torus) :
    (g.comp f).derT q = (g.derT (f.torusMap q)).comp (f.derT q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hg : DifferentiableAt ℝ g.toFun (f.toFun x) :=
      (g.contDiff_toFun.differentiable (by norm_num)) _
    have hf : DifferentiableAt ℝ f.toFun x := (f.contDiff_toFun.differentiable (by norm_num)) _
    rw [torusMap_tproj, derT_tproj, derT_tproj, derT_tproj]
    exact fderiv_comp x hg hf

lemma torusMap_comp (g f : ConservativeMap) :
    (g.comp f).torusMap = g.torusMap ∘ f.torusMap := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma derT_id (q : Torus) : ConservativeMap.id.derT q = ContinuousLinearMap.id ℝ R2 := by
  induction q using QuotientAddGroup.induction_on with
  | H x => exact fderiv_id

lemma torusMap_id : ConservativeMap.id.torusMap = _root_.id := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl


end ConservativeMap

/-! ### Reduced words -/

lemma length_stepReduce_le (w : List (Bool × Bool)) (a : Bool × Bool) :
    (stepReduce w a).length ≤ w.length + 1 := by
  rcases ConservativePair.stepReduce_eq_cons_or_eq_drop w a with h | h
  · rw [h]; simp
  · rw [h]; simp; omega

lemma isReduced_stepReduce {w : List (Bool × Bool)} (hw : StoppedWord.IsReduced w)
    (a : Bool × Bool) : StoppedWord.IsReduced (stepReduce w a) := by
  cases w with
  | nil => exact List.isChain_singleton a
  | cons b rest =>
    show StoppedWord.IsReduced (if a = invLetter b then rest else a :: b :: rest)
    split_ifs with h
    · exact hw.tail
    · refine List.isChain_cons_cons.2 ⟨fun hb => h ?_, hw⟩
      rw [hb]
      simp [invLetter]

lemma isReduced_redWord (ω : ℕ → Bool × Bool) : ∀ j, StoppedWord.IsReduced (redWord ω j)
  | 0 => List.IsChain.nil
  | j + 1 => isReduced_stepReduce (isReduced_redWord ω j) (ω j)

namespace ConservativePair

variable (F : ConservativePair)

open Classical in
/-- Reduced signed words of length `n` (head = last applied letter); `𝐏_n` is uniform on them. -/
noncomputable def reducedWords (n : ℕ) : Finset (List (Bool × Bool)) :=
  ((Finset.univ : Finset (Fin n → Bool × Bool)).image List.ofFn).filter StoppedWord.IsReduced

/-- A word is slow at `q` (L916): every prefix of its path has derivative norm at most `M`. -/
def SlowAt (w : List (Bool × Bool)) (q : Torus) (M : ℝ) : Prop :=
  ∀ k ≤ w.length, ‖(F.signedCM (w.drop k).reverse).derT q‖ ≤ M

lemma mem_reducedWords {n : ℕ} {w : List (Bool × Bool)} :
    w ∈ reducedWords n ↔ w.length = n ∧ StoppedWord.IsReduced w := by
  simp only [reducedWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨w.get, List.ofFn_get w⟩, h⟩

/-! ### The derivative along the free walk -/

/-- The letter derivatives along the free walk: `A_i = D h_{ω i}` at the base of `Z_i`. -/
noncomputable def walkDer (z : Bundle) (ω : ℕ → Bool × Bool) (i : ℕ) : R2 →L[ℝ] R2 :=
  (F.letterCM (ω i)).derT (F.freeOrbit z ω i).1

lemma signedCM_append_singleton_toFun (u : List (Bool × Bool)) (a : Bool × Bool) :
    (F.signedCM (u ++ [a])).toFun = ((F.letterCM a).comp (F.signedCM u)).toFun :=
  F.signedCM_append_toFun u [a]

lemma walkWord_zero (ω : ℕ → Bool × Bool) : walkWord ω 0 = [] := by
  simp [walkWord]

lemma freeOrbit_fst (z : Bundle) (ω : ℕ → Bool × Bool) :
    ∀ i, (F.freeOrbit z ω i).1 = (F.signedCM (walkWord ω i)).torusMap z.1
  | 0 => by
    rw [walkWord_zero]
    exact (congrFun ConservativeMap.torusMap_id z.1).symm
  | i + 1 => by
    rw [walkWord_succ, ConservativeMap.torusMap_congr (F.signedCM_append_singleton_toFun _ _),
      ConservativeMap.torusMap_comp, Function.comp_apply, ← freeOrbit_fst z ω i]
    rfl

/-- The derivative of the walk word is the product of the letter derivatives. -/
lemma walkDer_prodMap (z : Bundle) (ω : ℕ → Bool × Bool) :
    ∀ i, (F.signedCM (walkWord ω i)).derT z.1 = prodMap (F.walkDer z ω) i
  | 0 => by
    rw [walkWord_zero]
    exact ConservativeMap.derT_id z.1
  | i + 1 => by
    rw [walkWord_succ, ConservativeMap.derT_congr (F.signedCM_append_singleton_toFun _ _),
      ConservativeMap.derT_comp, walkDer_prodMap z ω i, ← F.freeOrbit_fst]
    rfl

lemma abs_det_walkDer (z : Bundle) (ω : ℕ → Bool × Bool) (i : ℕ) :
    |(F.walkDer z ω i).det| = 1 :=
  ConservativeMap.abs_det_derT _ _

lemma exists_norm_letter_derT_le : ∃ L : ℝ, 1 ≤ L ∧ ∀ a q, ‖(F.letterCM a).derT q‖ ≤ L := by
  have : ∀ a : Bool × Bool, ∃ K, ∀ q, ‖(F.letterCM a).derT q‖ ≤ K := fun a => by
    obtain ⟨K, hK⟩ := (isCompact_univ (X := Torus)).exists_bound_of_continuousOn
      (F.letterCM a).continuous_derT.continuousOn
    exact ⟨K, fun q => hK q (Set.mem_univ _)⟩
  choose K hK using this
  have hs : 0 ≤ ∑ a, |K a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ a, |K a|, by linarith, fun a q => (hK a q).trans ((le_abs_self _).trans ?_)⟩
  have := Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)
  linarith

/-- The direction of the free walk is the normalized image of the initial direction. -/
lemma freeOrbit_snd (z : Bundle) (ω : ℕ → Bool × Bool) :
    ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ((F.freeOrbit z ω i).2 : R2) = c • prodMap (F.walkDer z ω) i z.2
  | 0 => ⟨1, one_ne_zero, by simp [freeOrbit, prodMap]⟩
  | i + 1 => by
    obtain ⟨c, hc, h⟩ := freeOrbit_snd z ω i
    have hne : F.walkDer z ω i (F.freeOrbit z ω i).2 ≠ 0 :=
      (F.letterCM (ω i)).derT_apply_ne_zero _ (Dir.ne_zero _)
    refine ⟨‖F.walkDer z ω i (F.freeOrbit z ω i).2‖⁻¹ * c,
      mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) hc, ?_⟩
    change ‖F.walkDer z ω i (F.freeOrbit z ω i).2‖⁻¹ • F.walkDer z ω i (F.freeOrbit z ω i).2 =
      _ • (F.walkDer z ω i) (prodMap (F.walkDer z ω) i z.2)
    rw [mul_smul, ← map_smul (F.walkDer z ω i) c, ← h]

/-- **Telescoping** (L936): `S_j` is the log-stretch of the initial direction under the
derivative of the walk word. -/
lemma freeStretch_eq_stretch (z : Bundle) (ω : ℕ → Bool × Bool) :
    ∀ j, F.freeStretch j (z, ω) = stretch (prodMap (F.walkDer z ω) j) z.2
  | 0 => by
    have := euclNorm_pos (Dir.ne_zero z.2)
    simp [freeStretch, prodMap, stretch, div_self this.ne']
  | j + 1 => by
    rw [freeStretch_succ, freeStretch_eq_stretch z ω j]
    obtain ⟨c, hc, h⟩ := F.freeOrbit_snd z ω j
    have hd := Dir.ne_zero z.2
    have hP : prodMap (F.walkDer z ω) j z.2 ≠ 0 :=
      apply_ne_zero_of_abs_det _ (abs_det_prodMap _ (F.abs_det_walkDer z ω) j) hd
    have hAP : F.walkDer z ω j (prodMap (F.walkDer z ω) j z.2) ≠ 0 :=
      apply_ne_zero_of_abs_det _ (F.abs_det_walkDer z ω j) hP
    change _ = stretch ((F.walkDer z ω j).comp (prodMap (F.walkDer z ω) j)) z.2
    rw [stretch_comp _ _ _ hd hP hAP]
    congr 1
    change stretch (F.walkDer z ω j) (F.freeOrbit z ω j).2 = _
    rw [h, stretch_smul _ _ hc]

lemma euclNorm_normalize (z : Bundle) :
    euclNorm ((euclNorm (z.2 : R2))⁻¹ • (z.2 : R2)) = 1 := by
  have hpos := euclNorm_pos (Dir.ne_zero z.2)
  rw [euclNorm_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']

/-- `S_j = log |P_j v|` for the Euclidean-normalized initial direction `v`. -/
lemma freeStretch_eq_log (z : Bundle) (ω : ℕ → Bool × Bool) (j : ℕ) :
    F.freeStretch j (z, ω) = Real.log (euclNorm (prodMap (F.walkDer z ω) j
      ((euclNorm (z.2 : R2))⁻¹ • (z.2 : R2)))) := by
  have hpos := euclNorm_pos (Dir.ne_zero z.2)
  rw [F.freeStretch_eq_stretch, ← stretch_of_euclNorm_eq_one _ (euclNorm_normalize z),
    stretch_smul _ _ (inv_ne_zero hpos.ne')]

/-- **Frame bound along the walk** (L944–958). -/
lemma norm_walkDer_le {L : ℝ} (hL : 1 ≤ L) (hA : ∀ a q, ‖(F.letterCM a).derT q‖ ≤ L)
    (z : Bundle) (ω : ℕ → Bool × Bool) (l : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hS : ∀ j ≤ l, |F.freeStretch j (z, ω)| ≤ lam) :
    ∀ j ≤ l, ‖(F.signedCM (walkWord ω j)).derT z.1‖ ≤ 8 * (1 + l * L) * Real.exp (3 * lam) := by
  intro j hj
  have h := norm_prodMap_le_of_stretch (F.walkDer z ω) L hL (fun i => hA (ω i) _)
    (F.abs_det_walkDer z ω) _ (euclNorm_normalize z) l lam hlam
    (fun j hj => by rw [← F.freeStretch_eq_log]; exact hS j hj) j hj
  rw [F.walkDer_prodMap]
  refine h.trans ?_
  have hjl : (j : ℝ) ≤ l := by exact_mod_cast hj
  have hjL : (j : ℝ) * L ≤ l * L := mul_le_mul_of_nonneg_right hjl (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ### The stopped word is slow on the good event -/

open Classical in
/-- Sequences whose reduced walk stops (first reaches length `n`) within `m` steps at a word
slow at `q`. -/
def slowStop (n m : ℕ) (M : ℝ) (q : Torus) : Set (ℕ → Bool × Bool) :=
  {ω | ∃ u ∈ reducedWords n, F.SlowAt u q M ∧ ω ∈ StoppedWord.stopsAt n m u}

/-- On `{max_{j≤5n} |S_j| ≤ λ, σ_n ≤ 5n}` the stopped word is slow (L960–968). -/
lemma mem_slowStop_of_good {L : ℝ} (hL : 1 ≤ L) (hA : ∀ a q, ‖(F.letterCM a).derT q‖ ≤ L)
    (n : ℕ) (lam M : ℝ) (hlam : 0 ≤ lam)
    (hM : 8 * (1 + ((5 * n : ℕ) : ℝ) * L) * Real.exp (3 * lam) ≤ M)
    (z : Bundle) (ω : ℕ → Bool × Bool)
    (hS : ∀ j ≤ 5 * n, |F.freeStretch j (z, ω)| ≤ lam)
    (hesc : ∃ j ≤ 5 * n, n ≤ (redWord ω j).length) :
    ω ∈ F.slowStop n (5 * n) M z.1 := by
  classical
  have hex : ∃ j, n ≤ (redWord ω j).length := let ⟨j, _, hj⟩ := hesc; ⟨j, hj⟩
  have hj0spec : n ≤ (redWord ω (Nat.find hex)).length := Nat.find_spec hex
  have hj0min : ∀ i < Nat.find hex, (redWord ω i).length < n :=
    fun i hi => not_le.1 (Nat.find_min hex hi)
  have hj0le : Nat.find hex ≤ 5 * n := by
    obtain ⟨j, hj, hjn⟩ := hesc
    exact (Nat.find_min' hex hjn).trans hj
  have hlen : (redWord ω (Nat.find hex)).length = n := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0] at hj0spec ⊢
      simp only [redWord, List.length_nil] at hj0spec ⊢
      omega
    · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
      have h1 := hj0min k (by omega)
      have h2 := length_stepReduce_le (redWord ω k) (ω k)
      have h3 : redWord ω (Nat.find hex) = stepReduce (redWord ω k) (ω k) := by rw [hk]; rfl
      rw [h3] at hj0spec ⊢
      omega
  refine ⟨redWord ω (Nat.find hex),
    mem_reducedWords.2 ⟨hlen, isReduced_redWord ω _⟩, ?_, Nat.find hex, hj0le, rfl, hj0min⟩
  intro k _
  obtain ⟨i, hi, he⟩ := exists_redWord_eq_drop ω (Nat.find hex) k
  rw [← he, F.signedCM_redWord_derT]
  exact (F.norm_walkDer_le hL hA z ω (5 * n) lam hlam hS i (hi.trans hj0le)).trans hM

/-! ### Counting: the stopped word is uniform -/

lemma measurableSet_stopsAt (n m : ℕ) (u : List (Bool × Bool)) :
    MeasurableSet (StoppedWord.stopsAt n m u) := by
  rw [StoppedWord.stopsAt_eq]
  exact (Finset.measurable_restrict _) (Set.to_countable _).measurableSet

lemma stopsAt_disjoint {n m : ℕ} {u u' : List (Bool × Bool)} (hu : u.length = n)
    (hu' : u'.length = n) (hne : u ≠ u') :
    Disjoint (StoppedWord.stopsAt n m u) (StoppedWord.stopsAt n m u') := by
  rw [Set.disjoint_left]
  rintro ω ⟨j, -, hj, hjlt⟩ ⟨j', -, hj', hj'lt⟩
  rcases lt_trichotomy j j' with h | h | h
  · have := hj'lt j h
    rw [hj, hu] at this
    exact lt_irrefl _ this
  · subst h
    exact hne (hj.symm.trans hj')
  · have := hjlt j' h
    rw [hj', hu'] at this
    exact lt_irrefl _ this

open Classical in
lemma card_mul_freeWalk_slowStop_le (n m : ℕ) (M : ℝ) (q : Torus) :
    ((reducedWords n).card : ENNReal) * freeWalk (F.slowStop n m M q) ≤
      ((reducedWords n).filter fun w => F.SlowAt w q M).card := by
  set R := reducedWords n with hR
  set S := R.filter fun w => F.SlowAt w q M with hS
  have hdisj : ∀ T ⊆ R, Set.PairwiseDisjoint (↑T) fun u => StoppedWord.stopsAt n m u := by
    intro T hT u hu u' hu' hne
    exact stopsAt_disjoint (mem_reducedWords.1 (hT hu)).1 (mem_reducedWords.1 (hT hu')).1 hne
  have hE : F.slowStop n m M q = ⋃ u ∈ S, StoppedWord.stopsAt n m u := by
    ext ω
    simp only [slowStop, hS, hR, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      exists_prop, and_assoc]
  have hsum : ∀ T ⊆ R, freeWalk (⋃ u ∈ T, StoppedWord.stopsAt n m u) =
      ∑ u ∈ T, freeWalk (StoppedWord.stopsAt n m u) :=
    fun T hT => measure_biUnion_finset (hdisj T hT) fun u _ => measurableSet_stopsAt n m u
  have heq : ∀ u ∈ R, (R.card : ENNReal) * freeWalk (StoppedWord.stopsAt n m u) =
      ∑ u' ∈ R, freeWalk (StoppedWord.stopsAt n m u') := by
    intro u hu
    rw [Finset.sum_congr rfl fun u' hu' => (StoppedWord.freeWalk_stopsAt_eq n m u u'
      (mem_reducedWords.1 hu).2 (mem_reducedWords.1 hu').2 (mem_reducedWords.1 hu).1
      (mem_reducedWords.1 hu').1).symm, Finset.sum_const, nsmul_eq_mul]
  calc (R.card : ENNReal) * freeWalk (F.slowStop n m M q)
      = ∑ u ∈ S, (R.card : ENNReal) * freeWalk (StoppedWord.stopsAt n m u) := by
        rw [hE, hsum S (Finset.filter_subset _ _), Finset.mul_sum]
    _ = ∑ u ∈ S, freeWalk (⋃ u' ∈ R, StoppedWord.stopsAt n m u') := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [heq u (Finset.mem_of_mem_filter u hu), hsum R subset_rfl]
    _ = S.card * freeWalk (⋃ u' ∈ R, StoppedWord.stopsAt n m u') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S.card * 1 := by gcongr; exact prob_le_one
    _ = S.card := mul_one _

open Classical in
/-- **Uniformity** (L966): stopping within `m` at a slow word is at most as likely as a uniform
reduced word being slow. -/
lemma freeWalk_slowStop_le (n m : ℕ) (M : ℝ) (q : Torus) :
    freeWalk (F.slowStop n m M q) ≤ ENNReal.ofReal
      ((((reducedWords n).filter fun w => F.SlowAt w q M).card : ℝ) / (reducedWords n).card) := by
  rcases Nat.eq_zero_or_pos (reducedWords n).card with h0 | hpos
  · have : F.slowStop n m M q = ∅ := by
      ext ω
      simp only [slowStop, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, -⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hu
      simp at hu
    rw [this, measure_empty]
    exact zero_le
  · have h := F.card_mul_freeWalk_slowStop_le n m M q
    rw [← ENNReal.ofReal_toReal (measure_ne_top freeWalk _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_comm] at this

/-! ### Measurability and integration -/

lemma isClosed_slowAt (w : List (Bool × Bool)) (M : ℝ) :
    IsClosed {q : Torus | F.SlowAt w q M} := by
  simp only [SlowAt, Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (F.signedCM _).continuous_derT.norm continuous_const

open Classical in
lemma measurable_slowFrac (n : ℕ) (M : ℝ) :
    Measurable fun q : Torus => ((((reducedWords n).filter fun w => F.SlowAt w q M).card : ℝ) /
      (reducedWords n).card) := by
  have : (fun q : Torus => ((((reducedWords n).filter fun w => F.SlowAt w q M).card : ℝ))) =
      fun q => ∑ w ∈ reducedWords n, if F.SlowAt w q M then (1 : ℝ) else 0 := by
    funext q
    rw [Finset.card_filter]
    push_cast
    rfl
  refine Measurable.div_const ?_ _
  rw [this]
  exact Finset.measurable_sum _ fun w _ =>
    Measurable.ite (F.isClosed_slowAt w M).measurableSet measurable_const measurable_const

open Classical in
lemma measurableSet_slowStop (n m : ℕ) (M : ℝ) :
    MeasurableSet {p : Bundle × (ℕ → Bool × Bool) | p.2 ∈ F.slowStop n m M p.1.1} := by
  have : {p : Bundle × (ℕ → Bool × Bool) | p.2 ∈ F.slowStop n m M p.1.1} =
      ⋃ u ∈ reducedWords n, ((fun p : Bundle × (ℕ → Bool × Bool) => p.1.1) ⁻¹'
        {q | F.SlowAt u q M}) ∩ (Prod.snd ⁻¹' StoppedWord.stopsAt n m u) := by
    ext p
    simp only [slowStop, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      exists_prop]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun u _ =>
    (measurable_fst.fst (F.isClosed_slowAt u M).measurableSet).inter
      (measurable_snd (measurableSet_stopsAt n m u))

open Classical in
/-- Fubini: the probability of the event "the walk from `z` stops within `m` at a word slow at
the base of `z`" is at most the average `𝐏_n`-probability of slowness. -/
lemma prod_slowStop_le (ρ : Measure Bundle) [IsProbabilityMeasure ρ] (n m : ℕ) (M : ℝ) :
    (ρ.prod freeWalk) {p | p.2 ∈ F.slowStop n m M p.1.1} ≤
      ENNReal.ofReal (∫ q, ((((reducedWords n).filter fun w => F.SlowAt w q M).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst)) := by
  have hg := F.measurable_slowFrac n M
  have hg1 : ∀ q : Torus, ‖((((reducedWords n).filter fun w => F.SlowAt w q M).card : ℝ) /
      (reducedWords n).card)‖ ≤ 1 := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
  rw [Measure.prod_apply (F.measurableSet_slowStop n m M),
    ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hg1))
      (Eventually.of_forall fun q => by positivity),
    lintegral_map hg.ennreal_ofReal measurable_fst]
  exact lintegral_mono fun z => F.freeWalk_slowStop_le n m M z.1

/-! ### Assembly -/

open Classical in
/-- **`prop:slow`, slow part** (L914–975). Under a common lift, the `𝐏_n`-probability that a
word is slow, averaged over the marginal, tends to one. -/
theorem tendsto_integral_slow (ρ : MeasureTheory.Measure Bundle)
    [MeasureTheory.IsProbabilityMeasure ρ] (hρ : IsCommonLift F.1.bundleMap F.2.bundleMap ρ) :
    Filter.Tendsto (fun n : ℕ => ∫ q, ((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst)) Filter.atTop (nhds 1) := by
  obtain ⟨C, hC0, hC⟩ := F.freeStretch_max_ge_le ρ hρ
  obtain ⟨L, hL1, hL⟩ := F.exists_norm_letter_derT_le
  set t : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / 3) with ht
  set lam : ℕ → ℝ := fun n => t n ^ 2 / 6 with hlam
  set bad : ℕ → Set (Bundle × (ℕ → Bool × Bool)) := fun n =>
    {p | ∃ j ≤ 5 * n, lam n ≤ |F.freeStretch j p|} ∪
      (Set.univ ×ˢ {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n}) with hbad
  have ht2 : ∀ n : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) = t n ^ 2 := fun n => by
    simp only [ht]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have ht3 : ∀ n : ℕ, (n : ℝ) = t n ^ 3 := fun n => by
    simp only [ht]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have htlim : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  -- the bad event is unlikely
  have hbad_le : ∀ n, 1 ≤ n → (ρ.prod freeWalk) (bad n) ≤
      ENNReal.ofReal (180 * C / t n) + freeWalk {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n} := by
    intro n hn
    have htpos : 0 < t n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    refine (measure_union_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · refine (hC (5 * n) (lam n) (by simp only [hlam]; positivity)).trans (le_of_eq ?_)
      congr 1
      simp only [hlam]
      push_cast
      rw [ht3 n]
      field_simp
      ring
    · rw [Measure.prod_prod, measure_univ, one_mul]
  have hlim1 : Tendsto (fun n => ENNReal.ofReal (180 * C / t n) +
      freeWalk {ω | ∀ j ≤ 5 * n, (redWord ω j).length < n}) atTop (nhds 0) := by
    have h1 : Tendsto (fun n => 180 * C / t n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop htlim
    simpa using (ENNReal.tendsto_ofReal h1).add tendsto_freeWalk_not_escaped
  have hbad' : Tendsto (fun n => (ρ.prod freeWalk) (bad n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
      (Eventually.of_forall fun _ => zero_le) (eventually_atTop.2 ⟨1, hbad_le⟩)
  have hbadR : Tendsto (fun n => ((ρ.prod freeWalk) (bad n)).toReal) atTop (nhds 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbad'
    rw [ENNReal.toReal_zero] at this
    exact this
  -- the analytic estimate
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 8 * (1 + ((5 * n : ℕ) : ℝ) * L) * Real.exp (3 * lam n) ≤
      Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
    set D := Real.log (48 * L) with hD
    have hD0 : 0 ≤ D := Real.log_nonneg (by linarith)
    filter_upwards [eventually_ge_atTop 1, htlim.eventually_ge_atTop (8 + 2 * D)] with n hn htn
    refine ⟨hn, ?_⟩
    have htpos : 0 < t n := by linarith
    have hL0 : 0 < L := by linarith
    have hlog : Real.log (t n) ≤ t n - 1 := Real.log_le_sub_one_of_pos htpos
    have h48 : 8 * (1 + ((5 * n : ℕ) : ℝ) * L) ≤ 48 * L * t n ^ 3 := by
      rw [← ht3 n]
      push_cast
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : 1 ≤ (n : ℝ) * L := one_le_mul_of_one_le_of_one_le h1 hL1
      nlinarith
    have hXpos : 0 < 48 * L * t n ^ 3 := mul_pos (mul_pos (by norm_num) hL0) (pow_pos htpos 3)
    have hlogX : Real.log (48 * L * t n ^ 3) ≤ t n ^ 2 / 2 := by
      rw [Real.log_mul (mul_pos (by norm_num) hL0).ne' (pow_pos htpos 3).ne', Real.log_pow, ← hD]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left htn htpos.le, mul_nonneg hD0 htpos.le]
    have hX : 48 * L * t n ^ 3 ≤ Real.exp (t n ^ 2 / 2) :=
      calc 48 * L * t n ^ 3 = Real.exp (Real.log (48 * L * t n ^ 3)) :=
            (Real.exp_log hXpos).symm
        _ ≤ _ := Real.exp_le_exp.2 hlogX
    have h3 : 3 * lam n = t n ^ 2 / 2 := by simp only [hlam]; ring
    calc 8 * (1 + ((5 * n : ℕ) : ℝ) * L) * Real.exp (3 * lam n)
        ≤ Real.exp (t n ^ 2 / 2) * Real.exp (t n ^ 2 / 2) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_right (h48.trans hX) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [← Real.exp_add, ht2 n]
          ring_nf
  -- lower bound
  have hlow : ∀ᶠ n : ℕ in atTop, 1 - ((ρ.prod freeWalk) (bad n)).toReal ≤
      ∫ q, ((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst) := by
    filter_upwards [hev] with n hn
    obtain ⟨hn1, hM⟩ := hn
    set T := {p : Bundle × (ℕ → Bool × Bool) |
      p.2 ∈ F.slowStop n (5 * n) (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3))) p.1.1} with hT
    have hsub : (bad n)ᶜ ⊆ T := by
      rintro ⟨z, ω⟩ hp
      simp only [hbad, Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_univ, true_and, not_exists, not_and, not_le, not_forall] at hp
      obtain ⟨h1, h2⟩ := hp
      exact F.mem_slowStop_of_good hL1 hL n (lam n) _ (by simp only [hlam]; positivity) hM z ω
        (fun j hj => (h1 j hj).le) (let ⟨j, hj, h⟩ := h2; ⟨j, hj, not_lt.1 h⟩)
    have hTle := F.prod_slowStop_le ρ n (5 * n) (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))
    have hint0 : 0 ≤ ∫ q, ((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst) :=
      integral_nonneg fun q => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (∫ q, ((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst)) + (ρ.prod freeWalk) (bad n) := by
      calc (1 : ENNReal) = (ρ.prod freeWalk) Set.univ := measure_univ.symm
        _ = (ρ.prod freeWalk) (T ∪ Tᶜ) := by rw [Set.union_compl_self]
        _ ≤ (ρ.prod freeWalk) T + (ρ.prod freeWalk) Tᶜ := measure_union_le _ _
        _ ≤ _ := add_le_add hTle (measure_mono (Set.compl_subset_comm.1 hsub))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hint0] at h2
    linarith
  -- upper bound
  have hup : ∀ n : ℕ, ∫ q, ((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card) ∂(ρ.map Prod.fst) ≤ 1 := by
    intro n
    have hb : ∀ᵐ q ∂(ρ.map Prod.fst), ‖((((reducedWords n).filter fun w =>
        F.SlowAt w q (Real.exp ((n : ℝ) ^ ((2 : ℝ) / 3)))).card : ℝ) /
        (reducedWords n).card)‖ ≤ 1 := Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hb).trans ?_
    simp
  have hlim : Tendsto (fun n : ℕ => 1 - ((ρ.prod freeWalk) (bad n)).toReal) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbadR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow
    (Eventually.of_forall hup)

end ConservativePair

end TorusEoA

import TorusEoA.Select
import TorusEoA.ContractNet
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The probabilistic half of `prop:tree` (L700–733), partial

* `ConservativeMap.dist_torusMap_le_of_derT`, `FactorScheme.letterLipschitz`: the letters of
  the random pair (forward and inverse) are `L`-Lipschitz (from `FactorScheme.bound`).
* `ConservativePair.selectTest_round`: **rounding** (L700–711). `SelectTest` at `x` for words
  of length `≤ j` implies `SelectTest` at any `x'` with `dist x x' ≤ η`, with constants
  `(ρ + 2 L^j η, σ − 2 L^j η, τ − 2 L^j η)`. `selectTest_mono`: monotonicity in the constants.
* `FactorScheme.witness_subset_relaxed`, `FactorScheme.measure_witness_le`: **the union over
  net points and formal choices** (eq:tree before asymptotics). For `2 L^j 2^{-n} ≤ δ_j`, a
  witness at depth `j` gives the relaxed tests (`relaxedEvent`: `2u`, `δ − u`, `δ/5 − u`) at a
  level-`n` net point, for a letter and four reduced words of length `≤ j` (`treeTuples j`);
  hence probability `≤ 4^n · #treeTuples j · P` for any uniform bound `P` on the relaxed tests.
* `FactorScheme.summable_witnessEvent`, `tree_exponent`: **the summation of eq:tree**: bounds
  `exp(K (j + 2) − c r B^{⌊j/J⌋})` with `c > 0`, from some scale on, are summable over depths
  and scales.
* `FactorScheme.treeLossBound_ae_of_summable`, `FactorScheme.treeLossBound_ae_of_bound`:
  **Borel–Cantelli** and `treeLossBound_of_noSelect` give `TreeLossBound B J` almost surely
  at pairs satisfying `FixNondegenerate`.

## Not yet formalized

* Step 3: the bound `paramLaw (relaxedEvent …) ≤ C s^{-4} (u/a_s)^4` for a fixed net point and
  formal choice (two designated size-`s` factors at the `χ_h` images of the marked ancestors,
  `delete_pointwise_multi_of_far` and the point density of `lem:affine`).
* The bookkeeping from step 3 to the hypothesis of `treeLossBound_ae_of_bound`: the choice of
  `n`, `4^n ≤ C L^{2j} u^{-2}`, `#treeTuples j ≤ e^{Cj}`, and `2B − 4(κ+1) > 0`.
-/

open MeasureTheory Filter

namespace TorusEoA

/-! ### Lipschitz bounds for the letters of the random pair -/

/-- A conservative map with `‖D h‖ ≤ L` everywhere is `L`-Lipschitz on the torus. -/
theorem ConservativeMap.dist_torusMap_le_of_derT (h : ConservativeMap) {L : ℝ}
    (hb : ∀ q, ‖h.derT q‖ ≤ L) (a b : Torus) :
    dist (h.torusMap a) (h.torusMap b) ≤ L * dist a b := by
  induction a using QuotientAddGroup.induction_on with
  | H p =>
  induction b using QuotientAddGroup.induction_on with
  | H p' =>
  obtain ⟨n, hn⟩ := exists_rep_dist_eq p p'
  have hdiff : ∀ z ∈ (Set.univ : Set R2), DifferentiableAt ℝ h.toFun z := fun z _ =>
    (h.contDiff_toFun.differentiable (by norm_num)) z
  have hbd : ∀ z ∈ (Set.univ : Set R2), ‖fderiv ℝ h.toFun z‖ ≤ L := fun z _ => by
    rw [← ConservativeMap.derT_tproj]
    exact hb (tproj z)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (Set.mem_univ p)
    (Set.mem_univ (p' + lat n))
  have e1 : h.torusMap (tproj p') = tproj (h.toFun (p' + lat n)) := by
    rw [← ConservativeMap.torusMap_tproj, tproj_add_lat]
  rw [ConservativeMap.torusMap_tproj, e1]
  calc dist (tproj (h.toFun p)) (tproj (h.toFun (p' + lat n)))
      ≤ dist (h.toFun p) (h.toFun (p' + lat n)) := by
        rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
        exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ L * dist p (p' + lat n) := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev p]
        exact hmv
    _ = L * dist (tproj p) (tproj p') := by rw [hn]

namespace FactorScheme

variable (Sc : FactorScheme)

/-- **The four letters of the random pair are `L`-Lipschitz** (`lem:bounds`). -/
theorem letterLipschitz (ω : ParamSpace) : (Sc.pair ω).LetterLipschitz Sc.L := by
  rintro ⟨g, s⟩ y y'
  cases s
  · exact ConservativeMap.dist_torusMap_le_of_derT _ (fun q => (Sc.bound ω g q).2) y y'
  · exact ConservativeMap.dist_torusMap_le_of_derT _ (fun q => (Sc.bound ω g q).1) y y'

end FactorScheme

/-! ### Rounding to a net point -/

namespace ConservativePair

variable (F : ConservativePair)

lemma dist_pathPos_le {L : ℝ} (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) {j : ℕ}
    (w : List (Bool × Bool)) (hw : w.length ≤ j) (x x' : Torus) (s : ℕ) :
    dist (F.pathPos w x s) (F.pathPos w x' s) ≤ L ^ j * dist x x' := by
  unfold pathPos
  refine (F.sel_wordLoc_lip (by linarith) hL _ x x').trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by rw [List.length_drop]; omega))
    dist_nonneg

lemma dist_wordLoc_le' {L : ℝ} (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) {j : ℕ}
    (w : List (Bool × Bool)) (hw : w.length ≤ j) (x x' : Torus) :
    dist (F.wordLoc w x) (F.wordLoc w x') ≤ L ^ j * dist x x' := by
  refine (F.sel_wordLoc_lip (by linarith) hL _ x x').trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hw) dist_nonneg

lemma sitesFar_round {L : ℝ} (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) {j : ℕ}
    (h : Bool × Bool) (w c₁ c₂ : List (Bool × Bool)) (hw : w.length ≤ j)
    (hc₁ : c₁.length ≤ j) (hc₂ : c₂.length ≤ j) (a : ℕ) (skip : Option ℕ)
    (x x' : Torus) {η τ : ℝ} (hη : dist x x' ≤ η)
    (H : F.SitesFar h w x skip (F.pathPos c₁ x a) (F.pathPos c₂ x a) τ) :
    F.SitesFar h w x' skip (F.pathPos c₁ x' a) (F.pathPos c₂ x' a) (τ - 2 * L ^ j * η) := by
  intro k z hs hk
  have hLj : 0 ≤ L ^ j := pow_nonneg (by linarith) _
  have hm : L ^ j * dist x x' ≤ L ^ j * η := mul_le_mul_of_nonneg_left hη hLj
  -- the corresponding site at `x`
  have key : ∀ s, z = F.pathPos w x' s → F.IsSiteRel h w x k (F.pathPos w x s) →
      τ - 2 * L ^ j * η ≤ dist z (F.pathPos c₁ x' a) ∧
        τ - 2 * L ^ j * η ≤ dist z (F.pathPos c₂ x' a) := by
    intro s hz hs'
    obtain ⟨h1, h2⟩ := H k _ hs' hk
    have d0 := F.dist_pathPos_le hL1 hL w hw x x' s
    have d1 := F.dist_pathPos_le hL1 hL c₁ hc₁ x x' a
    have d2 := F.dist_pathPos_le hL1 hL c₂ hc₂ x x' a
    rw [hz]
    constructor
    · have := dist_triangle4 (F.pathPos w x s) (F.pathPos w x' s) (F.pathPos c₁ x' a)
        (F.pathPos c₁ x a)
      rw [dist_comm (F.pathPos c₁ x' a)] at this
      linarith
    · have := dist_triangle4 (F.pathPos w x s) (F.pathPos w x' s) (F.pathPos c₂ x' a)
        (F.pathPos c₂ x a)
      rw [dist_comm (F.pathPos c₂ x' a)] at this
      linarith
  rcases hs with ⟨hk', hz⟩ | ⟨hk', hz⟩
  · exact key k hz (Or.inl ⟨hk', rfl⟩)
  · exact key (k + 1) hz (Or.inr ⟨hk', rfl⟩)

/-- **Rounding** (L700–711): the tests of `lem:select` at `x`, for words of length `≤ j`, pass
at every `x'` with `dist x x' ≤ η`, with the collision radius enlarged and the separations
reduced by `2 L^j η`. -/
theorem selectTest_round {L : ℝ} (hL1 : 1 ≤ L) (hL : F.LetterLipschitz L) {j : ℕ}
    {x x' : Torus} {a : ℕ} {h : Bool × Bool} {c₁ e₁ c₂ e₂ : List (Bool × Bool)}
    (hc₁ : c₁.length ≤ j) (he₁ : e₁.length ≤ j) (hc₂ : c₂.length ≤ j) (he₂ : e₂.length ≤ j)
    {ρ σ τ η : ℝ} (hη : dist x x' ≤ η) (H : F.SelectTest x a h c₁ e₁ c₂ e₂ ρ σ τ) :
    F.SelectTest x' a h c₁ e₁ c₂ e₂ (ρ + 2 * L ^ j * η) (σ - 2 * L ^ j * η)
      (τ - 2 * L ^ j * η) := by
  obtain ⟨h1, h2, hcol1, hcol2, hsep, hf1, hf2, hf3, hf4⟩ := H
  have hLj : 0 ≤ L ^ j := pow_nonneg (by linarith) _
  have hm : L ^ j * dist x x' ≤ L ^ j * η := mul_le_mul_of_nonneg_left hη hLj
  refine ⟨h1, h2, ?_, ?_, ?_,
    F.sitesFar_round hL1 hL h c₁ c₁ c₂ hc₁ hc₁ hc₂ a _ x x' hη hf1,
    F.sitesFar_round hL1 hL h c₂ c₁ c₂ hc₂ hc₁ hc₂ a _ x x' hη hf2,
    F.sitesFar_round hL1 hL h e₁ c₁ c₂ he₁ hc₁ hc₂ a _ x x' hη hf3,
    F.sitesFar_round hL1 hL h e₂ c₁ c₂ he₂ hc₁ hc₂ a _ x x' hη hf4⟩
  · have d1 := F.dist_wordLoc_le' hL1 hL c₁ hc₁ x x'
    have d2 := F.dist_wordLoc_le' hL1 hL e₁ he₁ x x'
    have := dist_triangle4 (F.wordLoc c₁ x') (F.wordLoc c₁ x) (F.wordLoc e₁ x) (F.wordLoc e₁ x')
    rw [dist_comm] at d1
    linarith
  · have d1 := F.dist_wordLoc_le' hL1 hL c₂ hc₂ x x'
    have d2 := F.dist_wordLoc_le' hL1 hL e₂ he₂ x x'
    have := dist_triangle4 (F.wordLoc c₂ x') (F.wordLoc c₂ x) (F.wordLoc e₂ x) (F.wordLoc e₂ x')
    rw [dist_comm] at d1
    linarith
  · have d1 := F.dist_pathPos_le hL1 hL c₁ hc₁ x x' a
    have d2 := F.dist_pathPos_le hL1 hL c₂ hc₂ x x' a
    have := dist_triangle4 (F.pathPos c₁ x a) (F.pathPos c₁ x' a) (F.pathPos c₂ x' a)
      (F.pathPos c₂ x a)
    rw [dist_comm (F.pathPos c₂ x' a)] at this
    linarith

lemma sitesFar_mono {h : Bool × Bool} {w : List (Bool × Bool)} {x : Torus} {skip : Option ℕ}
    {y₁ y₂ : Torus} {τ τ' : ℝ} (hτ : τ' ≤ τ) (H : F.SitesFar h w x skip y₁ y₂ τ) :
    F.SitesFar h w x skip y₁ y₂ τ' :=
  fun k z hs hk => ⟨hτ.trans (H k z hs hk).1, hτ.trans (H k z hs hk).2⟩

/-- The tests are monotone in the constants. -/
lemma selectTest_mono {x : Torus} {a : ℕ} {h : Bool × Bool} {c₁ e₁ c₂ e₂ : List (Bool × Bool)}
    {ρ σ τ ρ' σ' τ' : ℝ} (hρ : ρ ≤ ρ') (hσ : σ' ≤ σ) (hτ : τ' ≤ τ)
    (H : F.SelectTest x a h c₁ e₁ c₂ e₂ ρ σ τ) : F.SelectTest x a h c₁ e₁ c₂ e₂ ρ' σ' τ' := by
  obtain ⟨h1, h2, hc1, hc2, hs, f1, f2, f3, f4⟩ := H
  exact ⟨h1, h2, hc1.trans hρ, hc2.trans hρ, hσ.trans_lt hs, F.sitesFar_mono hτ f1,
    F.sitesFar_mono hτ f2, F.sitesFar_mono hτ f3, F.sitesFar_mono hτ f4⟩

end ConservativePair

/-! ### Borel–Cantelli and the union over net points -/

namespace FactorScheme

open ConservativePair (treeDelta selA)

variable (Sc : FactorScheme)

/-- A witness of `lem:select` at scale `r` for some root and some depth. -/
def witnessEvent (B : ℝ) (J r : ℕ) : Set ParamSpace :=
  {ω | ∃ (x : Torus) (j : ℕ), 1 ≤ j ∧ (Sc.pair ω).SelectWitness B J r x j}

/-- **Borel–Cantelli** (L731–733). If the probabilities of a witness at scale `r` are summable,
then almost surely `TreeLossBound B J` holds whenever the pair satisfies `FixNondegenerate`
(`lem:select` through `treeLossBound_of_noSelect`, with `L` from `lem:bounds`). -/
theorem treeLossBound_ae_of_summable {B : ℝ} (hB : 1 < B) {J : ℕ} (hJ : 1 ≤ J)
    (hsum : ∑' r, paramLaw (Sc.witnessEvent B J r) ≠ ⊤) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).FixNondegenerate → (Sc.pair ω).TreeLossBound B J := by
  filter_upwards [ae_eventually_notMem hsum] with ω hω hF
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 hω
  exact (Sc.pair ω).treeLossBound_of_noSelect hF B hB J hJ Sc.L Sc.one_le_L
    (Sc.letterLipschitz ω) ⟨r₁, fun r hr x j hj hw => hr₁ r hr ⟨x, j, hj, hw⟩⟩

/-- The level-`n` net: centres of the size-`2^{-n}` factors (`exists_core_centre`). -/
noncomputable def treeNetPoint (n : ℕ) (k : Fin (2 ^ n) × Fin (2 ^ n)) : Torus :=
  tproj (FactorIndex.mk true n k).centre

open Classical in
/-- Reduced words of length `≤ j`. -/
noncomputable def treeWords (j : ℕ) : Finset (List (Bool × Bool)) :=
  (Finset.range (j + 1)).biUnion fun m => ConservativePair.reducedWords m

/-- The formal choices of the union bound: a letter and four words of length `≤ j`. -/
noncomputable def treeTuples (j : ℕ) :
    Finset ((Bool × Bool) × List (Bool × Bool) × List (Bool × Bool) × List (Bool × Bool) ×
      List (Bool × Bool)) :=
  Finset.univ ×ˢ (treeWords j ×ˢ treeWords j ×ˢ treeWords j ×ˢ treeWords j)

/-- **The relaxed tests at a net point** (L708–711) for a letter and four words: collision
radius `2u`, separations `δ − u` (ancestors) and `δ/5 − u` (sites), `δ = δ_a`, `u = δ_j`. -/
def relaxedEvent (B : ℝ) (J r j n : ℕ) (k : Fin (2 ^ n) × Fin (2 ^ n))
    (t : (Bool × Bool) × List (Bool × Bool) × List (Bool × Bool) × List (Bool × Bool) ×
      List (Bool × Bool)) : Set ParamSpace :=
  {ω | (Sc.pair ω).SelectTest (treeNetPoint n k) (selA J j) t.1 t.2.1 t.2.2.1 t.2.2.2.1
      t.2.2.2.2 (2 * treeDelta B J r j) (treeDelta B J r (selA J j) - treeDelta B J r j)
      (treeDelta B J r (selA J j) / 5 - treeDelta B J r j)}

/-- **Rounding to the net** (L700–711): if the net is fine enough
(`2 L^j 2^{-n} ≤ δ_j`), a witness at depth `j` at some root gives the relaxed tests at some
net point, for some letter and words of length `≤ j`. -/
theorem witness_subset_relaxed (B : ℝ) (J r j n : ℕ)
    (hn : 2 * Sc.L ^ j * (2 : ℝ)⁻¹ ^ n ≤ treeDelta B J r j) :
    {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x j} ⊆
      ⋃ k : Fin (2 ^ n) × Fin (2 ^ n), ⋃ t ∈ treeTuples j, Sc.relaxedEvent B J r j n k t := by
  classical
  rintro ω ⟨x, h, c₁, e₁, c₂, e₂, hsh, htest⟩
  obtain ⟨hr1, hr2, hr3, hr4, hl1, hl2, hl3, hl4, -, -⟩ := hsh
  obtain ⟨k, hk⟩ := exists_core_centre x true n
  have hround := (Sc.pair ω).selectTest_round Sc.one_le_L (Sc.letterLipschitz ω) hl1.le hl3
    hl2.le hl4 hk htest
  simp only [Set.mem_iUnion]
  have hw : ∀ w : List (Bool × Bool), IsReducedWord w → w.length ≤ j → w ∈ treeWords j := by
    intro w hw hl
    simp only [treeWords, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨w.length, by omega, ConservativePair.mem_reducedWords.2 ⟨rfl, hw⟩⟩
  refine ⟨k, (h, c₁, e₁, c₂, e₂), ?_, ?_⟩
  · simp only [treeTuples, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hw _ hr1 hl1.le, hw _ hr2 hl3, hw _ hr3 hl2.le, hw _ hr4 hl4⟩
  · have hsz : (FactorIndex.mk true n k).size = (2 : ℝ)⁻¹ ^ n := rfl
    rw [hsz] at hround
    exact (Sc.pair ω).selectTest_mono (by linarith) (by linarith) (by linarith) hround

/-- **The union bound at one scale and depth** (eq:tree, before the asymptotics): with a
uniform bound `P` on the probability of the relaxed tests for each net point and each formal
choice, a witness at depth `j` has probability at most `4^n · #tuples · P`. -/
theorem measure_witness_le (B : ℝ) (J r j n : ℕ)
    (hn : 2 * Sc.L ^ j * (2 : ℝ)⁻¹ ^ n ≤ treeDelta B J r j) (P : ENNReal)
    (hP : ∀ k, ∀ t ∈ treeTuples j, paramLaw (Sc.relaxedEvent B J r j n k t) ≤ P) :
    paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x j} ≤
      (4 : ENNReal) ^ n * (treeTuples j).card * P := by
  refine (measure_mono (Sc.witness_subset_relaxed B J r j n hn)).trans ?_
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k : Fin (2 ^ n) × Fin (2 ^ n), paramLaw (⋃ t ∈ treeTuples j,
        Sc.relaxedEvent B J r j n k t)
      ≤ ∑' _ : Fin (2 ^ n) × Fin (2 ^ n), ((treeTuples j).card * P) := by
        refine tsum_le_tsum fun k => (measure_biUnion_finset_le _ _).trans ?_
        calc _ ≤ ∑ _t ∈ treeTuples j, P := Finset.sum_le_sum fun t ht => hP k t ht
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (4 : ENNReal) ^ n * (treeTuples j).card * P := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
        congr 1
        push_cast
        rw [← mul_pow]; norm_num

/-- The witness event at scale `r` is the union over depths `j + 1`. -/
theorem measure_witnessEvent_le (B : ℝ) (J r : ℕ) :
    paramLaw (Sc.witnessEvent B J r) ≤
      ∑' j : ℕ, paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x (j + 1)} := by
  refine (measure_mono ?_).trans (measure_iUnion_le _)
  rintro ω ⟨x, j, hj, hw⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact Set.mem_iUnion.2 ⟨j, x, hw⟩

lemma tree_exponent (B c K : ℝ) (hB : 1 < B) (hc : 0 < c) (hK : 0 ≤ K) (J : ℕ) (hJ : 1 ≤ J)
    (r j : ℕ) (hr : (K + 1) * (J + 2) ≤ c * r * min (1 / 2) (B - 1)) :
    Real.exp (K * (j + 2) - c * r * B ^ (j / J)) ≤
      Real.exp (-(c * min (1 / 2) (B - 1))) ^ r * (1 / 2) ^ j := by
  set m := min (1 / 2 : ℝ) (B - 1)
  set q := j / J
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  have hm1 : m ≤ 1 / 2 := min_le_left _ _
  have hm2 : m ≤ B - 1 := min_le_right _ _
  have hjq : (j : ℝ) + 2 ≤ (J + 2) * (q + 1) := by
    have : j + 2 ≤ (J + 2) * (j / J + 1) := by
      have h1 := Nat.div_add_mod j J
      have h2 := Nat.mod_lt j (show 0 < J by omega)
      have e : (J + 2) * (j / J + 1) = J * (j / J) + J + 2 * (j / J) + 2 := by ring
      rw [e]; omega
    exact_mod_cast this
  have hBq : 1 + q * (B - 1) ≤ B ^ q := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ B - 1 by linarith) q
    rwa [show 1 + (B - 1) = B by ring] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hcr : 0 ≤ c * r := mul_nonneg hc.le hr0
  -- `c r B^q ≥ c r m + c r m (q + 1)`
  have h1 : c * r * m + c * r * m * (q + 1) ≤ c * r * B ^ q := by
    have : c * r * m * (q + 2) ≤ c * r * (1 + q * (B - 1)) := by
      have : m * (q + 2) ≤ 1 + q * (B - 1) := by nlinarith
      exact (mul_le_mul_of_nonneg_left this hcr).trans_eq' (by ring)
    nlinarith
  have h2 : (K + 1) * (J + 2) * (q + 1) ≤ c * r * m * (q + 1) :=
    mul_le_mul_of_nonneg_right hr (by linarith)
  have h3 : K * (j + 2) ≤ K * ((J + 2) * (q + 1)) := mul_le_mul_of_nonneg_left hjq hK
  have hexp : K * (j + 2) - c * r * B ^ q ≤ -(c * m) * r + -(j : ℝ) := by nlinarith
  calc Real.exp (K * (j + 2) - c * r * B ^ q) ≤ Real.exp (-(c * m) * r + -(j : ℝ)) :=
        Real.exp_le_exp.mpr hexp
    _ = Real.exp (-(c * m)) ^ r * Real.exp (-1) ^ j := by
        rw [Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := by
        gcongr
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.add_one_le_exp (1 : ℝ)
        norm_num at this ⊢; linarith

/-- **The summation of eq:tree** (L728–733): if, from some scale on, the probability of a
witness at depth `j + 1` is at most `exp(K (j + 2) − c r B^{⌊j/J⌋})` with `c > 0`, then the
probabilities of the witness events are summable in `r`. -/
theorem summable_witnessEvent {B : ℝ} (hB : 1 < B) {J : ℕ} (hJ : 1 ≤ J) {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (r₀ : ℕ)
    (H : ∀ r ≥ r₀, ∀ j : ℕ, paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x (j + 1)}
      ≤ ENNReal.ofReal (Real.exp (K * (j + 2) - c * r * B ^ (j / J)))) :
    ∑' r, paramLaw (Sc.witnessEvent B J r) ≠ ⊤ := by
  set m := min (1 / 2 : ℝ) (B - 1)
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K + 1) * (J + 2) / (c * m))
  set r₁ := max r₀ N
  set ρ : ENNReal := ENNReal.ofReal (Real.exp (-(c * m)))
  have hρ : ρ < 1 := by
    have : Real.exp (-(c * m)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 this
  have hbound : ∀ r, paramLaw (Sc.witnessEvent B J r) ≤
      (if r < r₁ then 1 else 0) + 2 * ρ ^ r := by
    intro r
    by_cases hr : r < r₁
    · simp only [hr, ↓reduceIte]; exact prob_le_one.trans (le_self_add)
    · simp only [hr, ↓reduceIte, zero_add]
      have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) (not_lt.1 hr)
      have hrN : (K + 1) * (J + 2) ≤ c * r * m := by
        have : (N : ℝ) ≤ r := by exact_mod_cast le_trans (le_max_right _ _) (not_lt.1 hr)
        rw [div_lt_iff₀ (mul_pos hc hm0)] at hN
        have h5 : (N : ℝ) * (c * m) ≤ r * (c * m) := mul_le_mul_of_nonneg_right this (mul_pos hc hm0).le
        nlinarith
      refine (Sc.measure_witnessEvent_le B J r).trans ?_
      calc ∑' j : ℕ, paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x (j + 1)}
          ≤ ∑' j : ℕ, ρ ^ r * (2⁻¹ : ENNReal) ^ j := by
            refine tsum_le_tsum fun j => (H r hr0 j).trans ?_
            refine (ENNReal.ofReal_le_ofReal (tree_exponent B c K hB hc hK J hJ r j hrN)).trans ?_
            rw [ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _), ENNReal.ofReal_pow
              (Real.exp_pos _).le, ENNReal.ofReal_pow (by norm_num)]
            gcongr
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
        _ = 2 * ρ ^ r := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
              inv_inv, mul_comm]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top (by norm_num)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne')⟩
  rw [tsum_eq_sum (s := Finset.range r₁) (fun r hr => by
    rw [Finset.mem_range] at hr; simp only [hr, ↓reduceIte])]
  exact ENNReal.sum_ne_top.2 fun r _ => by split_ifs <;> simp

/-- **Probabilistic half of `prop:tree`, given the per-scale summation bound.** -/
theorem treeLossBound_ae_of_bound {B : ℝ} (hB : 1 < B) {J : ℕ} (hJ : 1 ≤ J) {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (r₀ : ℕ)
    (H : ∀ r ≥ r₀, ∀ j : ℕ, paramLaw {ω | ∃ x : Torus, (Sc.pair ω).SelectWitness B J r x (j + 1)}
      ≤ ENNReal.ofReal (Real.exp (K * (j + 2) - c * r * B ^ (j / J)))) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).FixNondegenerate → (Sc.pair ω).TreeLossBound B J :=
  Sc.treeLossBound_ae_of_summable hB hJ (Sc.summable_witnessEvent hB hJ hc hK r₀ H)

end FactorScheme

end TorusEoA

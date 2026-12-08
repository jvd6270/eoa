import TorusEoA.TreeBound

/-!
# The per-test bound of `prop:tree` (L712–726)

For a fixed net point, letter `h` and four formal words, the relaxed tests of `lem:select`
(`relaxedEvent`, `TreeAE.lean`) have probability `≤ (4^l)² ((1/4) a_s⁻² (4u)²)²` for the
size `s = 2^{-l}`: sum over the two disks of the generator of `h` with `χ_h` of the marked
ancestors in their cores (`(4^l)²` choices), the margins of `lem:delete` from the relaxed site
separation, and `point_scheme_bound_comp`.

* `FactorScheme.pathPos_eq_vtx`: tree positions are vertices of the reversed signed word.
* `FactorScheme.site_of_step`: a use of `h`'s generator has positive endpoint `χ_h` of its
  `h`-relative site (`chiS_flip`).
* `FactorScheme.letterFarChi_of_far`, `FactorScheme.side_conditions`: site separation gives
  the `LetterFarChi` margins and the hypotheses of `point_scheme_bound_comp`.
* `FactorScheme.diskEvent`, `measurableSet_diskEvent`, `disk_pair_bound`: one pair of disks.
* `FactorScheme.relaxed_test_bound`: **the per-test bound** (union over disk pairs).

## Not yet formalized

The bookkeeping to the hypothesis `H` of `treeLossBound_ae_of_bound` (`TreeAE.lean`) and
`FactorScheme.treeLossBound_ae`: the choice of `l` (dyadic `s ∈ [δ/(400L), δ/(200L)]`) and `n`
(`2 L^j 2^{-n} ≤ u`), the size conditions for large `r`, `#treeTuples j ≤ e^{Cj}`, and the
exponent `2B − 4(κ+1) > 0`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

theorem pathPos_eq_vtx (ω : ParamSpace) (w : List (Bool × Bool)) (x : Torus) (k : ℕ) :
    (Sc.pair ω).pathPos w x k = Sc.vtx ω w.reverse x k := by
  simp only [ConservativePair.pathPos, ConservativePair.wordLoc, vtx, List.take_reverse]

/-- A use of the generator of `h` has positive endpoint `χ_h` of its `h`-relative site. -/
theorem site_of_step (ω : ParamSpace) (h : Bool × Bool) (w : List (Bool × Bool)) (x : Torus)
    (k : ℕ) (hk : k < w.reverse.length) (hg : (w.reverse[k]).1 = h.1) :
    ∃ z, (Sc.pair ω).IsSiteRel h w x k z ∧
      Sc.chiS ω w.reverse[k] (Sc.vtx ω w.reverse x k) = Sc.chiS ω h z := by
  obtain ⟨g, s'⟩ := h
  generalize ha : w.reverse[k] = b at hg
  obtain ⟨g', s''⟩ := b
  simp only at hg
  subst hg
  have hget : w.reverse[k]? = some (g', s'') := by rw [List.getElem?_eq_getElem hk, ha]
  by_cases hs : s'' = s'
  · subst hs
    refine ⟨(Sc.pair ω).pathPos w x k, Or.inl ⟨hget, rfl⟩, ?_⟩
    rw [Sc.pathPos_eq_vtx]
  · refine ⟨(Sc.pair ω).pathPos w x (k + 1), Or.inr ⟨?_, rfl⟩, ?_⟩
    · rw [hget]; congr 1; simp only [letterInv, Prod.mk.injEq, true_and]
      cases s'' <;> cases s' <;> simp_all
    · rw [Sc.pathPos_eq_vtx, Sc.vtx_succ ω _ x k hk, ha, Sc.chiS_flip ω g' s'']
      congr 2
      cases s'' <;> cases s' <;> simp_all

/-- **Site separation gives the margins** (L716–719). Let every chosen factor have the
generator of `h`, its centre within `size` of `χ_h(y₁)` or `χ_h(y₂)`, and
`5 s + 2 C a_s ≤ ρ / L`. If a site relative to `h` of step `k` on the tree word `w` is at
distance `≥ τ > ρ` from `y₁` and `y₂`, then step `k` of the signed path `w.reverse` satisfies
`LetterFarChi` for all chosen factors. -/
theorem letterFarChi_of_far (ω : ParamSpace) (S : Finset FactorIndex) (h : Bool × Bool)
    (hSg : ∀ f ∈ S, f.gen = h.1) (x : Torus) (w : List (Bool × Bool)) (m : FactorIndex → Bool)
    (y₁ y₂ : Torus) {τ ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ < τ)
    (hcent : ∀ f ∈ S, m f = false → dist (Sc.chiS ω h y₁) (tproj f.centre) ≤ f.size ∨
      dist (Sc.chiS ω h y₂) (tproj f.centre) ≤ f.size)
    (hsz : ∀ f ∈ S, 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ ρ / Sc.L)
    (k : ℕ) (hk : k < w.reverse.length)
    (hfar : ∀ z, (Sc.pair ω).IsSiteRel h w x k z → τ ≤ dist z y₁ ∧ τ ≤ dist z y₂) :
    Sc.LetterFarChi S ω w.reverse[k] m (Sc.vtx ω w.reverse x k) := by
  intro r hr hm
  obtain ⟨hfS, hfg⟩ := Sc.mem_S_of_mem_ord S _ _ (List.getElem_mem hr)
  set f := (Sc.ord S (w.reverse[k]).1)[r]
  have hg : (w.reverse[k]).1 = h.1 := by rw [← hfg]; exact hSg f hfS
  obtain ⟨z, hz, hchi⟩ := Sc.site_of_step ω h w x k hk hg
  rw [hchi]
  obtain ⟨hz1, hz2⟩ := hfar z hz
  have hsf := hsz f hfS
  have key : ∀ y, τ ≤ dist z y → dist (Sc.chiS ω h y) (tproj f.centre) ≤ f.size →
      4 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size < dist (Sc.chiS ω h z) (tproj f.centre) := by
    intro y hzy hyc
    have hp := Sc.dist_chiS_gt_of_private ω h.1 h.2 y z hρ (by rw [dist_comm]; linarith)
    have h3 := dist_triangle (Sc.chiS ω (h.1, h.2) y) (tproj f.centre) (Sc.chiS ω (h.1, h.2) z)
    rw [dist_comm (tproj f.centre)] at h3
    simp only [Prod.mk.eta] at hp h3
    linarith
  rcases hcent f hfS hm with hc | hc
  · exact key y₁ hz1 hc
  · exact key y₂ hz2 hc

/-! ### Measurability of the tests -/

theorem measurable_pathPos (w : List (Bool × Bool)) (x : Torus) (k : ℕ) :
    Measurable fun ω => (Sc.pair ω).pathPos w x k := by
  have : (fun ω => (Sc.pair ω).pathPos w x k) = fun ω => Sc.vtx ω w.reverse x k :=
    funext fun ω => Sc.pathPos_eq_vtx ω w x k
  rw [this]
  exact Sc.measurable_signedCM_torusMap _ x

theorem measurable_chiS_pathPos (h : Bool × Bool) (w : List (Bool × Bool)) (x : Torus) (k : ℕ) :
    Measurable fun ω => Sc.chiS ω h ((Sc.pair ω).pathPos w x k) := by
  obtain ⟨g, s⟩ := h
  cases s
  · exact Sc.measurable_pathPos w x k
  · have : (fun ω => Sc.chiS ω (g, true) ((Sc.pair ω).pathPos w x k)) =
        fun ω => ((Sc.pair ω).signedCM (w.reverse.take k ++ [(g, true)])).torusMap x := by
      funext ω
      rw [ConservativePair.torusMap_signedCM_append, ConservativePair.torusMap_signedCM_cons,
        ConservativePair.signedCM, torusMap_id_sd, Sc.pathPos_eq_vtx]
      rfl
    rw [this]
    exact Sc.measurable_signedCM_torusMap _ x

theorem measurable_sitesFar (h : Bool × Bool) (w : List (Bool × Bool)) (x : Torus)
    (skip : Option ℕ) {Y₁ Y₂ : ParamSpace → Torus} (h₁ : Measurable Y₁) (h₂ : Measurable Y₂)
    (τ : ℝ) : Measurable fun ω => (Sc.pair ω).SitesFar h w x skip (Y₁ ω) (Y₂ ω) τ := by
  have e : (fun ω => (Sc.pair ω).SitesFar h w x skip (Y₁ ω) (Y₂ ω) τ) = fun ω => ∀ k : ℕ,
      (w.reverse[k]? = some h → some k ≠ skip →
        τ ≤ dist ((Sc.pair ω).pathPos w x k) (Y₁ ω) ∧
        τ ≤ dist ((Sc.pair ω).pathPos w x k) (Y₂ ω)) ∧
      (w.reverse[k]? = some (letterInv h) → some k ≠ skip →
        τ ≤ dist ((Sc.pair ω).pathPos w x (k + 1)) (Y₁ ω) ∧
        τ ≤ dist ((Sc.pair ω).pathPos w x (k + 1)) (Y₂ ω)) := by
    funext ω
    apply propext
    constructor
    · intro H k
      exact ⟨fun hk hks => H k _ (Or.inl ⟨hk, rfl⟩) hks,
        fun hk hks => H k _ (Or.inr ⟨hk, rfl⟩) hks⟩
    · intro H k z hz hks
      rcases hz with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · exact (H k).1 hk hks
      · exact (H k).2 hk hks
  rw [e]
  refine Measurable.forall fun k => ?_
  refine (measurable_const.imp (measurable_const.imp ?_)).and
    (measurable_const.imp (measurable_const.imp ?_))
  · exact (Measurable.le' measurable_const ((Sc.measurable_pathPos w x k).dist h₁)).and
      (Measurable.le' measurable_const ((Sc.measurable_pathPos w x k).dist h₂))
  · exact (Measurable.le' measurable_const ((Sc.measurable_pathPos w x (k + 1)).dist h₁)).and
      (Measurable.le' measurable_const ((Sc.measurable_pathPos w x (k + 1)).dist h₂))

/-! ### The per-test bound -/

/-- The event of one disk pair `(k₁, k₂)` of level `l` for the generator of `h`: both
designated parameters in the cube, `χ_h` of both marked ancestors in the cores, and the
separation part of the tests. -/
def diskEvent (x : Torus) (a : ℕ) (h : Bool × Bool) (c₁ e₁ c₂ e₂ : List (Bool × Bool))
    (σ τ : ℝ) (l : ℕ) (k₁ k₂ : Fin (2 ^ l) × Fin (2 ^ l)) : Set ParamSpace :=
  {ω | ω (FactorIndex.mk h.1 l k₁) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
    ω (FactorIndex.mk h.1 l k₂) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
    dist (Sc.chiS ω h ((Sc.pair ω).pathPos c₁ x a)) (tproj (FactorIndex.mk h.1 l k₁).centre)
      ≤ (2 : ℝ)⁻¹ ^ l ∧
    dist (Sc.chiS ω h ((Sc.pair ω).pathPos c₂ x a)) (tproj (FactorIndex.mk h.1 l k₂).centre)
      ≤ (2 : ℝ)⁻¹ ^ l ∧
    σ < dist ((Sc.pair ω).pathPos c₁ x a) ((Sc.pair ω).pathPos c₂ x a) ∧
    (Sc.pair ω).SitesFar h c₁ x (some a) ((Sc.pair ω).pathPos c₁ x a)
      ((Sc.pair ω).pathPos c₂ x a) τ ∧
    (Sc.pair ω).SitesFar h c₂ x (some a) ((Sc.pair ω).pathPos c₁ x a)
      ((Sc.pair ω).pathPos c₂ x a) τ ∧
    (Sc.pair ω).SitesFar h e₁ x none ((Sc.pair ω).pathPos c₁ x a)
      ((Sc.pair ω).pathPos c₂ x a) τ ∧
    (Sc.pair ω).SitesFar h e₂ x none ((Sc.pair ω).pathPos c₁ x a)
      ((Sc.pair ω).pathPos c₂ x a) τ}

theorem measurableSet_diskEvent (x : Torus) (a : ℕ) (h : Bool × Bool)
    (c₁ e₁ c₂ e₂ : List (Bool × Bool)) (σ τ : ℝ) (l : ℕ) (k₁ k₂ : Fin (2 ^ l) × Fin (2 ^ l)) :
    MeasurableSet (Sc.diskEvent x a h c₁ e₁ c₂ e₂ σ τ l k₁ k₂) := by
  have hY₁ := Sc.measurable_pathPos c₁ x a
  have hY₂ := Sc.measurable_pathPos c₂ x a
  have hcube : ∀ i : FactorIndex, Measurable fun ω : ParamSpace =>
      ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) := fun i =>
    measurableSet_setOfPred.1 ((measurable_pi_apply i) measurableSet_Icc)
  have hc₁ := Measurable.le' ((Sc.measurable_chiS_pathPos h c₁ x a).dist
    (measurable_const (a := tproj (FactorIndex.mk h.1 l k₁).centre)))
    (measurable_const (a := (2 : ℝ)⁻¹ ^ l))
  have hc₂ := Measurable.le' ((Sc.measurable_chiS_pathPos h c₂ x a).dist
    (measurable_const (a := tproj (FactorIndex.mk h.1 l k₂).centre)))
    (measurable_const (a := (2 : ℝ)⁻¹ ^ l))
  refine measurableSet_setOfPred.2 ?_
  exact (hcube _).and ((hcube _).and (hc₁.and (hc₂.and
    ((Measurable.lt measurable_const (hY₁.dist hY₂)).and
    ((Sc.measurable_sitesFar h c₁ x _ hY₁ hY₂ τ).and
    ((Sc.measurable_sitesFar h c₂ x _ hY₁ hY₂ τ).and
    ((Sc.measurable_sitesFar h e₁ x _ hY₁ hY₂ τ).and
    (Sc.measurable_sitesFar h e₂ x _ hY₁ hY₂ τ))))))))

/-- The hypotheses of `point_scheme_bound_comp` for one marked ancestor, from the tests. -/
theorem side_conditions (ω : ParamSpace) (S : Finset FactorIndex) (i : S) (h : Bool × Bool)
    (hSg : ∀ f ∈ S, f.gen = h.1) (x : Torus) (a : ℕ) (cc ee : List (Bool × Bool))
    (hcc : cc.reverse[a]? = some h) (Y₁ Y₂ Yo : Torus) {τ ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ < τ)
    (hcube : ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1))
    (hcore : dist (Sc.chiS ω h ((Sc.pair ω).pathPos cc x a)) (tproj (i : FactorIndex).centre) ≤
      (i : FactorIndex).size)
    (hcent : ∀ f ∈ S, dist (Sc.chiS ω h Y₁) (tproj f.centre) ≤ f.size ∨
      dist (Sc.chiS ω h Y₂) (tproj f.centre) ≤ f.size)
    (hother : ∀ f ∈ S, f ≠ i → dist (Sc.chiS ω h Yo) (tproj f.centre) ≤ f.size)
    (hYo : τ ≤ dist ((Sc.pair ω).pathPos cc x a) Yo)
    (hsz : ∀ f ∈ S, 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ ρ / Sc.L)
    (hfc : (Sc.pair ω).SitesFar h cc x (some a) Y₁ Y₂ τ)
    (hfe : (Sc.pair ω).SitesFar h ee x none Y₁ Y₂ τ) :
    ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
    dist (Sc.chiS ω ((i : FactorIndex).gen, h.2)
      (((Sc.pair ω).signedCM (cc.reverse.take a)).torusMap x))
      (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
    (∀ k (hk : k < cc.reverse.length), k ≠ a → Sc.LetterFarChi S ω cc.reverse[k]
      (fun _ => false) (((Sc.pair ω).signedCM (cc.reverse.take k)).torusMap x)) ∧
    Sc.LetterFarChi S ω ((i : FactorIndex).gen, h.2) (fun f => decide (f = i))
      (((Sc.pair ω).signedCM (cc.reverse.take a)).torusMap x) ∧
    (∀ k (hk : k < ee.reverse.length), Sc.LetterFarChi S ω ee.reverse[k]
      (fun _ => false) (((Sc.pair ω).signedCM (ee.reverse.take k)).torusMap x)) := by
  have hgi : ((i : FactorIndex).gen, h.2) = h := by rw [hSg _ i.2]
  have ha : a < cc.reverse.length := by
    have := (List.getElem?_eq_some_iff.1 hcc).1; exact this
  have hca : cc.reverse[a] = h := (List.getElem?_eq_some_iff.1 hcc).2
  refine ⟨hcube, ?_, fun k hk hka => ?_, ?_, fun k hk => ?_⟩
  · rw [hgi]
    have := Sc.pathPos_eq_vtx ω cc x a
    rw [this] at hcore
    exact hcore
  · refine Sc.letterFarChi_of_far ω S h hSg x cc _ Y₁ Y₂ hρ hρτ (fun f hf _ => hcent f hf)
      hsz k hk fun z hz => hfc k z hz (by simpa using hka)
  · have := Sc.letterFarChi_of_far ω S h hSg x cc (fun f => decide (f = i)) Yo Yo hρ hρτ
      (fun f hf hm => Or.inl (hother f hf (by simpa using hm))) hsz a ha (fun z hz => ?_)
    · rw [hca] at this; rw [hgi]; exact this
    · rcases hz with ⟨-, rfl⟩ | ⟨hk, -⟩
      · exact ⟨hYo, hYo⟩
      · rw [hcc] at hk
        have e := congrArg Prod.snd (Option.some.inj hk)
        cases h2 : h.2 <;> simp [letterInv, h2] at e
  · exact Sc.letterFarChi_of_far ω S h hSg x ee _ Y₁ Y₂ hρ hρτ (fun f hf _ => hcent f hf)
      hsz k hk fun z hz => hfe k z hz (by simp)

/-- **One disk pair** (L716–719): on the disk event the two candidates must land within `2u`
of their frozen competitors, with probability `≤ ((1/4) a_s⁻² (4u)²)²`. -/
theorem disk_pair_bound :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (x : Torus) (a : ℕ) (h : Bool × Bool)
      (c₁ e₁ c₂ e₂ : List (Bool × Bool)) (l : ℕ) (k₁ k₂ : Fin (2 ^ l) × Fin (2 ^ l)),
      k₁ ≠ k₂ → c₁.reverse[a]? = some h → c₂.reverse[a]? = some h →
      ∀ {u δ : ℝ}, 0 < u → u < δ / 10 → 4 * u < 1 →
      (2 : ℝ)⁻¹ ^ l ≤ ρ₀ → Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l →
      ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ → ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ 1 →
      5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ δ / 10 / Sc.L →
      paramLaw (Sc.diskEvent x a h c₁ e₁ c₂ e₂ (δ - u) (δ / 5 - u) l k₁ k₂ ∩
        {ω | dist ((Sc.pair ω).wordLoc c₁ x) ((Sc.pair ω).wordLoc e₁ x) ≤ 2 * u ∧
          dist ((Sc.pair ω).wordLoc c₂ x) ((Sc.pair ω).wordLoc e₂ x) ≤ 2 * u}) ≤
        ((4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * (2 * u)) ^ 2)) ^ 2 := by
  obtain ⟨ρ₀, hρ₀, H⟩ := point_scheme_bound_comp
  refine ⟨ρ₀, hρ₀, fun Sc x a h c₁ e₁ c₂ e₂ l k₁ k₂ hk h₁ h₂ u δ hu huδ hu1 hs1 hs2 hs3 hs4 hs5
    => ?_⟩
  classical
  set i₁ := FactorIndex.mk h.1 l k₁
  set i₂ := FactorIndex.mk h.1 l k₂
  have hi : i₁ ≠ i₂ := fun e => hk (eq_of_heq (FactorIndex.mk.inj e).2.2)
  set S : Finset FactorIndex := {i₁, i₂}
  have hmem : ∀ f ∈ S, f = i₁ ∨ f = i₂ := fun f hf => by simpa [S] using hf
  have hSg : ∀ f ∈ S, f.gen = h.1 := fun f hf => by
    rcases hmem f hf with rfl | rfl <;> rfl
  set D := Sc.diskEvent x a h c₁ e₁ c₂ e₂ (δ - u) (δ / 5 - u) l k₁ k₂
  let w : S → List (Bool × Bool) := fun i => if (i : FactorIndex) = i₁ then c₁.reverse
    else c₂.reverse
  let e : S → List (Bool × Bool) := fun i => if (i : FactorIndex) = i₁ then e₁.reverse
    else e₂.reverse
  have hcw : ∀ i : S, (w i)[a]? = some h := fun i => by
    by_cases hi1 : (i : FactorIndex) = i₁ <;> simp only [w, hi1, ↓reduceIte] <;> assumption
  have ht : ∀ i : S, a < (w i).length := fun i => (List.getElem?_eq_some_iff.1 (hcw i)).1
  have hti : ∀ i : S, (w i)[a]'(ht i) = ((i : FactorIndex).gen, h.2) := fun i => by
    rw [hSg _ i.2]; exact (List.getElem?_eq_some_iff.1 (hcw i)).2
  have hδ : 0 < δ := by linarith
  have hS : ∀ f ∈ S, f.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ f.size < f.size ∧
      ampA Sc.ε Sc.κ f.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ f.size ≤ 1 := fun f hf => by
    rcases hmem f hf with rfl | rfl <;> exact ⟨hs1, hs2, hs3, hs4⟩
  have hsz : ∀ f ∈ S, 5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ δ / 10 / Sc.L :=
    fun f hf => by rcases hmem f hf with rfl | rfl <;> exact hs5
  have hA : ∀ ω ∈ D, ∀ i : S,
      ω i ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
      dist (Sc.chiS ω ((i : FactorIndex).gen, h.2)
        (((Sc.pair ω).signedCM ((w i).take a)).torusMap x))
        (tproj (i : FactorIndex).centre) ≤ (i : FactorIndex).size ∧
      (∀ k (hk : k < (w i).length), k ≠ a → Sc.LetterFarChi S ω (w i)[k] (fun _ => false)
        (((Sc.pair ω).signedCM ((w i).take k)).torusMap x)) ∧
      Sc.LetterFarChi S ω ((i : FactorIndex).gen, h.2) (fun f => decide (f = i))
        (((Sc.pair ω).signedCM ((w i).take a)).torusMap x) ∧
      (∀ k (hk : k < (e i).length), Sc.LetterFarChi S ω (e i)[k] (fun _ => false)
        (((Sc.pair ω).signedCM ((e i).take k)).torusMap x)) := by
    intro ω hω i
    obtain ⟨cb1, cb2, co1, co2, hsep, f1, f2, f3, f4⟩ := hω
    have hcent : ∀ f ∈ S, dist (Sc.chiS ω h ((Sc.pair ω).pathPos c₁ x a)) (tproj f.centre) ≤
        f.size ∨ dist (Sc.chiS ω h ((Sc.pair ω).pathPos c₂ x a)) (tproj f.centre) ≤ f.size :=
      fun f hf => by rcases hmem f hf with rfl | rfl
                     · exact Or.inl co1
                     · exact Or.inr co2
    have hρτ : δ / 10 < δ / 5 - u := by linarith
    have hsepτ : δ / 5 - u ≤ δ - u := by linarith
    rcases hmem _ i.2 with hi1 | hi2
    · have hw : w i = c₁.reverse := by simp only [w, hi1, ↓reduceIte]
      have he : e i = e₁.reverse := by simp only [e, hi1, ↓reduceIte]
      rw [hw, he]
      have hii : i = ⟨i₁, by simp [S]⟩ := Subtype.ext hi1
      subst hii
      exact Sc.side_conditions ω S _ h hSg x a c₁ e₁ h₁ _ _ ((Sc.pair ω).pathPos c₂ x a)
        (by positivity) hρτ cb1 co1 hcent
        (fun f hf hne => by
          rcases hmem f hf with rfl | rfl
          · exact absurd rfl hne
          · exact co2) (by linarith) hsz f1 f3
    · have hne1 : (i : FactorIndex) ≠ i₁ := by rw [hi2]; exact hi.symm
      have hw : w i = c₂.reverse := by simp only [w, hne1, ↓reduceIte]
      have he : e i = e₂.reverse := by simp only [e, hne1, ↓reduceIte]
      rw [hw, he]
      have hii : i = ⟨i₂, by simp [S]⟩ := Subtype.ext hi2
      subst hii
      exact Sc.side_conditions ω S _ h hSg x a c₂ e₂ h₂ _ _ ((Sc.pair ω).pathPos c₁ x a)
        (by positivity) hρτ cb2 co2 hcent
        (fun f hf hne => by
          rcases hmem f hf with rfl | rfl
          · exact co1
          · exact absurd rfl hne) (by rw [dist_comm]; linarith) hsz f2 f4
  have key := H Sc S hS (fun _ => x) w e (fun _ => a) (fun _ => h.2) ht hti D
    (Sc.measurableSet_diskEvent x a h c₁ e₁ c₂ e₂ _ _ l k₁ k₂) hA (fun _ => 2 * u)
    (fun _ => ⟨by linarith, by linarith⟩)
  refine (measure_mono ?_).trans (key.trans_eq ?_)
  · rintro ω ⟨hD, hc1, hc2⟩
    refine ⟨hD, fun i => ?_⟩
    by_cases hi1 : (i : FactorIndex) = i₁
    · simp only [w, e, hi1, ↓reduceIte]; exact hc1
    · simp only [w, e, hi1, ↓reduceIte]; exact hc2
  · have hsize : ∀ i : S, (i : FactorIndex).size = (2 : ℝ)⁻¹ ^ l := fun i => by
      rcases hmem _ i.2 with h' | h' <;> rw [h'] <;> rfl
    simp only [hsize]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hi]

/-- **The per-test bound** (L712–726). For a net point `x`, a letter `h` and four formal
words, the relaxed tests of `lem:select` (collision `2u`, separations `δ − u` and `δ/5 − u`)
have probability at most `(4^l)² ((1/4) a_s⁻² (4u)²)²` at the size `s = 2^{-l}`, provided
`u < δ/10`, `4u < 1` and the size conditions (`5 s + 2 C a_s ≤ δ/(10 L)`, `s, a_s ≤ ρ₀`,
`C a_s < s`, `d_s ≤ 1`). This is `C s⁻⁴ (u/a_s)⁴`. -/
theorem relaxed_test_bound :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) (x : Torus) (a : ℕ) (h : Bool × Bool)
      (c₁ e₁ c₂ e₂ : List (Bool × Bool)) (l : ℕ) {u δ : ℝ}, 0 < u → u < δ / 10 → 4 * u < 1 →
      (2 : ℝ)⁻¹ ^ l ≤ ρ₀ → Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) < (2 : ℝ)⁻¹ ^ l →
      ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ ρ₀ → ampD Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ 1 →
      5 * (2 : ℝ)⁻¹ ^ l + 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ≤ δ / 10 / Sc.L →
      paramLaw {ω | (Sc.pair ω).SelectTest x a h c₁ e₁ c₂ e₂ (2 * u) (δ - u) (δ / 5 - u)} ≤
        ((4 : ℝ≥0∞) ^ l) ^ 2 * ((4 : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ((ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹) *
          ENNReal.ofReal ((2 * (2 * u)) ^ 2)) ^ 2 := by
  obtain ⟨ρ₀, hρ₀, H⟩ := disk_pair_bound
  refine ⟨ρ₀, hρ₀, fun Sc x a h c₁ e₁ c₂ e₂ l u δ hu huδ hu1 hs1 hs2 hs3 hs4 hs5 => ?_⟩
  classical
  set X := (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) ^ 2)⁻¹) *
    ENNReal.ofReal ((2 * (2 * u)) ^ 2)
  by_cases hlet : c₁.reverse[a]? = some h ∧ c₂.reverse[a]? = some h
  swap
  · have : {ω | (Sc.pair ω).SelectTest x a h c₁ e₁ c₂ e₂ (2 * u) (δ - u) (δ / 5 - u)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro H'
      exact hlet ⟨H'.1, H'.2.1⟩
    rw [this, measure_empty]; exact zero_le
  set cube := Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)
  let Bset : (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) → Set ParamSpace :=
    fun p => ⋃ (_ : p.1 ≠ p.2), Sc.diskEvent x a h c₁ e₁ c₂ e₂ (δ - u) (δ / 5 - u) l p.1 p.2 ∩
      {ω | dist ((Sc.pair ω).wordLoc c₁ x) ((Sc.pair ω).wordLoc e₁ x) ≤ 2 * u ∧
        dist ((Sc.pair ω).wordLoc c₂ x) ((Sc.pair ω).wordLoc e₂ x) ≤ 2 * u}
  let N : Fin (2 ^ l) × Fin (2 ^ l) → Set ParamSpace :=
    fun k => {ω | ω (FactorIndex.mk h.1 l k) ∉ cube}
  have hs0 : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
  have hmot : 0 ≤ 2 * Sc.motionC * ampA Sc.ε Sc.κ ((2 : ℝ)⁻¹ ^ l) :=
    mul_nonneg (mul_nonneg (by norm_num) Sc.motionC_nonneg)
      (Sc.ampA_pos (FactorIndex.mk true l (0, 0))).le
  have hcover : {ω | (Sc.pair ω).SelectTest x a h c₁ e₁ c₂ e₂ (2 * u) (δ - u) (δ / 5 - u)} ⊆
      ⋃ p, (Bset p ∪ (N p.1 ∪ N p.2)) := by
    rintro ω ⟨t1, t2, col1, col2, sep, f1, f2, f3, f4⟩
    obtain ⟨k₁, hk₁⟩ := exists_core_centre (Sc.chiS ω h ((Sc.pair ω).pathPos c₁ x a)) h.1 l
    obtain ⟨k₂, hk₂⟩ := exists_core_centre (Sc.chiS ω h ((Sc.pair ω).pathPos c₂ x a)) h.1 l
    have hne : k₁ ≠ k₂ := by
      intro heq
      subst heq
      have hp := Sc.dist_chiS_gt_of_private ω h.1 h.2 ((Sc.pair ω).pathPos c₁ x a)
        ((Sc.pair ω).pathPos c₂ x a) (r := δ / 10) (by linarith) (by linarith)
      simp only [Prod.mk.eta] at hp
      have h3 := dist_triangle (Sc.chiS ω h ((Sc.pair ω).pathPos c₁ x a))
        (tproj (FactorIndex.mk h.1 l k₁).centre) (Sc.chiS ω h ((Sc.pair ω).pathPos c₂ x a))
      rw [dist_comm (tproj _)] at h3
      have hsz : (FactorIndex.mk h.1 l k₁).size = (2 : ℝ)⁻¹ ^ l := rfl
      rw [hsz] at hk₁ hk₂
      linarith
    refine Set.mem_iUnion.2 ⟨(k₁, k₂), ?_⟩
    by_cases hc1 : ω (FactorIndex.mk h.1 l k₁) ∈ cube
    · by_cases hc2 : ω (FactorIndex.mk h.1 l k₂) ∈ cube
      · exact Or.inl (Set.mem_iUnion.2 ⟨hne, ⟨hc1, hc2, hk₁, hk₂, sep, f1, f2, f3, f4⟩,
          col1, col2⟩)
      · exact Or.inr (Or.inr hc2)
    · exact Or.inr (Or.inl hc1)
  have hB : ∀ p, paramLaw (Bset p) ≤ X ^ 2 := by
    intro p
    by_cases hp : p.1 ≠ p.2
    · exact (measure_mono (Set.iUnion_subset fun _ => subset_rfl)).trans
        (H Sc x a h c₁ e₁ c₂ e₂ l p.1 p.2 hp hlet.1 hlet.2 hu huδ hu1 hs1 hs2 hs3 hs4 hs5)
    · have : Bset p = ∅ := Set.iUnion_eq_empty.2 fun h' => absurd h' hp
      rw [this, measure_empty]; exact zero_le
  have hN : ∀ k, paramLaw (N k) = 0 := fun k => paramLaw_not_cube _
  calc paramLaw {ω | (Sc.pair ω).SelectTest x a h c₁ e₁ c₂ e₂ (2 * u) (δ - u) (δ / 5 - u)}
      ≤ paramLaw (⋃ p, (Bset p ∪ (N p.1 ∪ N p.2))) := measure_mono hcover
    _ ≤ ∑' p, paramLaw (Bset p ∪ (N p.1 ∪ N p.2)) := measure_iUnion_le _
    _ ≤ ∑' _p : (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)), X ^ 2 := by
        refine tsum_le_tsum fun p => (measure_union_le _ _).trans ?_
        rw [measure_union_null (hN _) (hN _), add_zero]
        exact hB p
    _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        push_cast
        rw [← mul_pow, sq]; norm_num

end FactorScheme

end TorusEoA

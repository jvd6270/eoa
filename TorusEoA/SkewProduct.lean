import TorusEoA.Walk
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The skew product over the Bernoulli shift

Torus paper, L298: "Stationarity makes `ν ⊗ β` invariant under deletion of the first letter
and application of that letter to `x`."

* `coin` and `bernoulli = coin^ℕ` (the Bernoulli measure `β` on futures) are defined in
  `Walk.lean`.
* `ConservativePair.skew (x, ω) = (f_{ω 0} x, σ ω)` is the skew product.
* `ConservativePair.measurePreserving_skew`: for a stationary `ν`, the skew product preserves
  `ν ⊗ β` (L298).
* `KingmanStatement` is Kingman's subadditive ergodic theorem (Assumption E2), stated as a
  proposition and not proved here.

The proof splits `β` as `coin ⊗ β` via `ω ↦ (ω 0, σ ω)` (independence of the coordinates),
reassociates `ν ⊗ (coin ⊗ β)` to `(ν ⊗ coin) ⊗ β`, and uses that the push-forward of
`ν ⊗ coin` under `(x, b) ↦ f_b x` is `(f_* ν + g_* ν)/2 = ν`.
-/

open MeasureTheory ProbabilityTheory

namespace TorusEoA

/-- The shift `σ ω = (ω 1, ω 2, …)` on futures. -/
def skewShift (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (n + 1)

lemma measurable_skewShift : Measurable skewShift :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

/-- Splitting off the first letter: `ω ↦ (ω 0, σ ω)`. -/
def skewSplit (ω : ℕ → Bool) : Bool × (ℕ → Bool) := (ω 0, skewShift ω)

lemma measurable_skewSplit : Measurable skewSplit :=
  (measurable_pi_apply 0).prodMk measurable_skewShift

/-- The first letter and the remaining letters are independent under `β`, and the split
sends `β` to `coin ⊗ β`. -/
lemma map_skewSplit_bernoulli :
    bernoulli.map skewSplit = coin.prod bernoulli := by
  have hI : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) => ω i) bernoulli :=
    iIndepFun_infinitePi (X := fun _ ω => ω) (fun _ => measurable_id)
  have hST : Disjoint ({0} : Set ℕ) {n | n ≠ 0} := by
    rw [Set.disjoint_left]; intro a ha hb; exact hb ha
  have hInd := hI.indepFun_set {0} {n | n ≠ 0} hST (fun i => measurable_pi_apply i)
  have hφ : Measurable (fun (g : ({0} : Set ℕ) → Bool) => g ⟨0, rfl⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun (g : ({n | n ≠ 0} : Set ℕ) → Bool) =>
      fun n : ℕ => g ⟨n + 1, Nat.succ_ne_zero n⟩) :=
    Measurable.of_eval fun n => measurable_pi_apply _
  have h2 := hInd.comp hφ hψ
  have h3 : IndepFun (fun ω : ℕ → Bool => ω 0) skewShift bernoulli := h2
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_skewShift.aemeasurable] at h3
  have h0 : bernoulli.map (fun ω : ℕ → Bool => ω 0) = coin :=
    Measure.infinitePi_map_eval _ 0
  have h1 : bernoulli.map skewShift = bernoulli :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => coin)
      (f := Nat.succ) Nat.succ_injective
  rw [h0, h1] at h3
  exact h3

namespace ConservativePair
variable (F : ConservativePair)

/-- The skew product: apply the first letter to the base point and delete it (L298). -/
noncomputable def skew (p : Torus × (ℕ → Bool)) : Torus × (ℕ → Bool) :=
  ((F.sel (p.2 0)).torusMap p.1, fun n => p.2 (n + 1))

/-- The action map `(x, b) ↦ f_b x`. -/
def skewAct (q : Torus × Bool) : Torus := (F.sel q.2).torusMap q.1

lemma measurable_skewAct : Measurable F.skewAct :=
  measurable_from_prod_countable_left fun b =>
    (F.sel b).continuous_torusMap.measurable

theorem measurable_skew : Measurable F.skew :=
  (F.measurable_skewAct.comp (measurable_fst.prodMk
    ((measurable_pi_apply 0).comp measurable_snd))).prodMk
    (measurable_skewShift.comp measurable_snd)

/-- Stationarity: `ν ⊗ coin` pushes forward to `ν` under `(x, b) ↦ f_b x`. -/
lemma map_skewAct (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    (ν.prod coin).map F.skewAct = ν := by
  have hsel : ∀ b, (ν.prod (Measure.dirac b)).map F.skewAct = ν.map (F.sel b).torusMap := by
    intro b
    rw [Measure.prod_dirac, Measure.map_map F.measurable_skewAct measurable_prodMk_right]
    rfl
  rw [coin, Measure.prod_smul_right, Measure.prod_add,
    Measure.map_smul _ F.measurable_skewAct.aemeasurable,
    Measure.map_add _ _ F.measurable_skewAct, hsel, hsel]
  exact hν

/-- **L298.** For a stationary law `ν` of the torus maps, `ν ⊗ β` is invariant under the
skew product. -/
theorem measurePreserving_skew (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) :
    MeasureTheory.MeasurePreserving F.skew (ν.prod bernoulli) (ν.prod bernoulli) := by
  -- Step 1: split the future.
  have h1 : MeasurePreserving (Prod.map id skewSplit) (ν.prod bernoulli)
      (ν.prod (coin.prod bernoulli)) := by
    refine ⟨measurable_id.prodMap measurable_skewSplit, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id measurable_skewSplit, Measure.map_id,
      map_skewSplit_bernoulli]
  -- Step 2: reassociate.
  have h2 := (measurePreserving_prodAssoc ν coin bernoulli).symm
  -- Step 3: apply the first letter.
  have h3 : MeasurePreserving (Prod.map F.skewAct id) ((ν.prod coin).prod bernoulli)
      (ν.prod bernoulli) := by
    refine ⟨F.measurable_skewAct.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ F.measurable_skewAct measurable_id, Measure.map_id,
      F.map_skewAct ν hν]
  exact (h3.comp h2).comp h1

end ConservativePair

/-- **Kingman's subadditive ergodic theorem, linearly bounded case** (formerly assumption E2).
Stated as a proposition here; it is proved as `TorusEoA.kingman` (`KingmanFinal.lean`), from
Birkhoff's pointwise ergodic theorem (`Birkhoff.lean`) via `kingman_of_birkhoff` (`Kingman.lean`). -/
def KingmanStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (T : Ω → Ω),
    MeasureTheory.MeasurePreserving T μ μ →
    ∀ (g : ℕ → Ω → ℝ) (C : ℝ), (∀ n, Measurable (g n)) → (∀ n ω, |g n ω| ≤ C * n) →
    (∀ m n ω, g (m + n) ω ≤ g m ω + g n (T^[m] ω)) →
    ∀ᵐ ω ∂μ, ∃ L, Filter.Tendsto (fun n : ℕ => g n ω / n) Filter.atTop (nhds L)

end TorusEoA

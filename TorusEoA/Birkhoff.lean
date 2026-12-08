import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TorusEoA.BirkhoffStatement

/-!
# Birkhoff's pointwise ergodic theorem for bounded functions

We prove `BirkhoffBoundedStatement` from Mathlib's maximal ergodic theorem
(`setIntegral_birkhoffSumSup_nonneg`, `Mathlib/Dynamics/BirkhoffSum/Maximal.lean`).

Write `A n = birkhoffAverage ℝ T f n`, `S = limsup A`, `I = liminf A`. Both are measurable and
`T`-invariant (since `A n ∘ T - A n → 0`). For rationals `a < b` the set
`E = {I < a} ∩ {b < S}` is measurable and `T`-invariant; the maximal ergodic theorem applied to
`1_E (f - b)` and `1_E (a - f)` gives `b μ(E) ≤ ∫_E f ≤ a μ(E)`, so `μ(E) = 0`. Hence `I = S`
almost everywhere, and boundedness gives convergence.
-/

open MeasureTheory Filter Topology

namespace TorusEoA
namespace Birkhoff

section Limsup

/-- Boundedness facts for a sequence bounded in absolute value. -/
lemma bdd_le_of_abs {u : ℕ → ℝ} {C : ℝ} (hu : ∀ n, |u n| ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  isBoundedUnder_of ⟨C, fun n => (le_abs_self _).trans (hu n)⟩

lemma bdd_ge_of_abs {u : ℕ → ℝ} {C : ℝ} (hu : ∀ n, |u n| ≤ C) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (hu n)).1⟩

/-- Adding a sequence tending to `0` does not increase `limsup` nor decrease `liminf`. -/
lemma limsup_add_le_liminf_le {u w : ℕ → ℝ} {C D : ℝ} (hu : ∀ n, |u n| ≤ C)
    (hw : ∀ n, |w n| ≤ D) (h : Tendsto w atTop (𝓝 0)) :
    limsup (u + w) atTop ≤ limsup u atTop ∧ liminf u atTop ≤ liminf (u + w) atTop := by
  have hu1 := bdd_le_of_abs hu
  have hu2 := bdd_ge_of_abs hu
  have hw1 := bdd_le_of_abs hw
  have hw2 := bdd_ge_of_abs hw
  constructor
  · have := limsup_add_le hu2 hu1 hw2.isCoboundedUnder_le hw1
    rwa [h.limsup_eq, add_zero] at this
  · have := le_liminf_add hu2 hu1 hw2 hw1.isCoboundedUnder_ge
    rwa [h.liminf_eq, add_zero] at this

/-- Two bounded sequences whose difference tends to `0` have the same `limsup` and `liminf`. -/
lemma limsup_liminf_eq_of_tendsto_sub {u v : ℕ → ℝ} {C : ℝ} (hu : ∀ n, |u n| ≤ C)
    (hv : ∀ n, |v n| ≤ C) (h : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    limsup v atTop = limsup u atTop ∧ liminf v atTop = liminf u atTop := by
  have hw : ∀ n, |v n - u n| ≤ C + C := fun n =>
    (abs_sub _ _).trans (add_le_add (hv n) (hu n))
  have hw' : ∀ n, |u n - v n| ≤ C + C := fun n => by rw [abs_sub_comm]; exact hw n
  have h' : Tendsto (fun n => u n - v n) atTop (𝓝 0) := by
    have := h.neg
    rw [neg_zero] at this
    exact this.congr fun n => by ring
  have e1 : u + (fun n => v n - u n) = v := by ext n; simp
  have e2 : v + (fun n => u n - v n) = u := by ext n; simp
  obtain ⟨h1, h2⟩ := limsup_add_le_liminf_le hu hw h
  obtain ⟨h3, h4⟩ := limsup_add_le_liminf_le hv hw' h'
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  exact ⟨le_antisymm h1 h3, le_antisymm h4 h2⟩

end Limsup

section Invariant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

omit [MeasurableSpace Ω] in
lemma iterate_mem_iff {E : Set Ω} (hinv : ∀ x, T x ∈ E ↔ x ∈ E) (k : ℕ) (x : Ω) :
    T^[k] x ∈ E ↔ x ∈ E := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hinv]

omit [MeasurableSpace Ω] in
/-- Birkhoff sums of `1_E h` for an invariant set `E`. -/
lemma birkhoffSum_indicator {E : Set Ω} (hinv : ∀ x, T x ∈ E ↔ x ∈ E) (h : Ω → ℝ) (n : ℕ)
    (x : Ω) : birkhoffSum T (E.indicator h) n x = E.indicator (birkhoffSum T h n) x := by
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    unfold birkhoffSum
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Set.indicator_of_mem ((iterate_mem_iff hinv k x).2 hx) h
  · rw [Set.indicator_of_notMem hx]
    unfold birkhoffSum
    refine Finset.sum_eq_zero fun k _ => ?_
    exact Set.indicator_of_notMem (fun h' => hx ((iterate_mem_iff hinv k x).1 h')) h

/-- **Maximal ergodic theorem on an invariant set**: if `E` is measurable and `T`-invariant, and
at every point of `E` some Birkhoff sum of `h` is positive, then `∫_E h ≥ 0`. -/
lemma setIntegral_nonneg_of_invariant (hT : MeasurePreserving T μ μ) {E : Set Ω}
    (hE : MeasurableSet E) (hinv : ∀ x, T x ∈ E ↔ x ∈ E) {h : Ω → ℝ} (hh : Integrable h μ)
    (hpos : ∀ x ∈ E, ∃ n, 0 < birkhoffSum T h n x) : 0 ≤ ∫ x in E, h x ∂μ := by
  have key := setIntegral_birkhoffSumSup_nonneg μ hT (hh.indicator hE)
  have hset : {x | 0 < birkhoffSumSup T (E.indicator h) x} = E := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_contra hxE
      have h0 : birkhoffSumSup T (E.indicator h) x = 0 := by
        simp [birkhoffSumSup, birkhoffSum_indicator hinv, hxE]
      rw [h0] at hx
      exact lt_irrefl _ hx
    · intro hxE
      obtain ⟨n, hn⟩ := hpos x hxE
      refine lt_of_lt_of_le ?_
        (le_iSup (fun n => ((birkhoffSum T (E.indicator h) n x : ℝ) : EReal)) n)
      rw [birkhoffSum_indicator hinv, Set.indicator_of_mem hxE]
      exact_mod_cast hn
  rwa [hset, setIntegral_indicator hE, Set.inter_self] at key

end Invariant

section Averages

variable {Ω : Type*} {T : Ω → Ω}

lemma abs_birkhoffAverage_le {f : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) (n : ℕ) (x : Ω) :
    |birkhoffAverage ℝ T f n x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hC0]
  · have hsum : |birkhoffSum T f n x| ≤ n * C := by
      unfold birkhoffSum
      calc |∑ k ∈ Finset.range n, f (T^[k] x)|
          ≤ ∑ k ∈ Finset.range n, |f (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range n, C := Finset.sum_le_sum fun k _ => hC _
        _ = n * C := by simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast,
      inv_mul_le_iff₀ hn']
    exact hsum

lemma birkhoffSum_sub_const_pos {f : Ω → ℝ} {b : ℝ} {n : ℕ} {x : Ω} (hn : 1 ≤ n)
    (h : b < birkhoffAverage ℝ T f n x) : 0 < birkhoffSum T (fun y => f y - b) n x := by
  have e : birkhoffSum T (fun y => f y - b) n x = birkhoffSum T f n x - n * b := by
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn'] at h
  rw [e]
  linarith

lemma birkhoffSum_const_sub_pos {f : Ω → ℝ} {a : ℝ} {n : ℕ} {x : Ω} (hn : 1 ≤ n)
    (h : birkhoffAverage ℝ T f n x < a) : 0 < birkhoffSum T (fun y => a - f y) n x := by
  have e : birkhoffSum T (fun y => a - f y) n x = n * a - birkhoffSum T f n x := by
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [birkhoffAverage, smul_eq_mul, inv_mul_lt_iff₀ hn'] at h
  rw [e]
  linarith

end Averages

end Birkhoff

open Birkhoff in
/-- **Birkhoff's pointwise ergodic theorem** for bounded measurable functions. -/
theorem birkhoffBounded : BirkhoffBoundedStatement := by
  intro Ω _ μ _ T hT f C hf hC
  set A : ℕ → Ω → ℝ := fun n x => birkhoffAverage ℝ T f n x with hA
  have hAb : ∀ x n, |A n x| ≤ C := fun x n => abs_birkhoffAverage_le hC n x
  have hA_meas : ∀ n, Measurable (A n) := fun n => measurable_birkhoffAverage hT.measurable hf
  set S : Ω → ℝ := fun x => limsup (fun n => A n x) atTop with hS
  set I : Ω → ℝ := fun x => liminf (fun n => A n x) atTop with hI
  have hS_meas : Measurable S := Measurable.limsup hA_meas
  have hI_meas : Measurable I := Measurable.liminf hA_meas
  have hfb : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨y, rfl⟩; simpa [Real.norm_eq_abs] using hC y⟩
  have hSI_inv : ∀ x, S (T x) = S x ∧ I (T x) = I x := fun x =>
    limsup_liminf_eq_of_tendsto_sub (hAb x) (hAb (T x))
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hfb T x)
  have hInt : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hnull : ∀ a b : ℚ, a < b → μ {x | I x < a ∧ (b : ℝ) < S x} = 0 := by
    intro a b hab
    set E := {x | I x < a ∧ (b : ℝ) < S x} with hE_def
    have hE : MeasurableSet E := by
      have := (measurableSet_lt hI_meas (measurable_const (a := (a : ℝ)))).inter
        (measurableSet_lt (measurable_const (a := (b : ℝ))) hS_meas)
      exact this
    have hinv : ∀ x, T x ∈ E ↔ x ∈ E := by
      intro x
      simp only [hE_def, Set.mem_ofPred_eq, (hSI_inv x).1, (hSI_inv x).2]
    have h1 : 0 ≤ ∫ x in E, (f x - b) ∂μ := by
      refine setIntegral_nonneg_of_invariant hT hE hinv (hInt.sub (integrable_const _))
        fun x hx => ?_
      have hfreq : ∃ᶠ n in atTop, (b : ℝ) < A n x :=
        frequently_lt_of_lt_limsup (bdd_ge_of_abs (hAb x)).isCoboundedUnder_le hx.2
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
      exact ⟨n, birkhoffSum_sub_const_pos hn2 hn1⟩
    have h2 : 0 ≤ ∫ x in E, ((a : ℝ) - f x) ∂μ := by
      refine setIntegral_nonneg_of_invariant hT hE hinv ((integrable_const _).sub hInt)
        fun x hx => ?_
      have hfreq : ∃ᶠ n in atTop, A n x < (a : ℝ) :=
        frequently_lt_of_liminf_lt (bdd_le_of_abs (hAb x)).isCoboundedUnder_ge hx.1
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
      exact ⟨n, birkhoffSum_const_sub_pos hn2 hn1⟩
    rw [integral_sub hInt.integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul] at h1
    rw [integral_sub (integrable_const _) hInt.integrableOn, setIntegral_const,
      smul_eq_mul] at h2
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hle : μ.real E ≤ 0 := by nlinarith [measureReal_nonneg (μ := μ) (s := E)]
    have h0 : μ.real E = 0 := le_antisymm hle measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 h0
  have hae : ∀ᵐ x ∂μ, ∀ a b : ℚ, a < b → ¬ (I x < a ∧ (b : ℝ) < S x) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases hab : a < b
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull a b hab)] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hab
  filter_upwards [hae] with x hx
  have hb1 := bdd_le_of_abs (hAb x)
  have hb2 := bdd_ge_of_abs (hAb x)
  refine ⟨S x, tendsto_of_liminf_eq_limsup ?_ rfl hb1 hb2⟩
  apply le_antisymm (liminf_le_limsup hb1 hb2)
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
  obtain ⟨b, hb1', hb2'⟩ := exists_rat_btwn ha2
  exact hx a b (by exact_mod_cast hb1') ⟨ha1, hb2'⟩

end TorusEoA

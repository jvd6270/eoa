import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# The probabilistic core of `lem:rivals`

Torus paper L787–806. Hit events `H t`, decided at time `t` (measurable for `𝓕 t`), have
conditional probability at most `p` given the history up to time `t - k`. Then at least `m` hits
among the times `k ≤ t < n` occur with probability at most `k · 2^(n/k + 1) · p^(m/k)`.

Proof, as in the paper: pigeonhole the hit times into residue classes modulo `k`; for a prescribed
set of times in one class, successive conditioning (induction on the largest time) bounds the
probability that all are hits by `p` to the power of its size; a union bound over subsets of the
class (at most `n/k + 1` times, so at most `2^(n/k+1)` subsets) and over the `k` classes.
-/

open MeasureTheory

namespace TorusEoA

/-- **Successive conditioning.** For a finite set `S` of times `≥ k`, pairwise at least `k`
apart, the probability that every time in `S` is a hit is at most `p ^ #S`. -/
theorem measure_biInter_hits_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (𝓕 : ℕ → MeasurableSpace Ω) (hmono : Monotone 𝓕)
    (k : ℕ) (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet[𝓕 t] (H t)) (p : ENNReal)
    (hp : ∀ t, k ≤ t → ∀ A, MeasurableSet[𝓕 (t - k)] A → μ (H t ∩ A) ≤ p * μ A)
    (S : Finset ℕ) (hSk : ∀ t ∈ S, k ≤ t) (hSsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + k ≤ t) :
    μ (⋂ t ∈ S, H t) ≤ p ^ S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hA : MeasurableSet[𝓕 (a - k)] (⋂ t ∈ s, H t) := by
      refine @Finset.measurableSet_biInter _ _ (𝓕 (a - k)) _ s fun t ht => ?_
      have : t + k ≤ a :=
        hSsep t (Finset.mem_insert_of_mem ht) a (Finset.mem_insert_self a s) (ha t ht)
      exact hmono (by omega : t ≤ a - k) _ (hH t)
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem has, pow_succ, mul_comm _ p]
    calc μ (H a ∩ ⋂ t ∈ s, H t) ≤ p * μ (⋂ t ∈ s, H t) :=
          hp a (hSk a (Finset.mem_insert_self a s)) _ hA
      _ ≤ p * p ^ s.card := by
          gcongr
          exact ih (fun t ht => hSk t (Finset.mem_insert_of_mem ht))
            (fun x hx y hy hxy => hSsep x (Finset.mem_insert_of_mem hx) y
              (Finset.mem_insert_of_mem hy) hxy)

/-- The times `k ≤ t < n` in the residue class `c` modulo `k`. -/
def classTimes (n k c : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun t => k ≤ t ∧ t % k = c)

/-- A residue class modulo `k ≥ 1` has at most `n/k + 1` times below `n`. -/
theorem card_classTimes_le (n k c : ℕ) : (classTimes n k c).card ≤ n / k + 1 := by
  calc (classTimes n k c).card ≤ (Finset.range (n / k + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun t => t / k) ?_ ?_
        · intro t ht
          simp only [classTimes, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
        · intro a ha b hb hab
          simp only [classTimes, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, hab, ha.2.2, hb.2.2]
    _ = n / k + 1 := Finset.card_range _

/-- Distinct times in one residue class modulo `k` are at least `k` apart. -/
theorem add_le_of_mem_classTimes {n k c s t : ℕ} (hs : s ∈ classTimes n k c)
    (ht : t ∈ classTimes n k c) (hst : s < t) : s + k ≤ t := by
  simp only [classTimes, Finset.mem_filter] at hs ht
  have hmod : (t - s) % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hs.2.2, ht.2.2])
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
  omega

open Classical in
/-- **Core of `lem:rivals`** (L787–806). Hits `H t`, decided at time `t`, with conditional
probability at most `p` given the history up to `t − k`, occur at least `m` times among the
times `k ≤ t < n` with probability at most `k · 2^(n/k + 1) · p^(m/k)`. -/
theorem measure_many_hits_le {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (𝓕 : ℕ → MeasurableSpace Ω) (hmono : Monotone 𝓕)
    (n k : ℕ) (hk : 1 ≤ k) (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet[𝓕 t] (H t))
    (p : ENNReal)
    (hp : ∀ t, k ≤ t → ∀ A, MeasurableSet[𝓕 (t - k)] A → μ (H t ∩ A) ≤ p * μ A)
    (m : ℕ) :
    μ {ω | m ≤ ((Finset.range n).filter (fun t => k ≤ t ∧ ω ∈ H t)).card} ≤
      k * 2 ^ (n / k + 1) * p ^ (m / k) := by
  classical
  -- `E c`: some `m/k` times of class `c` are all hits.
  set E : ℕ → Set Ω := fun c => ⋃ S ∈ (classTimes n k c).powersetCard (m / k), ⋂ t ∈ S, H t
    with hE
  have hsub : {ω | m ≤ ((Finset.range n).filter (fun t => k ≤ t ∧ ω ∈ H t)).card} ⊆
      ⋃ c ∈ Finset.range k, E c := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨c, hc, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (Finset.range n).filter (fun t => k ≤ t ∧ ω ∈ H t))
      (f := fun t => t % k) (t := Finset.range k) (n := m / k)
      (fun t _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega))) ⟨0, by simp; omega⟩
      (by rw [Finset.card_range, mul_comm]; exact (Nat.div_mul_le_self m k).trans hω)
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hcard
    simp only [hE, Set.mem_iUnion]
    refine ⟨c, hc, S, Finset.mem_powersetCard.2 ⟨fun t ht => ?_, hScard⟩, ?_⟩
    · have := hS ht
      simp only [Finset.mem_filter, Finset.mem_range] at this
      simp only [classTimes, Finset.mem_filter, Finset.mem_range]
      exact ⟨this.1.1, this.1.2.1, this.2⟩
    · simp only [Set.mem_iInter]
      intro t ht
      have := hS ht
      simp only [Finset.mem_filter, Finset.mem_range] at this
      exact this.1.2.2
  have hclass : ∀ c ∈ Finset.range k, μ (E c) ≤ 2 ^ (n / k + 1) * p ^ (m / k) := by
    intro c _
    calc μ (E c) ≤ ∑ S ∈ (classTimes n k c).powersetCard (m / k), μ (⋂ t ∈ S, H t) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ (classTimes n k c).powersetCard (m / k), p ^ (m / k) := by
          gcongr with S hS
          rw [Finset.mem_powersetCard] at hS
          rw [← hS.2]
          refine measure_biInter_hits_le μ 𝓕 hmono k H hH p hp S
            (fun t ht => ?_) (fun s hs t ht hst => add_le_of_mem_classTimes (hS.1 hs) (hS.1 ht) hst)
          have := hS.1 ht
          simp only [classTimes, Finset.mem_filter] at this
          exact this.2.1
      _ = ((classTimes n k c).card.choose (m / k) : ENNReal) * p ^ (m / k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ 2 ^ (n / k + 1) * p ^ (m / k) := by
          gcongr
          exact_mod_cast (Nat.choose_le_two_pow _ _).trans
            (Nat.pow_le_pow_right two_pos (card_classTimes_le n k c))
  calc μ {ω | m ≤ ((Finset.range n).filter (fun t => k ≤ t ∧ ω ∈ H t)).card}
      ≤ μ (⋃ c ∈ Finset.range k, E c) := measure_mono hsub
    _ ≤ ∑ c ∈ Finset.range k, μ (E c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ Finset.range k, 2 ^ (n / k + 1) * p ^ (m / k) := Finset.sum_le_sum hclass
    _ = k * 2 ^ (n / k + 1) * p ^ (m / k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end TorusEoA

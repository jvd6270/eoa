import TorusEoA.ContractNet
import TorusEoA.NoNegative

/-!
# `prop:nonneg` for almost every random pair (torus paper L827–830, L889–905)

`FactorScheme.contractNet` gives, for each rate `a > 0`, a number of paths `q` such that
`ContractNetHolds` holds for `paramLaw`-almost every pair. Intersecting over the countably many
positive rationals and applying `ConservativePair.noNegative` gives the `hneg` hypothesis of
`expandingOnAverage_of_twoCriteria` for almost every pair, given the conclusions of
`prop:tree` (`TreeLossBound`) and `lem:graph` (freeness at almost every point of every
stationary law). These two are still hypotheses here; they hold almost surely once
`prop:tree` and `lem:graph` are proved for the random pair.
-/

open MeasureTheory Filter

namespace TorusEoA

namespace FactorScheme

/-- **`prop:nonneg` for almost every pair**, at `p = 1/2`. -/
theorem noNegative_ae (Sc : FactorScheme) {B : ℝ} (hB : 1 < B) {K J : ℕ} (hJ : 1 ≤ J)
    (hK : 4 ≤ K) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).TreeLossBound B J →
      (∀ ν : Measure Torus, IsProbabilityMeasure ν →
        IsStationary (Sc.pair ω).1.torusMap (Sc.pair ω).2.torusMap ν →
          ∀ᵐ x ∂ν, (Sc.pair ω).IsFree x) →
      ∀ ρ : Measure Bundle, (Sc.pair ω).IsStationaryLift ρ →
        (ρ.prod bernoulli)
          {p | limsup (fun l : ℕ => (Sc.pair ω).S l p.1 p.2 / l) atTop < 0} = 0 := by
  have hlogL : 0 < Real.log Sc.L := Real.log_pos (by linarith [Sc.hL])
  have hcn : ∀ a : {a : ℚ // 0 < a}, ∀ᵐ ω ∂paramLaw,
      ∃ η : ℝ, ∃ q : ℕ, 0 < η ∧ (Sc.pair ω).ContractNetHolds B J K (a : ℚ) η q := by
    intro a
    have ha : (0 : ℝ) < (a : ℚ) := by exact_mod_cast a.2
    set η : ℝ := min (1 / 4) ((a : ℚ) / (8 * Real.log Sc.L)) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη2 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηL : η * Real.log Sc.L < ((a : ℚ) : ℝ) / 4 := by
      have h1 : η * Real.log Sc.L ≤ ((a : ℚ) / (8 * Real.log Sc.L)) * Real.log Sc.L :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hlogL.le
      have h2 : ((a : ℚ) / (8 * Real.log Sc.L)) * Real.log Sc.L = ((a : ℚ) : ℝ) / 8 := by
        field_simp
      linarith
    obtain ⟨q, hq⟩ := Sc.contractNet (le_of_lt hB) hJ hBKJ ha hη0 hη2 hηL
    filter_upwards [hq] with ω hω
    exact ⟨η, q, hη0, hω⟩
  have hall := ae_all_iff.2 hcn
  filter_upwards [hall] with ω hω htree hfree
  refine (Sc.pair ω).noNegative B hB J K hJ hK htree hfree ?_
  intro a ha
  exact hω ⟨a, ha⟩

end FactorScheme

end TorusEoA

import TorusEoA.NoNegativeFinal
import TorusEoA.SectionThree

/-!
# Expansion on average for almost every random pair, given no common lift

`expandingOnAverage_of_twoCriteria` (T2, `SectionThree.lean`) needs Kingman (E2), no common lift,
and no negative rates under stationary lifts. The last is `FactorScheme.noNegative_ae_final`
(T5), for one admissible choice of the scales: `B = 2κ + 3 > 2(κ+1)`, `K = 4`, and `J` large
enough that `B^8 ≤ 3^J`.

What remains for `prop:sample` (expansion half, L1319–1327) is "no common lift" for almost every
pair, from `prop:returns` and `prop:exclude` (`noCommonLift_of_returns`, `Exclude.lean`).
-/

open MeasureTheory Filter

namespace TorusEoA

namespace FactorScheme

/-- Admissible scales for `noNegative_ae_final`. -/
theorem exists_scales (Sc : FactorScheme) :
    ∃ B : ℝ, 2 * (Sc.κ + 1) < B ∧ ∃ J : ℕ, 1 ≤ J ∧ B ^ (2 * 4) ≤ 3 ^ J := by
  refine ⟨2 * Sc.κ + 3, by linarith, ?_⟩
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((2 * Sc.κ + 3) ^ (2 * 4)) (by norm_num : (1 : ℝ) < 3)
  refine ⟨J + 1, by omega, ?_⟩
  calc (2 * Sc.κ + 3) ^ (2 * 4) ≤ (3 : ℝ) ^ J := hJ.le
    _ ≤ 3 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Expansion on average for almost every random pair**, given Kingman (E2) and no common lift
for almost every pair. -/
theorem expanding_ae_of_noCommonLift (Sc : FactorScheme) (hK : KingmanStatement)
    (hno : ∀ᵐ ω ∂paramLaw, (Sc.pair ω).NoCommonLift) :
    ∀ᵐ ω ∂paramLaw, ExpandingOnAverage (Sc.pair ω) := by
  obtain ⟨B, hB, J, hJ, hBKJ⟩ := Sc.exists_scales
  filter_upwards [Sc.noNegative_ae_final hB hJ (le_refl 4) hBKJ, hno] with ω hneg hnc
  exact (Sc.pair ω).expandingOnAverage_of_twoCriteria hK hnc hneg

end FactorScheme

end TorusEoA

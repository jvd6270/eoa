import EOA.ClosedManifold
import EOA.SmallSets

/-!
# Coexpansion on average along the forward orbit

Covectors are algebraic duals of the varying tangent fibres. These coincide
with continuous duals in finite dimension. The length on the dual bundle
is a separate input, normally the Riemannian dual norm.
-/

noncomputable section

open MeasureTheory
open scoped Manifold

namespace EOA

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k : WithTop ℕ∞}
  (F : ι → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M k) (hk : k ≠ 0)

abbrev cotangentWalk := (tangentWalk F hk).dual

/-- This identity fixes both the order of the letters and the choice of dual action. -/
theorem coTransport_pairing (w : List ι) (x : M)
    (q : Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    (cotangentWalk F hk).transport w x q
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((tangentWalk F hk).endpoint w) x v) = q v := by
  rw [← transport_eq_mfderiv F hk w x v]
  exact (tangentWalk F hk).pairing w x q v

variable [Fintype ι] (L : Length (fun x : M => Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) x)))

def CoExpandingOnAverage : Prop := (cotangentWalk F hk).Expands L

theorem coexpanding_iff_stationary [Nonempty ι]
    [TopologicalSpace (UnitVector L)] [T2Space (UnitVector L)] [CompactSpace (UnitVector L)]
    [MeasurableSpace (UnitVector L)] [BorelSpace (UnitVector L)]
    (hT : ∀ i, Continuous ((cotangentWalk F hk).lift L i))
    (hg : Continuous ((cotangentWalk F hk).drift L)) :
    CoExpandingOnAverage F hk L ↔
      ∀ μ : Measure (UnitVector L), IsProbabilityMeasure μ →
        Stationary ((cotangentWalk F hk).lift L) μ →
          0 < ∫ z, (cotangentWalk F hk).drift L z ∂μ :=
  (cotangentWalk F hk).expands_iff_stationary L hT hg

/-- The rate of the inverse transpose can be negative in the unrestricted case.
The determinant inequality then forces the log Jacobian rate to be positive. -/
theorem cotangent_rate_cases {d rate J : ℝ} (hd : 0 < d) (h : 0 ≤ J + d * rate) :
    0 < max rate J ∨ (rate = 0 ∧ J = 0) := by
  by_cases hp : 0 < max rate J
  · exact Or.inl hp
  obtain ⟨hl, hj⟩ := max_le_iff.mp (le_of_not_gt hp)
  have he : rate = 0 := hl.eq_or_lt.resolve_right fun hn =>
    (not_lt_of_ge h) (add_neg_of_nonpos_of_neg hj (mul_neg_of_pos_of_neg hd hn))
  rw [he, mul_zero, add_zero] at h
  exact Or.inr ⟨he, le_antisymm hj h⟩

/-- A quantitative version of the suffix test. The three pairs are the
logarithms of the line gain, operator norm and Jacobian at times t and n.
The suffix log norm is bounded below by the difference of the prefix logs. -/
theorem cotangent_suffix_test {n t α γ rate J gₜ gₙ lₜ lₙ jₜ jₙ s : ℝ}
    (hn : 0 ≤ n) (ht : 20 * t ≤ 19 * n) (ha : 0 < α)
    (hγ : γ ≤ 0) (hr : 24 * α ≤ max rate J)
    (hg : gₙ - gₜ ≤ γ * (n - t) + α * n / 8)
    (hl : rate * (n - t) - α * n / 8 ≤ lₙ - lₜ)
    (hj : J * (n - t) - α * n / 8 ≤ jₙ - jₜ)
    (hs : lₙ - lₜ ≤ s) :
    gₙ - gₜ ≤ α * n / 4 ∧ α * n ≤ max s (jₙ - jₜ) := by
  have hnt : 0 ≤ n - t := by linarith
  have h0 := mul_nonneg ha.le hn
  have ht' := mul_le_mul_of_nonneg_left ht ha.le
  constructor
  · linarith [mul_nonpos_of_nonpos_of_nonneg hγ hnt]
  · rcases le_max_iff.mp hr with h | h
    · exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_right h hnt])
    · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h hnt])

end EOA

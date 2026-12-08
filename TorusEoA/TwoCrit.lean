import TorusEoA.Walk

/-!
# Toward `prop:twocrit`

`prop:twocrit` (torus paper L457–470) concludes expansion on average from two hypotheses:
no common lift, and no negative vector rates under stationary lifts. Its last two steps are
"bounded convergence of the normalized stretches" and `lem:exp`.

`expandingOnAverage_of_ae_liminf_pos` states those two steps. Expansion on average follows
once, for each stationary lift, the lower rate of `S_l` is almost surely at least a positive
constant. The remaining input, that this rate is at least `λ₊ ≥ c > 0`, comes from
`prop:reduce` and the vector dichotomy (see `T2_DESIGN.md`).
-/

open MeasureTheory Filter

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- **Last two steps of `prop:twocrit`.** If, for every stationary lift `ρ`, the lower rate
`liminf S_l/l` is `(ρ ⊗ β)`-almost surely at least some `c > 0`, then the pair is expanding on
average. -/
theorem expandingOnAverage_of_ae_liminf_pos
    (h : ∀ ρ : Measure Bundle, F.IsStationaryLift ρ → ∃ c > 0, ∀ᵐ p ∂(ρ.prod bernoulli),
      c ≤ liminf (fun l : ℕ => F.S l p.1 p.2 / l) atTop) :
    ExpandingOnAverage F :=
  F.expandingOnAverage_of_drift_pos fun ρ hρ => by
    obtain ⟨c, hc, hae⟩ := h ρ hρ
    exact hc.trans_le (F.le_drift_of_ae_le_liminf ρ hρ c hae)

end ConservativePair

end TorusEoA

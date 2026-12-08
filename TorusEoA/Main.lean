import TorusEoA.Openness

/-!
# The target theorem

`TargetStatement` is the theorem this project aims to prove (see `FORMALIZATION_PLAN.md`,
Section 1): on the two-torus, expansion on average for `μ = ½(δ_f + δ_g)` is a `C¹`-open and
`C²`-dense condition on pairs of `C²` area-preserving diffeomorphisms.

It is stated as a `Prop`, so that the statement can be audited now without any `sorry`.
The openness half is proved below. The density half is the subject of milestones T2–T6.
T2 is done: `ConservativePair.expandingOnAverage_of_twoCriteria` (`SectionThree.lean`) reduces
expansion on average to two conditions on the pair, no common lift and no negative rates under
stationary lifts, assuming E2.
It will be proved under explicit hypotheses for the external theorems of Section 3 of the
plan, collected then in a structure `ExternalTheorems`:

* E2 — Kingman's subadditive ergodic theorem, stated as `KingmanStatement` in
  `SkewProduct.lean` (the two-dimensional vector dichotomy is proved, `Dichotomy.lean`);
* E3 — Doob's `L²` maximal inequality (if still absent from Mathlib);
* E4 — time-one maps of compactly supported divergence-free fields on `ℝ²`;
* E5 — escape rate of the simple random walk on the free group of rank two.

E1 (compactness of the space of probability measures on a compact metric space) is no longer
needed as an assumption: Mathlib `v4.36.0` provides it
(`Mathlib/MeasureTheory/Measure/Prokhorov.lean`).
-/

namespace TorusEoA

/-- Expansion on average is `C¹`-open: every expanding pair has a `C¹` neighbourhood of
expanding pairs. -/
def OpennessStatement : Prop :=
  ∀ F : ConservativePair, ExpandingOnAverage F →
    ∃ δ > 0, ∀ G : ConservativePair, C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ExpandingOnAverage G

/-- Expansion on average is `C²`-dense: every pair has expanding pairs arbitrarily
`C²`-close to it. -/
def DensityStatement : Prop :=
  ∀ F : ConservativePair, ∀ ε > 0,
    ∃ G : ConservativePair, C2Close ε F.1 G.1 ∧ C2Close ε F.2 G.2 ∧ ExpandingOnAverage G

/-- **The target theorem**: Theorem A of the torus paper with `I = {1/2}` and class `C²`,
without the stiffness and random-stable-direction conclusions. -/
def TargetStatement : Prop := OpennessStatement ∧ DensityStatement

/-- The openness half of the target theorem, proved without external assumptions. -/
theorem openness : OpennessStatement := expandingOnAverage_C1_open

end TorusEoA

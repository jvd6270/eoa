import TorusEoA.Marks
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The statement of `lem:contractnet` (torus paper L859–862)

Shared between `ContractNet.lean`, which proves it for almost every random pair, and
`NoNegative.lean`, which uses it to prove `prop:nonneg`.

We work at `p = 1/2`: the `q` paths are independent forward words with law `bernoulli`.
A vertex occurrence `(p, t)` of the tuple is *private at radius `τ`* if it is farther than `τ`
from every other vertex occurrence `(p', i)`, `0 ≤ i ≤ n`, of all the paths, its own included
(L785). The scales are `n = 3^r`, `k = K r`, `τ = δ_k / 16` (`treeDelta`, `OrbitTree.lean`).
-/

open MeasureTheory Filter

namespace TorusEoA

namespace ConservativePair

variable (F : ConservativePair)

/-- The occurrence `(p, t)` of the tuple of forward paths from `x` is private at radius `τ`. -/
def TuplePrivate {q : ℕ} (x : Torus) (ωs : Fin q → ℕ → Bool) (n : ℕ) (τ : ℝ) (p : Fin q)
    (t : ℕ) : Prop :=
  ∀ (p' : Fin q) (i : ℕ), i ≤ n → (p', i) ≠ (p, t) →
    τ < dist (F.fwdPos x (ωs p) t) (F.fwdPos x (ωs p') i)

/-- The event of `lem:contractnet` at scale `r`, source and line `z`: every path has an early
visit (`1 ≤ t ≤ ⌊η n⌋`) private at radius `τ`, and every path contracts `z` to `S_n ≤ -a n`. -/
def ContractEvent (B : ℝ) (J K : ℕ) (a η : ℝ) (q r : ℕ) (z : Bundle) : Set (Fin q → ℕ → Bool) :=
  {ωs | ∀ p : Fin q,
    (∃ t, 1 ≤ t ∧ t ≤ ⌊η * (3 : ℝ) ^ r⌋₊ ∧
      F.TuplePrivate z.1 ωs (3 ^ r) (treeDelta B J r (K * r) / 16) p t) ∧
    F.S (3 ^ r) z (ωs p) ≤ -a * (3 : ℝ) ^ r}

/-- **Conclusion of `lem:contractnet`** for the pair `F` (at `p = 1/2`): the probability of the
event tends to zero uniformly in the source and line. -/
def ContractNetHolds (B : ℝ) (J K : ℕ) (a η : ℝ) (q : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ r in atTop, ∀ z : Bundle,
    (Measure.pi fun _ : Fin q => bernoulli) (F.ContractEvent B J K a η q r z) ≤ ENNReal.ofReal ε

end ConservativePair

end TorusEoA

# Proof map

This is a guide for readers who want to follow the proof, not only check the statement. **It is
not needed to check correctness**; for that, see `STATEMENT.md`. Lean has checked every proof.

The proof follows the working paper *Generic expansion on average and stiffness on the two-torus*
(3 December 2026). Docstrings cite its results by label (`prop:tree`, `lem:graph`, …). Line
references such as "L565" point to the paper's LaTeX source; the paper is not included in this
repository. All files are in `TorusEoA/`.

## Top level

| Result | Lean | File |
| --- | --- | --- |
| The two main theorems (no hypotheses) | `targetStatement`, `targetStatementAllClasses` | `Unconditional.lean` |
| Openness (`C¹`) | `openness`, `opennessIn` | `Openness.lean`, `Main.lean`, `Regularity.lean` |
| Density from any `UnitFamily` | `target_C2_of`, `target_Cr_of` | `KingmanFinal.lean` |
| The unit-scale disk factor, built without flows | `genFamily` | `GenFactor*.lean` (6 files) |

## How density is proved

1. **Expansion from two obstructions** (paper §3). Expansion on average follows from two facts:
   - there is no common lift of the stationary measure;
   - no stationary lift has a negative rate.

   Lean: `expandingOnAverage_of_twoCriteria` (`SectionThree.lean`), with supporting files
   `Criterion`, `Reduce`, `CommonLift`, `EntropyLower`, `EntropyUpper`, `FiniteWord`, `Restrict`,
   `PartitionKL`, `Rates`, and others. It uses Kingman's subadditive ergodic theorem, which is
   proved in `Birkhoff.lean` (from Mathlib's maximal ergodic theorem) and `Kingman.lean`.
2. **A random perturbation** (paper §4). The interface is `FactorScheme` (`Scheme.lean`): the
   random pair `Sc.pair ω`, with `ω` distributed by `paramLaw` (`DeleteProb.lean`). The supporting
   lemmas are:
   - `lem:affine`: `AffineDensity`, `FrameDensity`;
   - `lem:delete`: `Deletion`, `SchemeDeletion`, `SchemeDeletionMulti`, `DeleteMargin`,
     `DeleteProb`.
3. **For every scheme, almost every random pair is expanding:** `FactorScheme.expanding_ae`
   (`ReturnsFinal.lean`). It rests on:

   | Paper | Lean | Files |
   | --- | --- | --- |
   | `lem:graph` (§4) | `graph_ae`, `free_ae` | `OrbitGraph`, `GraphGrid`, `GraphAE`, `GraphResonance`, `GraphNondeg`, `GraphBridge`, `FixFinite`, `Freeness`, `Resonance`, `GraphFree` |
   | `prop:tree`, `lem:select` (§5) | `treeLossBound_ae` | `OrbitTree`, `PackReturn`, `Select`, `TreeAE`, `TreeBound`, `TreeFinal`, `TreeLoss` |
   | `lem:marks`, `lem:rivals` (§6) | | `Marks`, `MarksSigned`, `Rivals`, `NoNegative` |
   | `prop:nonneg`, `lem:short`, `lem:contractnet` (§7) | `noNegative_ae_final` | `ShortLemma*`, `ContractNet*`, `NoNegative*` |
   | `prop:slow`, `lem:rev` (§8) | `tendsto_integral_good` | `SlowWords`, `SlowProp`, `Reversible`, `FreeWalk`, `StoppedWord`, `WalkPrefix` |
   | `prop:box`, `lem:tuple`, `lem:local` (§9) | `box_ae` | `TupleLemma*`, `BoxProp`, `LocalControl`, `LocalNet` |
   | `prop:returns`, `lem:directions` (§10) | `returnsAt_of_good` | `ReturnsMatrix`, `Directions`, `ReturnsProp`, `ReturnsFinal` |
   | `prop:exclude` (§11) | `noCommonLift_of_returns` | `Exclude*`, `Returns*`, `Differentiation`, `SL2Invariance`, `Disintegration`, `Disks` |

4. **Constructing a scheme near any pair** (paper §4 and §12). Every pair has `FactorScheme`s
   whose random pairs are all `C²`-close: `exists_scheme` (`SchemeInstance.lean`). The
   construction uses:
   - the unit-scale factor interface `UnitFamily` (`UnitFamily.lean`), instantiated by
     `genFamily`;
   - rescaling and periodization (`FactorTorus`, `FactorBounds`);
   - colour maps (`Colours`);
   - infinite products (`InfiniteComp`, `InfiniteCompInv`);
   - the construction itself (`Construction`, `Decomp`, `DecompProof`, `SchemeFields`,
     `MotionBound`, `FactorHypInst`);
   - closeness (`Closeness`).
5. **Assembly.**
   - `C²`: `Density.lean`, `TargetFromScheme.lean`, `Final.lean`.
   - Every class `C^r`, through finite truncations of the random pair, which are smooth and
     `C^k`-close: `Truncation`, `CkCompose`, `ColourCk`, `FactorTorusSmooth`, `FinalCr`.

## The disk factors: one deviation from the paper

The paper builds each disk factor (eq:K) as the time-one map of Hamiltonian flows. Lean's
library (Mathlib) has no theorem on smooth dependence of flows on initial conditions. The main
theorems therefore use an equivalent explicit construction from generating functions:
- `S(x,Y) = xY + cutoff·q`, where `q` generates the paper's affine map `u ↦ exp(dE)u + db`;
- `K = Ψ ∘ Φ⁻¹`, with `Φ(x,Y) = (x, ∂ₓS)` and `Ψ(x,Y) = (∂_Y S, Y)` (`GenFactor*.lean`).

It has exactly the properties the paper uses (interface `UnitFamily`).

The paper's flow-based construction is also formalized: `Flow`, `FlowSmooth`, `Hamiltonian`,
`Factor`, `FactorSmooth`, `FlowFamily`. It is conditional on two stated flow theorems
(`FlowStatement`, `FlowSmoothStatement`), which appear only as hypotheses of `flowFamily` and its
corollaries. **The main theorems do not use it.** This is why some docstrings mention
"assumptions"; `#print axioms` confirms that nothing is assumed.

## Audit

`Audit.lean` prints the axioms of about 440 intermediate results, via `lake env lean Audit.lean`.

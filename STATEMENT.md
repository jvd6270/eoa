# What needs to be checked

This file collects everything a reader must check to trust the formalization. The proofs (about 44,500 lines in `TorusEoA/`) do **not** need to be read, because Lean
checks them. What Lean cannot check is whether the **statement** says what we mean. That depends
only on the definitions reproduced below.

**Length:** 119 lines of Lean in total. Without docstrings and blank lines it is
57 lines. They come from three files:

| File | Lines |
| --- | --- |
| `TorusEoA/Basic.lean` | 30–97 |
| `TorusEoA/Main.lean` | 30–46 |
| `TorusEoA/Regularity.lean` | 28–61 |

The excerpts are copied verbatim from the source. To compare them with the source in this
repository:
```
sed -n 30,97p TorusEoA/Basic.lean
sed -n 30,46p TorusEoA/Main.lean
sed -n 28,61p TorusEoA/Regularity.lean
```

## 1. What is proved

In `TorusEoA/Unconditional.lean`:
```lean
`C²`-dense). No hypotheses. -/
theorem targetStatement : TargetStatement := target_C2_of genFamily

/-- **Theorem A on the torus in every class `C^r`, `2 ≤ r ≤ ∞`, `p = 1/2`.** No hypotheses. -/
theorem targetStatementAllClasses : TargetStatementAllClasses := target_Cr_of genFamily

end TorusEoA
```

There are no hypotheses. To confirm that the proofs use no `sorry` and no assumption beyond Lean's
three standard axioms, build the project and run a file containing:
```lean
import TorusEoA
open TorusEoA
#print axioms targetStatement
#print axioms targetStatementAllClasses
```
That file is `Check.lean` in this repository. Run:
```
lake exe cache get && lake build && lake env lean Check.lean
```
Expected output, for each theorem:
`depends on axioms: [propext, Classical.choice, Quot.sound]`

These are the standard axioms of Lean and Mathlib: propositional extensionality, the axiom of
choice and quotient soundness. A proof that used `sorry`, or an added axiom, would show up in
this list. The same output is recorded in `VERIFICATION.txt`.

## 2. The definitions to check

### 2.1 Maps, pairs and expansion on average (`Basic.lean`, lines 30–97)

```lean

/-- The plane `ℝ²`, as functions `Fin 2 → ℝ`. -/
abbrev R2 := Fin 2 → ℝ

/-- The integer vector `n ∈ ℤ²` viewed in `ℝ²`. -/
def lat (n : Fin 2 → ℤ) : R2 := fun i => (n i : ℝ)

/-- Euclidean length of a plane vector (the flat metric on `𝕋²`). -/
noncomputable def euclNorm (v : R2) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- A `C²` diffeomorphism of `𝕋² = ℝ²/ℤ²` preserving Lebesgue area, given by
a lift `toFun` of the map and a lift `invFun` of its inverse.

* `toFun_add_lat`, `invFun_add_lat`: the lifts descend to the torus.
* `left_inv`, `right_inv`: the two lifts are inverse bijections of `ℝ²`; together with
  the integer equivariance this makes the induced torus map a bijection.
* `abs_det`: the Jacobian has absolute value one, i.e. the map preserves area.
  Orientation is not assumed. -/
structure ConservativeMap where
  toFun : R2 → R2
  invFun : R2 → R2
  contDiff_toFun : ContDiff ℝ 2 toFun
  contDiff_invFun : ContDiff ℝ 2 invFun
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  A : Matrix (Fin 2) (Fin 2) ℤ
  B : Matrix (Fin 2) (Fin 2) ℤ
  toFun_add_lat : ∀ x n, toFun (x + lat n) = toFun x + lat (A.mulVec n)
  invFun_add_lat : ∀ y n, invFun (y + lat n) = invFun y + lat (B.mulVec n)
  abs_det : ∀ x, |(fderiv ℝ toFun x).det| = 1

/-- A pair `(f, g)` of conservative `C²` diffeomorphisms of `𝕋²`. -/
abbrev ConservativePair := ConservativeMap × ConservativeMap

/-- The generator selected by a letter: `true ↦ f`, `false ↦ g`. -/
def ConservativePair.gen (F : ConservativePair) (b : Bool) : R2 → R2 :=
  if b then F.1.toFun else F.2.toFun

/-- The composition along a word. For the word `[b₁, …, b_N]` this is
`W = h_N ∘ ⋯ ∘ h₁`, the letter `b₁` acting first. -/
def wordMap (F : ConservativePair) : List Bool → R2 → R2
  | [] => id
  | b :: w => wordMap F w ∘ F.gen b

/-- **Expansion on average** for `μ = ½(δ_f + δ_g)`, equation `(eq:av)` of the paper with
`p = 1/2`: there are `N ≥ 1` and `χ > 0` such that for every point `x` and every unit vector
`v` (Euclidean length one), the average over the `2^N` words of length `N` of
`(1/N) log ‖D_x W v‖` is at least `χ`.
It suffices to quantify over points of `ℝ²`, since derivatives of lifts are `ℤ²`-periodic. -/
def ExpandingOnAverage (F : ConservativePair) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ χ : ℝ, 0 < χ ∧ ∀ x v : R2, euclNorm v = 1 →
    χ ≤ (1 / (N : ℝ)) * ((1 / (2 : ℝ) ^ N) *
      ∑ w : Fin N → Bool, Real.log (euclNorm (fderiv ℝ (wordMap F (List.ofFn w)) x v)))

/-- `a` and `b` are within `δ` in the torus, i.e. some integer translate of `a - b`
has (sup) norm less than `δ`. -/
def TorusClose (δ : ℝ) (a b : R2) : Prop := ∃ m : Fin 2 → ℤ, ‖a - b - lat m‖ < δ

/-- `f` and `g` are within `δ` in the `C¹` distance: their values are within `δ` on the
torus and their derivatives differ by less than `δ`, at every point. -/
def C1Close (δ : ℝ) (f g : ConservativeMap) : Prop :=
  ∀ x, TorusClose δ (f.toFun x) (g.toFun x) ∧ ‖fderiv ℝ f.toFun x - fderiv ℝ g.toFun x‖ < δ

/-- `f` and `g` are within `δ` in the `C²` distance: `C¹`-close, and second derivatives
differ by less than `δ`, at every point. -/
def C2Close (δ : ℝ) (f g : ConservativeMap) : Prop :=
  C1Close δ f g ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ f.toFun) x - fderiv ℝ (fderiv ℝ g.toFun) x‖ < δ
```

**Points to check:**
- **`R2`.** It is `Fin 2 → ℝ`. Mathlib's norm on it is the **sup norm**, and it is used only to
  measure closeness. Any norm gives the same topologies.
- **`ConservativeMap`.** Does it describe exactly the `C²` area-preserving diffeomorphisms of
  `𝕋² = ℝ²/ℤ²`?
  - It works through lifts to `ℝ²` and their inverse lifts.
  - Integer matrices `A`, `B` record the action on `ℤ²`.
  - `|det D| = 1` says area is preserved.
  - Orientation-reversing maps are allowed.
- **`wordMap`.** The word `[b₁, …, b_N]` gives `h_N ∘ ⋯ ∘ h₁`.
- **`ExpandingOnAverage`.** Is it (eq:av) of the paper at `p = 1/2`? Check:
  - the order of quantifiers, `∃ N ≥ 1, ∃ χ > 0, ∀ x, ∀ v` of Euclidean length 1;
  - the uniform average over the `2^N` words;
  - the factor `1/N`;
  - the Euclidean norm.

  `log 0` cannot occur, since `|det| = 1`.
- **`TorusClose`, `C1Close`, `C2Close`.** Pointwise, strict, in sup and operator norms. The
  suprema are attained (by periodicity and compactness), so these are the usual open `C¹` and `C²`
  balls.

### 2.2 The `C²` statement (`Main.lean`, lines 30–46)

```lean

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
```

**Points to check:**
- **Openness.** Every expanding pair has a `C¹` neighbourhood of expanding pairs.
- **Density.** Every pair has expanding pairs arbitrarily `C²`-close.

### 2.3 Every class `C^r`, `2 ≤ r ≤ ∞` (`Regularity.lean`, lines 28–61)

```lean

/-- A conservative map of class `C^n` (`n : ℕ∞`; `n = ⊤` is `C^∞`). -/
def ConservativeMap.IsOfClass (n : ℕ∞) (h : ConservativeMap) : Prop :=
  ContDiff ℝ (n : WithTop ℕ∞) h.toFun ∧ ContDiff ℝ (n : WithTop ℕ∞) h.invFun

/-- A pair of conservative maps of class `C^n`. -/
def ConservativePair.IsOfClass (n : ℕ∞) (F : ConservativePair) : Prop :=
  F.1.IsOfClass n ∧ F.2.IsOfClass n

/-- `f` and `g` are within `δ` in the `C^k` distance (`k : ℕ`): values within `δ` on the torus,
and derivatives of every order `1 ≤ j ≤ k` within `δ`, at every point. -/
def CkClose (k : ℕ) (δ : ℝ) (f g : ConservativeMap) : Prop :=
  ∀ x, TorusClose δ (f.toFun x) (g.toFun x) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j f.toFun x - iteratedFDeriv ℝ j g.toFun x‖ < δ

/-- Expansion on average is relatively `C¹`-open in the class `C^n`. -/
def OpennessIn (n : ℕ∞) : Prop :=
  ∀ F : ConservativePair, F.IsOfClass n → ExpandingOnAverage F →
    ∃ δ > 0, ∀ G : ConservativePair, G.IsOfClass n → C1Close δ F.1 G.1 → C1Close δ F.2 G.2 →
      ExpandingOnAverage G

/-- Expansion on average is dense in the class `C^n`: every pair of class `C^n` has expanding
pairs of class `C^n` arbitrarily close in `C^k`, for every finite `k ≤ n`. -/
def DensityIn (n : ℕ∞) : Prop :=
  ∀ F : ConservativePair, F.IsOfClass n → ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ ε > 0,
    ∃ G : ConservativePair, G.IsOfClass n ∧ CkClose k ε F.1 G.1 ∧ CkClose k ε F.2 G.2 ∧
      ExpandingOnAverage G

/-- **The target theorem in the class `C^n`.** -/
def TargetStatementIn (n : ℕ∞) : Prop := OpennessIn n ∧ DensityIn n

/-- **The target theorem in every class `C^r`, `2 ≤ r ≤ ∞`.** -/
def TargetStatementAllClasses : Prop := ∀ n : ℕ∞, 2 ≤ n → TargetStatementIn n
```

**Points to check:**
- **`IsOfClass n`, with `n : ℕ∞`.** For `n = ⊤` this is `C^∞` (Mathlib's `∞`), not analytic
  (Mathlib's `ω`).
- **`CkClose k`.** Derivatives of orders `1..k`, via `iteratedFDeriv`, together with the torus
  distance. For `n = ∞`, "every finite `k`" gives the Fréchet topology.
- **`DensityIn n`.** For every pair of class `n`, every finite `k ≤ n` and every `ε`, there is an
  expanding pair of class `n` that is `C^k`-`ε`-close. That is density in the `C^n` topology,
  relative to the class.
- **`TargetStatementAllClasses`.** `2 ≤ n` ranges over `{2, 3, …, ∞}`.

## 3. What does not need checking

- **The proofs.** This includes the random perturbation scheme, the interfaces `FactorScheme` and
  `UnitFamily`, and the intermediate structures. All of these are constructed or proved, not
  assumed. The `#print axioms` output above confirms it.
- **The definitions Mathlib supplies:** `ContDiff`, `fderiv`, `iteratedFDeriv`, `det`,
  `Real.log`, `Real.sqrt`, the norms. These are Mathlib's standard notions.

## 4. Earlier reviews of these definitions

The definitions were reviewed twice during development, each time by a reader who was not given
the authors' conclusions. Every item was judged faithful.
- **Sections 2.1–2.2.** The review checked in Lean that the identity, the cat map and the swap are
  `ConservativeMap`s, and that `(id, id)` is not expanding on average.
- **Section 2.3.** `TargetStatementIn 2 ↔ TargetStatement` is proved in
  `TorusEoA/RegularityConsistency.lean`, so the `C^r` statement contains the `C²` one.

## 5. Scope

These are differences from the paper's Theorem A; they are not part of the checking.
- Torus only.
- Weight `p = 1/2` only, not a compact `I ⊂ (0,1)`.
- No Hölder classes.
- The hyperbolicity, random-stable-direction and stiffness conclusions are not formalized.

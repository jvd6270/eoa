# Expansion on average on the two-torus: a Lean formalization

[![Build and check](https://github.com/jvd6270/eoa/actions/workflows/build.yml/badge.svg)](https://github.com/jvd6270/eoa/actions/workflows/build.yml)

This repository contains a complete, machine-checked proof in Lean 4 (with Mathlib) of the following
theorem.

> **Theorem.** Let `f, g` be area-preserving `C^r` diffeomorphisms of the flat two-torus
> `𝕋² = ℝ²/ℤ²`, with `2 ≤ r ≤ ∞`, and let `μ = ½(δ_f + δ_g)`. Call the pair *expanding on
> average* if there are `N ≥ 1` and `χ > 0` such that for every point `x` and every unit vector
> `v`,
>
>     (1/N) · 2^{-N} · Σ_{words w of length N} log |D_x w · v| ≥ χ.
>
> Then, among pairs of class `C^r`, expansion on average is
> - **open** in the `C¹` topology, and
> - **dense** in the `C^r` topology (the Fréchet topology when `r = ∞`).

This is Theorem A of the working paper *Generic expansion on average and stiffness on the two-torus*,
for the weight `p = 1/2` and the classes `C^r`, `2 ≤ r ≤ ∞`.

## The result in Lean

```lean
theorem TorusEoA.targetStatement : TargetStatement                       -- C¹-open, C²-dense
theorem TorusEoA.targetStatementAllClasses : TargetStatementAllClasses   -- every C^r, 2 ≤ r ≤ ∞
```

Both are in `TorusEoA/Unconditional.lean`. **They have no hypotheses.** Their proofs use only
Lean's three standard axioms:

```
'TorusEoA.targetStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusEoA.targetStatementAllClasses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How to check it

To trust the result you need two things.

1. **The statement says what it should.** Read [`STATEMENT.md`](STATEMENT.md). It reproduces the
   119 lines of Lean definitions the theorems depend on (57 lines without comments), with a
   reading guide. This is the only part that needs human reading.
2. **Lean accepts the proofs.** The proofs, about 44,500 lines, do not need to be read. Building
   the project makes Lean check every step. `Check.lean` then prints the theorems and the axioms
   they use. A `sorry` (an unfinished proof) or an added axiom would show up there.

### Build

Requirements: about 10 GB of disk (mostly Mathlib's precompiled files) and 8 GB of RAM.

```sh
# 1. Install the Lean version manager (once): https://leanprover-community.github.io/get_started.html
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# 2. Get the code and Mathlib's precompiled files
git clone https://github.com/jvd6270/eoa.git && cd eoa
lake exe cache get

# 3. Build: Lean checks every proof
lake build

# 4. Print the theorems and their axioms
lake env lean Check.lean
```

The versions are fixed by `lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib
`v4.36.0`). Step 2 downloads about 5 GB. Step 3 compiles the roughly 140 files of this project:
a clean build took 9 minutes on a 3-core cloud machine with 7 GB of RAM. The GitHub Actions
workflow (`.github/workflows/build.yml`) runs steps 2–4 on every push
and fails unless both theorems use exactly the three standard axioms.

`lake env lean Audit.lean` additionally prints the axioms of about 440 intermediate results.

## Repository layout

| Path | Contents |
| --- | --- |
| `STATEMENT.md` | **What to check**: the definitions behind the theorems, with a reading guide |
| `Check.lean` | Prints the two theorems, their definitions and their axioms |
| `PROOF_MAP.md` | How the proof is organized, and where each result of the paper is formalized |
| `TorusEoA/` | The formalization (about 140 files). Definitions to check: `Basic.lean`, `Main.lean`, `Regularity.lean`. Final theorems: `Unconditional.lean`. |
| `TorusEoA.lean` | Imports the whole library |
| `SurfacePaper/` | One small auxiliary lemma (a total-variation bound) used by the entropy argument |
| `EOA/` | Finite-alphabet drift, tangent and cotangent criteria on closed manifolds, and the torus coexpansion corollary |
| `CheckManifold.lean` | Definitions, statements and axiom audit for the extension |
| `Audit.lean` | Axioms of the intermediate results |
| `VERIFICATION.txt` | Output of a clean build, the checks and the audit |

## Scope

The generic expansion theorem in `TorusEoA` excludes the following cases.
- other weights `p ≠ 1/2`;
- Hölder classes `C^{d,θ}`;
- the hyperbolicity, random-stable-direction and stiffness conclusions of the paper's Theorem A;
- surfaces other than the torus.

The proof follows the paper with one change, described in `PROOF_MAP.md`. The local disk
perturbations are built from generating functions instead of Hamiltonian flows, because Mathlib
does not yet have smooth dependence of flows on initial conditions. The two constructions have the
same properties.

## Stationary criteria and coexpansion

For a finite nonempty family of equally likely diffeomorphisms of a closed
manifold, the tangent and forward cotangent walks have a common criterion.
A single block gives uniformly positive expected log growth exactly when
the mean one-step gain is positive for every stationary probability on
the corresponding unit bundle. The proofs use a continuous length on
the bundle and diffeomorphisms of class at least C¹.

- [`EOA.closed_expanding_iff_stationary`](EOA/ClosedCriterion.lean) uses the
  manifold derivative and the topology of the tangent bundle.
- [`EOA.closed_coexpanding_iff_stationary`](EOA/ClosedCotangent.lean) uses
  the inverse transpose along the forward orbit. The pairing with a
  transported tangent vector stays constant.
- [`EOA.Torus.coexpansion_open_dense`](EOA/TorusCorollary.lean) follows from
  `TorusEoA.targetStatementAllClasses` for the same fair conservative pair
  and regularity range. In dimension two a quarter turn identifies the
  tangent and cotangent growth bounds for area-preserving words.

The general manifold statements establish criteria for a given family.
[The density reduction](EOA/Tests.lean) takes two additional hypotheses
about finite tests. Proving them for general manifolds remains open in
this formalization.

After the build, run `lake env lean CheckManifold.lean` to inspect these
statements and their proof dependencies. The original `Check.lean` and
the torus theorem statements are unchanged.

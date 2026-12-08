import TorusEoA

/-!
# Checking the main theorems

Run, after `lake exe cache get` and `lake build`:

    lake env lean Check.lean

The output shows the two theorems, the definitions they are about, and the axioms their proofs
use. The expected axioms are exactly Lean's standard ones,
`[propext, Classical.choice, Quot.sound]`. A `sorry` or any added axiom would appear in that list.

The definitions themselves are reproduced, with a reading guide, in `STATEMENT.md`.
-/

open TorusEoA

-- The two theorems (no hypotheses).
#check @targetStatement
#check @targetStatementAllClasses

-- What they state.
#print TargetStatement
#print OpennessStatement
#print DensityStatement
#print TargetStatementAllClasses
#print TargetStatementIn
#print OpennessIn
#print DensityIn

-- The axioms used by their proofs.
#print axioms targetStatement
#print axioms targetStatementAllClasses

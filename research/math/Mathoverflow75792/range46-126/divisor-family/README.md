# Mixed-radix divisor family certificates

Part of the integer-complexity formalization (remaining exponents 46–126).
This is a reusable certificate engine, not a full proof of the range 60–65.

## Structure
All divisors of a number with a known prime factorization belong to a box of
prime exponent vectors. Choose common radices and encode each vector by its
mixed-radix rank. If the target vector has rank t, every divisor has a
complementary factor of rank t-i, without borrow. The mask recursively repeats
a guard-bit block over exponents allowed by the target. The endpoints 1 and
the target are excluded. A single packed addition and mask checks all proper
factor pairs simultaneously. Lemmas prove that every factor pair appears,
including those not explicitly enumerated by the generator.

The weights are additive across prime exponent vectors. Subtracting those
weights and using an offset compresses the cost table to residuals 0..5 in the
original m243 family, or 0..6 after further minimization. A 4-bit guard and
5-bit stride suffice, rather than the original 10-bit stride.

## Verified work
* FamilyMask: mixed-radix rank, selected bits and complementary ranks.
* FamilyGuard: packed complement sum soundness.
* FamilyWord: logarithmic-depth packed conversion and reversal, geometric
  guard construction, equality to the list-based checker.
* FamilyFactor: divisor factorization completeness and strict interior ranks.
* FamilyWeighted: generic weighted bounds for all proper factor pairs.
All the listed generic theorems passed Lean 4.33.1 with only the standard
axioms; logs are included. No use of native_decide or untrusted axioms.

## Measured ordinary exact checks
The m243 B30 60–65 recursion has 2,004 exact rows and 348,174 splits; the
largest shared family has 27,648 coordinate slots, 1,242 exact rows and
319,177 proper multiplicative splits (638,354 ordered splits). Packing
compresses those into 1,242 guard checks. Original packed Python replay
~0.59 s; weighted residual replay ~0.30 s, verified same inequalities.
The helper independently audited the original family and identified the
recursive mask proof. Minimization while preserving every split cut
mod-dependent slots from 20,626 to 7,408 (m243) and 7,527 to 3,353 (m27).
These are exact arithmetic checks, not complete Lean proof of the target
range. The generic modular bound has separately been verified for m27 B30.

Scripts expect the original intcomplexity project layout and reconstruction
data from the sibling packed-modular archive. The minimized JSON data
contains factors, radices, weights, exact row indices/costs and residuals.

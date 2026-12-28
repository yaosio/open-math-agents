# Verified modulus-243 periodic upper envelope
Lean 4.33.1 verified the universal bound PackedPeriodic.bound with only
propext, Classical.choice, Quot.sound. This is a complete local
kernel proof of the modular envelope, not yet an LTS submission or proof
of the exponent range 60–65. Its 528 finite cost-pair inequalities
(a,b in 1..32, a≤b) are certified via packed cyclic residue groups.
The 21 shared-data modules were compiled once; 69 independent small batches
were checked, two parallel processes from opposite ends. All 69 batch
modules passed. The final root passed in 6.897 s. This replaced the
monolithic check that ran out of memory; there is no need to repeat it.

lean-source-and-logs.tar.gz contains all Lean source and successful logs,
not .olean binaries. Extract locally and compile in the order of the first
21 names in build-list.txt, then every name in batch-list.txt, and
finally Prepared243RootBatchedCorrect.lean, including the extracted
directory and pinned Mathlib libraries on LEAN_PATH. The combined source
can also be regenerated from the archived scripts and exact periodic data.
The final root uses the corrected wrapper (namespaced imports, explicit
upper bound for interval_cases, zero-cost hypothesis, kernel base check).

Next: use this bound with the already verified weighted divisor checker
and the full exact 60–65 certificate. Upstream reduction for 46–126
passed its official checker, but its merge/eligibility must be checked
before submitting any further leaf or reduction.

# Reusable modulus data proof modules
All 21 shared data modules compiled and produced checked local .olean files:
generic core, 4 vector-definition modules, 6 group proof modules, 4
projection proof modules, 5 equality modules and final common wrapper.
The data proofs are now reused rather than rebuilt for each numeric batch.
This removes the previous memory bottleneck in shared data verification.
One 122-pair numerical module still exceeded memory; split the 528 exact
pairs into 69 independent batches, at most 10 pairs each, with fewer pairs
for dense middle costs. Every batch imports the verified common data
module. The final root combines all batches and applies PeriodicMasked.bound.
This is a local replay strategy, not an official single-file proof.
The logs are the successful shared-data module checks. Reproduce with
genpreparedperiodic.py, splitprepared.py, splitprepared_smallbatches.py
and pinned Lean 4.33.1/Mathlib, using sequential Lean -o on build-list
first for the 21 data modules, then batch-list, and then the final root.

A separate normalized-cofactor residue experiment was checked in ordinary
arithmetic for moduli 27, 81, 243; it removed zero additional exact rows of
the 60–65 proof DAG. We did not pursue it.

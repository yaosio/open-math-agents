# Concrete kernel checks and verified table lookup

FamilyExample.lean is generated reproducibly by genfamilyexample.py. Lean
4.33.1 verified forward and reverse stride conversion, all 1,242 family
comparisons, and the generic factor coverage and weighted-sum soundness
theorems in 55.927 s. The concrete comparison theorem uses only propext.
The table's bounds themselves still need certification for the target
exponents 60–65; this is not a completed range proof.

FamilyCompact.check_sound proves the same weighted bound using direct
digit extraction from one compact residual word rather than an explicit
list. Its proof kernel accepts only standard axioms.

A second independent helper result: a 3-choice authoritative cuckoo table
fits all 2,004 claims in 2,411 positions, average 1.731 exact-key probes
(830 first, 883 second, 291 third). The hashes are untrusted hints;
lookup verifies the stored key and threshold and its soundness is
Lean-checked in AuthoritativeLookup.lean (propext, Quot.sound).
Use the authoritative decoded rows in the global validation and
well-founded induction, so no trust in the generator or hash placement is
necessary. No need to serialize per-row dependency lists. For m243B30,
only 768 distinct noncheap keys are needed in remaining additive and
nonfamily multiplication splits when original threshold witnesses are used.

Reconstruct with gzip -d and original project directory layout.

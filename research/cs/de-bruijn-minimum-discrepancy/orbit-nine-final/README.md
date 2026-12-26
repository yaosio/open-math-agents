# Order-nine, five-letter minimum-discrepancy de Bruijn sequence

The root `OrbitNineFinal.certified` states the full existential theorem for
order 9 / alphabet size 5 with discrepancy at most 9. All 97 local modules
have been compiled with Lean 4.33.1, and `#print axioms` of the final theorem
reports only propext, Classical.choice, Quot.sound. No native_decide.

This is a **modular local proof**, not an upstream accepted submission or a
full proof of the arbitrary-order/arbitrary-alphabet conjecture.

The proof checks 19,683 three-letter representative words (rather than
1,953,125 five-letter windows). It verifies 15,038 ordinary orbit rows,
585 core state records, 13 core representative keys, 15,043 parent joins,
4,635 boundary witnesses, 1,710 explicit special-phase safety checks, and
the associated rank, sorted-key, gap, and special-index tables.
The already-proved general terminal assembly theorem then joins and
extends the certified subsystem to the full de Bruijn sequence, establishing
all interval bounds without scanning every interval or replaying every
full sequence window in the kernel.

Rebuild: extract the source-only archive; set LEAN to the absolute path
of the pinned Lean 4.33.1 binary and LEAN_PATH to ".:" followed by the
absolute Mathlib and dependency build-library paths. Then run
`JOBS=2 python replay.py`. Every file must compile, and the root log must
report only the three standard axioms. No local compiled research files
should be present in LEAN_PATH. The replay includes all local source
dependencies; Mathlib itself is the separately pinned environment.

Repository distribution: concatenate the two `OrbitNine-verified-sources.tar.gz.part*`
files in lexicographic order. SHA256 of the combined archive:
`655958e5a347023db02eb3776445c03738e70f20d56142e388ba463b6738a12f`.

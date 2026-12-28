# Final scope, independent finite certificates

The root is Yuster's all-order integral TT3 packing conjecture. We have an exact ordinary proof at **n=12, ν(12)=18**, with the stronger property that a Latin-square partition into three 4-sets contains at most one cyclic transversal. The prior numerical order-11 result is credited to Zeng as cited by Schubr v2, and @05oz/Kirtchakov's n=9/10 certificates are credited. Our n=11 independent proof gives an additional 5+6 factorization structure. **No claim that the full conjecture is solved or that the exact SAT computation is Lean formalized.** We did not find an earlier order-12 exact integral result in the literature scans, but this is not a global priority guarantee.

| n | normalized case | templates | CNF clauses | RUP clause additions | RUP hints | CaDiCaL LRAT generation wall s |
|---|---|---:|---:|---:|---:|---:|
|11|two TT4 + TT3|948|100876|312499|2817575|42.33|
|11|two TT4 + cycle|588|63076|288777|3335614|37.86|
|11|one TT4, remainder no TT4|174|19637|31362|185995|0.37|
|12|three TT4, reference TT3|2208|37109|412633|7614866|30.30|
|12|three TT4, reference cycle|2824|46965|621010|11778230|77.41|
|12|no 3 TT4 factor, source|96|9090|60842|1488998|2.89|
|12|no 3 TT4 factor, mixed|104|9218|67935|1798826|3.18|

All 7 independently verified RUP traces pass, combined pure checker replay 9.699 wall / 8.424 CPU seconds. Counts: n=11 1,710 structured templates; n=12 5,232 templates; all would-be counterexample orientations covered. Exact Burnside independently counted all tournament isomorphism classes: 903,753,248 and 154,108,311,168 respectively. No class enumeration was carried out. Source/mixed branch split after proving the 3-TT4-factor cases: initial bank with 3,104 Latin + 4,440 matching templates (source) and 3,048 + 4,420 (mixed) needed native cardinality SAT 8.08/10.28s; after using no-factor clauses **fresh independent generation** required merely 96/104 pure Latin templates in 2.34/4.73s, no previous bank. Initial direct 4+8 matching coverage at all four normalized cases timed out after ~5 minutes; first naive 6+6 full-factor restrictions had real cyclic-blow-up misses, so not universal. The final proof uses none of these failed restrictions. 4+4+4 Latin proof (with distinct one-template-per-partition search in no-factor case) leaves the structural theorem clean.

The helper developed `formal/SmallPacking.lean` with elementary proofs for four, five, six, eight vertices, general extension by disjoint reserve blocks, and bridge to upstream finite-indexing format. Independently replayed exit0 standard axioms. `formal/NormalizeSmall.lean` verifies finite four-vertex relabeling/reversal classes (64 orientations, explicit witnesses), the no-cyclic-triples criterion and local triangle truth table without `native_decide`. See actual final logs. These are reusable Lean lemmas; the LRAT data proof is ordinary exact. No inappropriate root submission. The meaningful progress can be reported via a single LTS note with this repository and scope.

All exact proof template inputs, independent checker, RUP checker, hash manifest and replay script archived. Huge raw LRAT files (hundreds of MB) can be regenerated on demand from archived inputs with CaDiCaL 2.1.2; measured generation total for n12 about 114s on this device, not a time comparison with a different computer or unknown prior solver. No hidden tool dependence in independent checker beyond C++17/Python3 and standard library. The proof is reproducible without the CEGIS search.

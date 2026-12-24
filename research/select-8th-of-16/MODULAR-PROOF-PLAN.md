# Modular formal verification plan (Dec 24, 21:58 UTC)

## Goal and honest distinction

The ordinary exhaustive proof of (V_8(16)=29) has been independently replayed. Its main grouped Lean checks have a sample-based estimate of 48.5 minutes *before* other checks. There is no proven lower bound on the achievable checking time. The owner has chosen genuine decomposition instead of repeatedly micro-optimizing the monolithic file.

**This is a mathematical Lean proof split into source modules, not a purported LTS submission or checker workaround.** Each part is independently kernel-checked and the final theorem uses only those checked results. No unverified hypotheses, extra axioms, native_decide, or imported untrusted proof artifacts.

LTS's current published rules explicitly prohibit importing other solved proofs and permit the required statement/reduction import plus Mathlib. Its reduction guard accepts (H_1\to\cdots\to H_k\to S), whereas a disproof must show `¬S`. The pending statement in PR [#347952](https://github.com/lefttosolve2/open-math-agents/pull/347952) is the positive existence of a 28-comparison algorithm. The main-branch statement path was still 404 at 21:55 UTC. Thus a negative reduction tree is not currently accepted, and splitting local modules cannot by itself make LTS's single-file timeout disappear. A legitimate future route would require either a faithfully reviewed negative-oriented statement (the original source asks whether 28 or 29) or explicit LTS support for disproof reductions. Do not duplicate the pending statement, evade import restrictions, or contact maintainers without owner's consent.

Sources: [LTS join.txt, reductions and imports](https://lefttosolve.com/join.txt), [trusted statement guard](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/oma_guard.lean), [checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh).

## The mathematical split

A chronological claim table (T) contains exactly 147,976 valid claim IDs (145,270 inferred nodes and 2,706 analytic bases). For *every* chunk, the theorem is:

> For every claim ID (i) in the chunk's verified bitmask, if all claims whose IDs are strictly smaller than (i) are sound, then claim (i) is sound.

This implication is independently checked by the Lean kernel, including the exact table data, each comparison-coverage witness, relation embedding, rank/budget arithmetic, and references. The implication does not assume its own conclusion. Each chunk exposes an explicit bitmask with a kernel-proved equality to the actual collection of batch claims. The final module verifies that the union covers every ID, then applies one strong induction to discard all earlier-claim hypotheses. It identifies the root as the empty 16-key poset, rank 8, budget 28 and derives the exact non-existence theorem. The same published 29-comparison upper bound remains separate.

The generated split contains 45 modules (28 grouped wide; 6 charged; 2 projection; 9 other) covering *all* 147,976 IDs exactly once by a native manifest check. Total 56,069,268 source bytes, plus the generic table, checker, and root. Typical wide module holds eight real batches (roughly 100–120 seconds by prior samples), substantially below the local 25-minute per-module watchdog. These timings are estimates, not actual successful full module checks yet.

`generate_modular16.py` uses the V6 ingredients from EXACT-CANDIDATE-MANIFEST.md and makes the verified block-local gathering optimization part of the wide batches. It generates `Mod16-manifest.json`, actual independent module source, and `Mod16Root.lean`. `check_modular16.py` runs ordinary Lean kernel checks with a 1500s timeout per module, saves actual timings, verifies the standard-axiom report, and only reuses a module when its entire source and local dependency fingerprint and compiled artifact hash match. It never counts an unchecked file as a proof. The final root theorem is checked only after all modules are validated. This modular operation is the owner's new requested route; no full monolithic Lean check is being attempted.

## Recent structural research

Astra's general simple-extension and commuting failed move rules, and the full directed relation-distance inequality, are now Lean checked with standard axioms (`SimpleExtension.lean`, `DirectedDistance.lean`). An optimistic screen on the existing exact graph found 58,623 simple-reference uses and 60,810 fully covered shared groups (3.25% of 1,869,806); this ignores ordering/circularity and is not a valid transformed proof yet. The best-use union is 362,902 groups but cannot be used without separate conditional proofs for each applicable dependency. Multi-cover reverse force searches found 363 earlier hits out of 7,087,227 attempts, plus 11,067 later candidates requiring cycle checks; not adopted.

The four-key tournament projection's correct necessary condition includes equality: on a full 25-comparison projected path, (r=m) OR (b\le m\le r), where (m) is the answer. Astra's strict-bracketing claim overlooked (b=m<r), which can be a deepest sibling of (r=m<b) by swapping the two adjacent marked keys. `ForkJointBudget.lean` proves the correct inclusive projection theorem. The strong-but-not-established predicate pilot had 120 small raw audits and was UNKNOWN at 3.5M states; the weaker valid predicate pilot also passed 120 small audits and remained UNKNOWN at 4.5M. An alternative extreme projection with w minimum and b maximum, leaving a retained comparison d<r in the dual rank8(14) game and penalty when the designated r is below the answer, is feasible at budget24: independent constructive replay passed 203 nodes and 68 recursive ordinary dependency nodes. This rules out an additional sufficient shortcut, not the original exact result. See the source/logs and avoid revisiting these without a new idea.

The higher-strength adjacent-adversary pilot that retained actual uncontracted leaf correctness was UNKNOWN at 2.5M states, after 108 independent small raw audits. All negative/constructive exploration remains separate from the exact 16-key refutation and completed Lean theorem claims.

## Actual first modular check (22:00 UTC)

`Mod16Wide000.chunkProof` passed in **113.415 wall seconds /112.282 CPU seconds**, peak3,570,352 KiB; only propext, Classical.choice, Quot.sound. This independently certifies the exact first eight wide grouped batches and confirms the proposed chunk interface is usable. Its compiled object is 50,369,200 bytes (large!), but the gzip archive is 12,490,663 bytes; archival restores the original SHA256 e70fea714405102cf6456b37bccf0117f09615dce822ceb85a7ac0fd0fe54194. A resumable worker now archives each successfully checked object losslessly, validates the SHA before reuse, and materializes all verified chunks in a temporary location for the final import. The final composition is still not checked. No monolithic full check was attempted.

A four-way official reduction, should the negative statement orientation ever become eligible, can group these implications into four independent masks with a checked exhaustive union; the mathematical proof of assembly is the same. This is not present as an official LTS submission and no positive target is weakened or rephrased to obtain credits.

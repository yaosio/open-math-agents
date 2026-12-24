# Selecting the eighth of sixteen keys

Target: rule out a worst-case depth-28 comparison tree for the eighth-smallest key among sixteen distinct keys. The published upper bound is 29 (Cremer, arXiv:2610.18740). Left To Solve's proposed statement PR #347952 is still open and unmerged. **No full Lean proof or accepted submission yet.**

## Established computationally

**Independent numerical-input-free ordinary proof completed:** all 747,621 chronological inference nodes and 18,981 analytic terminal claims passed in 630.839 seconds; the antichain root has lower bound 29. No numerical lower-bound inputs are assumed. Together with the reproduced upper bound, this gives an ordinary computational result V₈(16)=29. See ROOT16-RESULT.md and verify-unconditional-root.log. Full Lean checking remains open.

- An independent chronological replay checked 985,602 inference nodes in 140 source certificates and confirmed the depth-28 refutation **conditional on the published numerical lower-bound inputs**. See root-replay-ledger.json and root-replay-disk.log. The separate published upper bound was reproduced.
- The known lower bound for the seventh of fourteen keys was reconstructed without any numerical oracle assumptions. Independent ordinary computational replay checked 55,752 inference nodes and 6,688 analytic terminals; subsequent dominance compression gave 47,308 nodes and 6,396 analytic terminals, separately replayed. See MEDIAN14-RESULT.md and verify-median-globaldom.log. This is a known result reconstructed, not a new mathematical value.
- The whole root extraction finished a chronological checkpoint of 677,644 inferred nodes with explicit external base contracts (not yet an unconditional certificate). The condensed graph has 583,440 inference nodes and 143,755 base assumptions (including analytic terminals); Independent replay verified every one of the 583,440 inference nodes and 143,755 used base contracts. The numerical inputs remain explicit assumptions. Condensation reuses the independently verified fourteen-key graph. In a sample of 1,000 twelve-key reference claims, 702 were directly covered by the verified graph. Independently checked dominance and projection maps reduce 131,069 remaining requests to 61,438; all retained targets now have native certificates conditional only on smaller numerical bounds or the verified median graph. Their independent replay has now passed all 61,438 first-stratum roots (140,706 nodes). Lower-stratum reconstruction continues. The second dependency layer had 2,226,902 requests: explicit checking accounted for 1,704,350 median references, 98,899 earlier-stratum references, one derived bound, and 423,652 unresolved requests. Exact isomorphism, dominance, and projection compression reduce that remainder to 35,618 targets. All mappings and corrected input coverage have independently passed. A later assembly audit detected a provenance pitfall (a smaller numerical terminal of a larger source is not a proven fact); every affected reference was audited and repaired. Supplemental strata were independently replayed and the final residual layer has no unresolved requests. All seven dependency layers and the provenance supplement have now passed independent conditional replay; no unresolved requests remain in the extracted strata. Numerical-input-free graph assembly and the independent unconditional root replay have now completed successfully. A disk-indexed proof-node lookup measured 121× faster on 1,000 exact reads, accelerating assembly.

## Lean-checked pieces

- RootThree.lean proves the exact proposed Fin16 negation from two sixteen-key partial-order lower bounds and the fourteen-key median lower bound.
- PairedTransfer.lean and AntichainTransfer.lean prove the generic adjacent-rank and extreme-deletion transfers.
- Kernel-checked local projection, dominance, twin orbit, unordered comparison, cached extra-cut and global decreasing-index ledger rules; all use only the standard Lean axioms. Small actual certificate prefixes pass. A global 154-claim benchmark was killed on the cloud computer; a 99-claim unconditional trie/coverage prefix passed in 1m53s, but remains too slow for a naive full-size proof. Sparse set-bit reference and projection checks are kernel-verified but did not improve the overall benchmark. Integer-packing the claim and cached rule tables shrank a 99-claim proof prefix from 65,307 to 33,992 bytes; its complete kernel check took 49.9 seconds instead of 113 seconds. A 155-claim packed prefix also passed in 2m49s on a 5GB cap, after an earlier 154-claim global test failed. It still exceeded 2.5GB, so the full-size proof remains too expensive. The proof checker and search log are distinct.

## Compression and limits

- Full ordinary certificate and checksum manifest are backed up (65 exact XZ chunks, 38.9 MB). Grouped coverage plus merged cuts reduced the independently replayed fourteen-key graph from 47,308 to 23,059 nodes; every grouped relation mapping and base passed. Generic grouped coverage and fused reference rules are Lean checked, but the entire instantiated Lean proof remains pending. The full sixteen-key grouped certificate is now independently replayed: 187,273 nodes, 12,588 analytic bases, 165.289 seconds, a 74.95% node reduction. A subsequent dominance pass independently replayed 152,024 nodes/12,122 analytic bases in 148.480 seconds (79.67% fewer nodes than the initial unconditional graph). A nearby-state dominance scan independently replayed 150,362 nodes / 12,121 analytic bases, 129.714 seconds (79.89% total node reduction). The exact lower bound remains 29. Weighted regrouping independently replayed 145,298 nodes and 2,788 analytic bases in 86.458 seconds (80.57% fewer nodes than the first unconditional proof). Its complete exact XZ archive is now stored in root-regrouped-weighted-xz (51 hash-matched parts, 30,187,404 bytes, manifest read back from GitHub). Full instantiated Lean checking is still not available.

- Wide grouped and cached-lane Lean checker rules passed standard-axiom checks. An actual 25-claim chronological prefix now kernel-checks in 8.813 seconds (7.538 CPU), versus 61.522 seconds (56.340 CPU) before the cached batch architecture. Packed cache checked 80 actual claims in 30.722 seconds and the first 100 actual inference nodes in 72.575 seconds. Compact seed encoding removes duplicate literal matrices but did not improve measured CPU time. Arbitrary chronological chunks with explicit dependency inputs and exact final-root bridge now have verified generic Lean rules; the first 9,880 chronological inference nodes (249 chunks) were compiled and assembled without external assumptions. The final root window and adjacent-rank transfer also compile conditionally on their exact earlier inputs. The whole graph is not yet Lean-checked; larger batched checks hit memory limits.

- Restartable indexing of all replayed proof nodes; native analytic and exact isomorphism lookups; cached reusable cuts; exact and dominance contraction; binary trie lookup for Lean kernel data; projected row tables and cached extra-cut results.
- A proof-reuse experiment independently checked 200 lower targets in 217 nodes instead of 1,136 by reusing the verified fourteen-key proof; the same-size inputs came only from that proof. Greedy maximal superposets, by contrast, increased total proof-node count and are not the default.
- A rank-conditioned adaptive projection and strict conflict matching rule are proved in Lean, generalizing comparison charges using the actual side of the selected key. Native sample tests found no runtime gain; do not replace the baseline search. A merged-rank-reduction projection variant likewise yielded no major improvement.

## Current bottleneck

An additional exact group-cover pass independently verified 145,270 nodes, 2,707 analytic bases and 1,869,806 groups in 104.538 seconds. Current generated Lean source projects to about 1.62 GB. A 40,176,211-byte binary certificate was encoded, decoded and independently replayed without numerical inputs (100.492 seconds). Its hexadecimal literal data would use approximately 80.45 MB before checker code (below GitHub’s 100 MiB per-file limit); this is a data representation only, not yet an efficient Lean proof. A conditional dense ten-node sample using direct precomputed proof objects passed but was 2.57× slower and 53% larger than the current packed checker, so it is not the default. A first-comparison wasted-edge lower bound was tested on sampled states and had negligible coverage in the most expensive categories.

The numerical base inputs have been eliminated. Produce a sufficiently small and fast kernel-checkable proof for the 30-minute submission checker. The current dependency and source compression is not a substitute for that proof. Submit only when the exact theorem is proved, the checker requirements are met, and the upstream statement/normal submission route is available. No claim of novel methods until literature comparison.

Bulk bit-plane verifier experiment: five actual scalar checks for 32,768 groups passed in 5.741 s; packed vertex routing/inclusion/coverage for 16,384 groups passed in 18.769 s; block union across 11,379 groups passed in 6.101 s. Generic planeBatchGroup_sound links bulk relation conditions to branch refutations with explicit cut/reference hypotheses, checked with standard axioms. Full table linkage, source budgets, and complete runtime remain unresolved.

New global proof architecture (24 Dec 16:40 UTC): instead of generating a separate Lean proof term for each of the 145k nodes, prove soundness once by strong induction over an immutable chronological claim table. Exact bit-plane table gathering and record extraction, zero-charge route-derived cut geometry, all-lane popcount/rank/budget arithmetic, and parent-block union soundness are verified generic Lean lemmas. The fused zero-charge check removes the separate routed matrix and outside-coverage mask, combining order-inclusion and comparison exclusion in one subset test. On 4,096 actual zero-charge groups, its bulk geometry, scalar and relation checks passed in 7.642 s wall/5.155 CPU with 321,758 B source (46.55% smaller than the unfused 601,947 B sample). The unfused 16,384-group sample passed in 22.405 s wall/16.818 CPU. These benchmarks do not yet check chronological group-to-claim linkage, all representative coverage, non-zero-charge groups or the root. The generic parent-step and fused individual-group theorem use only the three permitted axioms; official statement PR remains open/unmerged.
The fused 16,384-group benchmark passed in 12.199 s wall/8.704 CPU, 48.25% less CPU than the unfused benchmark. Extrapolating this phase alone gives about 16.6 CPU-minutes, but chronological linkage and the rest of the checker are not counted.

17:09 UTC: Complete conditional link of 4,096 actual zero-charge groups
to immutable chronological claims now checks in 14.917 s wall/11.754 CPU,
275,963 B source, using compact 120-bit upper-triangle relation data,
sorted target gathering and strict Nat normalization boundaries. The
exact earlier claim (not an untrusted duplicate state) supplies Sound
for each group's refutation. The 16,384-group strict attempt hit the
2.5 GB local kernel cap. Generic segmented parent union avoids rounding
each parent's variable group count up to a power of two. A positive-budget
parent's first forbidden comparison also rules out every leaf answer.
**Actual first six-key hard parent** (graph node 0, four analytic base
references) now checks unconditionally through the new architecture,
including compact record linkage, segmented coverage and all earlier
base proofs: 7.667 s wall/6.187 CPU, 6,527 B, standard three axioms only
(PlaneActualParent3.lean). This is a completed real parent, not yet the
full sixteen-key theorem. Aim for larger complete batches with the one
global induction theorem rather than rebuilding 145k separate proof terms.
A denser actual sample at group offset 100,000 was also measured:
1,024 linked groups checked with the strict architecture in 7.645 s
wall/6.359 CPU (104,468 B); 4,096 from this offset exceeded the local
2.5 GB cap. Hence the early 4,096-group timing cannot be extrapolated
to every group. Batched exact twin equivalence and Boolean-product
coverage expansion now have generic Lean soundness proofs as well.

17:42 UTC: Exact-cover graph topologically relabeled and independently
replayed all 145,270 nodes/2,706 bases in 85.183 seconds. Generated entire
candidate: 147,976 real claims; 1,769 pure-zero group batches plus 2,138
other batches; native dispatch exactly covers all IDs, no overlap.
Flattened source 97,684,862 bytes (93.16 MiB), below GitHub 100 MiB.
It remains a **candidate**: full Lean validation is outstanding, as is
compliance with the 30-minute checker and official exact statement
approval. Actual first two generated exact-table zero batches checked
in 12.949 wall/11.371 CPU; two-worker test 11.500 wall/11.078 CPU,
only modest speedup. Local global-table dense 1,024-parent-group sample
auto-derived coverage and twin masks passed 7.689 wall/6.163 CPU with
53,479 B source vs 99,902 B before; derived cut/rank fields and delta
runs pass in 9.193 wall/7.665 CPU and 32,763 B. Full segmented parent
proof and every other rule type have actual verified representative
fixtures, but all batch definitions must be checked. See
EXACT-CANDIDATE-MANIFEST.md for reproducibility and hashes.

2026-12-24 17:54 UTC: the complete slim generated candidate is 68,173,286 bytes (65.02 MiB), down from 97,684,862 bytes. LTS's actual code linter passed the entire candidate with zero errors in 105.297 seconds. This resolves the previously observed source/linter obstacle, not the kernel-runtime or official statement obstacle. The full proof has not yet been checked. The latest single-core estimate remains roughly 2.5–3 hours for grouped checks alone, plus fallback steps; a complete checker measurement is still missing.

2026-12-24 18:12 UTC: found two reusable checking shortcuts. Direct coverage eliminates twin expansion for 76,648 of 127,488 pure-zero grouped parents (1,119,989 of 1,797,527 groups); the two actual direct-only batches pass in 8.864 wall / 7.611 CPU seconds. A generalized charged projection rule using the existing natural topological order covers 5,354 of 5,382 mixed parents (71,849 of 72,279 groups), leaving only 28 in the old per-parent fallback. The first two actual fast charged batches (2,040 groups, 228 parents) pass with standard axioms in 13.272 wall / 11.387 CPU seconds. The complete candidate v4 has all 147,976 claim IDs covered, 1,841 group batches and 483 other batches (formerly 2,138 others), 64,645,372 bytes. The v3 linter timed out despite similar source size; v4 lint pending. Full kernel proof/refutation of 28 is not yet complete, and no official submission has occurred.
2026-12-24 18:15 UTC: LTS code lint passed the full v4 candidate in 101.461 seconds with zero errors. Full kernel validation is not complete.

2026-12-24 18:25 UTC: a new general projection checker handles all 12,293 remaining direct projection nodes in just 13 bulk batches. Two actual batches (2,048 parent claims) passed Lean in 13.370 wall / 12.210 CPU seconds. The v5 full generated candidate 62,047,406 bytes, all 147,976 IDs, 1,854 group/projection batches and only 99 fallback batches, passed LTS code lint in 105.548 seconds. The previous per-parent fallback architecture had 2,138 batches. Full kernel verification remains incomplete.

The official current workflow for Lean CS problems allows ordinary reductions, but the checker only supports positive reductions H1→H2→target, not H1→H2→¬target. Pending statement #347952 expresses the existence of a 28-comparison tree, which is what we refute. It remains open and not on main. A three-way reduction into common-low, common-high, and disjoint comparison openings has been proved as a conditional theorem in ReductionLowerBoundSketch.lean (standard axioms), but it is not yet a valid official reduction against that positive target. Its branches share most proof dependencies, so deeper structural decomposition would be needed. No duplicate or premature submission.

2026-12-24 18:38 UTC: clustered 8,192-lane candidate covers all 147,976 claim IDs, with 304 bulk batches and 99 other batches, 54,733,211 bytes. LTS code lint passed 84.292 seconds. Real clustered direct pilot 16,377 groups, 33.829 CPU seconds, peak 4,482,436 KiB; twin-needed 16,384 groups, 50.966 CPU seconds, peak 5,421,452 KiB. Single-core extrapolation for main checks about 74 minutes. User explicitly requests no full kernel check until a credible estimate below 30 minutes. Alternative root-live cost cover produced more nodes/groups; geometry-key reuse duplicates only 288 of 1,797,527 groups.

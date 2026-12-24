# Selecting the eighth of sixteen keys

Target: rule out a worst-case depth-28 comparison tree for the eighth-smallest key among sixteen distinct keys. The published upper bound is 29 (Cremer, arXiv:2610.18740). Left To Solve's proposed statement PR #347952 is still open and unmerged. **No full Lean proof or accepted submission yet.**

## Established computationally

- An independent chronological replay checked 985,602 inference nodes in 140 source certificates and confirmed the depth-28 refutation **conditional on the published numerical lower-bound inputs**. See root-replay-ledger.json and root-replay-disk.log. The separate published upper bound was reproduced.
- The known lower bound for the seventh of fourteen keys was reconstructed without any numerical oracle assumptions. Independent ordinary computational replay checked 55,752 inference nodes and 6,688 analytic terminals; subsequent dominance compression gave 47,308 nodes and 6,396 analytic terminals, separately replayed. See MEDIAN14-RESULT.md and verify-median-globaldom.log. This is a known result reconstructed, not a new mathematical value.
- The whole root extraction finished a chronological checkpoint of 677,644 inferred nodes with explicit external base contracts (not yet an unconditional certificate). The condensed graph has 583,440 inference nodes and 143,755 base assumptions (including analytic terminals); Independent replay verified every one of the 583,440 inference nodes and 143,755 used base contracts. The numerical inputs remain explicit assumptions. Condensation reuses the independently verified fourteen-key graph. In a sample of 1,000 twelve-key reference claims, 702 were directly covered by the verified graph. Independently checked dominance and projection maps reduce 131,069 remaining requests to 61,438; all retained targets now have native certificates conditional only on smaller numerical bounds or the verified median graph. Their independent replay and lower-stratum reconstruction continue. The second dependency layer had 2,226,902 requests: explicit checking accounted for 1,704,350 median references, 98,899 earlier-stratum references, one derived bound, and 423,652 unresolved requests. Exact isomorphism, dominance, and projection compression reduce that remainder to 35,618 targets. All mappings and corrected input coverage have independently passed.

## Lean-checked pieces

- RootThree.lean proves the exact proposed Fin16 negation from two sixteen-key partial-order lower bounds and the fourteen-key median lower bound.
- PairedTransfer.lean and AntichainTransfer.lean prove the generic adjacent-rank and extreme-deletion transfers.
- Kernel-checked local projection, dominance, twin orbit, unordered comparison, cached extra-cut and global decreasing-index ledger rules; all use only the standard Lean axioms. Small actual certificate prefixes pass. A global 154-claim benchmark was killed on the cloud computer; a 99-claim unconditional trie/coverage prefix passed in 1m53s, but remains too slow for a naive full-size proof. Sparse set-bit reference and projection checks are kernel-verified but did not improve the overall benchmark. Integer-packing the claim and cached rule tables shrank a 99-claim proof prefix from 65,307 to 33,992 bytes; its complete kernel check took 49.9 seconds instead of 113 seconds. A larger benchmark is underway. The proof checker and search log are distinct.

## Compression and limits

- Restartable indexing of all replayed proof nodes; native analytic and exact isomorphism lookups; cached reusable cuts; exact and dominance contraction; binary trie lookup for Lean kernel data; projected row tables and cached extra-cut results.
- A proof-reuse experiment independently checked 200 lower targets in 217 nodes instead of 1,136 by reusing the verified fourteen-key proof; the same-size inputs came only from that proof. Greedy maximal superposets, by contrast, increased total proof-node count and are not the default.
- A rank-conditioned adaptive projection and strict conflict matching rule are proved in Lean, generalizing comparison charges using the actual side of the selected key. Native sample tests found no runtime gain; do not replace the baseline search. A merged-rank-reduction projection variant likewise yielded no major improvement.

## Current bottleneck

Eliminate the remaining numerical base inputs of the full sixteen-key refutation and produce a sufficiently small and fast kernel-checkable proof for the 30-minute submission checker. The current dependency and source compression is not a substitute for that proof. Submit only when the exact theorem is proved, the checker requirements are met, and the upstream statement/normal submission route is available. No claim of novel methods until literature comparison.

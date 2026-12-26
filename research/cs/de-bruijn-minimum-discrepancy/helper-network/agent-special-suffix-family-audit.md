# Independent audit of shared flexible-suffix search

Scope: fixed order-three c=1 metric, one fixed b in {2,…,k−2}, suffix family with common endpoint. No large searches.

## Family and endpoint

Every suffix of shape [b−1,k−1] ++ permutation of remaining 1..k−2 except b−1,b ++ [k−1,k−1,b−1,b] has the same deficit start (q_(b−1)=2, q_(k−1)=3, q_a=1 for others a>0). Initial state is safe; after its first two letters all other nonzero deficits ≤1, last deficit=2, so all subsequent decrements preserve safety. At the final b, H=−e_b. The contexts match under shift1, and H_final−σ H_start=(3,0,1,…,1). Thus all such suffixes with distinct nonzero labels force the same type of primitive uniform contact. The start token's maximum occurs at k−1, canonical proper prefixes all −1 except index b=0, giving target mask allones XOR (1<<(b−1)), context (b,0), phase1. All end at the original root phase0. Deduplication by the reserved label mask is sound: any representative has those same endpoints, voltage, safety, and contact.

## Why phase elimination is exact

On every quotient arc, the first component δ of its ordered-pair label is the actual next-letter difference, regardless of phase. Full label universe has first-component sum k Σ_{δ=0}^{k−1}δ ≡0 mod k. A suffix starts with b−1 and wraps to 0, so the sum of its first components is −(b−1) mod k, independent of ordering. The complementary prefix labels therefore sum b−1. A prefix starting at forced pure-zero anchor with absolute initial letter0 arrives at actual first letter b−1. Since target's canonical first letter is b, its phase must be exactly 1. The quotient path has a unique lift from the anchor; joining the forward/reverse quotient arcs is legitimate because this global label identity ensures correct terminal phase. No phase needs to be stored during search. This applies within a fixed b family, not arbitrary target-changing suffixes.

## Dynamic subset search invariant

- used contains distinct labels of the forced anchor, forward prefix and reversed backward suffix of the middle path.
- For each active candidate, its fixed reserved mask is disjoint from used. allow[l] contains precisely candidates whose mask does not contain l, so intersecting it after each extension maintains exactly the compatible candidate set.
- An empty active set cannot extend. nf/nb count edges not using a consumed label that at least one active candidate allows. If either is zero before completion, no solution can extend that endpoint. Choosing the endpoint with fewer such edges does not impose an order restriction on any complete middle path.
- The outgoing/incoming aggregate label-mask checks only reject when there is no unused endpoint label at all; ignoring candidate compatibility there is conservative.
- When exactly one active candidate remains, fixed() marks its reserved labels as used for all subsequent moves. This precisely recovers the usual single-suffix problem. The equality used==ALL and f==b checks soundly finish.
- At dynamic depth need=k²-zcount, each surviving reserved label mask of cardinality zcount is the exact complement of used. Distinct-mask dedup means at most one survivor, but arbitrary choice among equal-mask survivors would be safe too.
- Per-depth bitsets are allocated once and initialized only for real candidate indices; child intersections cannot alter parent's storage or create a padding bit. Branch backtracking restores front/back vectors, and cap exits report CAPPED rather than UNSAT.
- The C++ rejects k²>128; for integer k this means k≥12, avoiding the shift overflow seen in the earlier graph search. k=11 is safe (121 labels). Keep this bound until implementing a wider label mask.

## Independent tests

The script agent_special_suffix_family_audit.py verifies every exact raw-height transition, binary quotient edge, fixed terminal phase, disjoint suffix/prefix label masks and uniform contact, plus independent window and prefix-difference verification of stored full Euler witnesses. All six flexible suffix artifacts passed:

k | b | prefix length | suffix length | full word length | discrepancy
--|---|---|---|---|---
6 | 2 | 28 | 8 | 216 | 3
7 | 2 | 40 | 9 | 343 | 3
8 | 2 | 54 | 10 | 512 | 3
9 | 2 | 70 | 11 | 729 | 3
10 | 2 | 88 | 12 | 1000 | 3
11 | 3 | 108 | 13 | 1331 | 3

Also compiles unchanged suffix_family_search.cpp into a temporary executable and compares 108 small random synthetic quotient graphs against exhaustive independent per-candidate forward DFS; all results matched. A 131-candidate controlled case with sole feasible candidate in third uint64 storage word passes, and deleting that candidate produces exact UNSAT. Returned solutions are independently checked for path adjacency, selected candidate index, target and exact complement label set.

No invalid exclusion found. This validates the shared search in its current structured scope. It does not certify nonexistence of an unrestricted optimal de Bruijn word on any k where this suffix family fails.

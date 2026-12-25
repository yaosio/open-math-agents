# Exact two-parent code recombination

For two independent sets A and B in any conflict graph, make separate
copies of their vertices, adding conflict edges across copies (including
equality of original vertices). The resulting graph is bipartite.
A maximum independent subset of the union is exactly
|A|+|B|-nu, where nu is maximum matching size, by Konig's theorem.
Recover the set by alternating reachability from unmatched vertices.
This is exact and polynomial, even though general maximum independent
set is NP-hard. For Hamming distance, projection resource ownership
makes the cross edges especially cheap to compute.

If |A|=|B|=M and a perfect matching exists, index the matched pairs.
Each size-M independent set uses exactly one endpoint of each pair.
Write x_i=1 for the B endpoint, 0 for A. A cross edge B_i--A_j
forces x_i implies x_j. The selected true set is thus successor-closed
in a directed graph; contract strongly connected components if desired.
A new vertex w outside both parents forces x_i=1 whenever it conflicts
with A_i, and x_i=0 whenever it conflicts with B_i. Feasibility is
equivalent to no forced-true node reaching a forced-false node.
For multiple mutually compatible new vertices, take the unions of both
force sets; pairwise checks of true-closure vs false sets suffice.
This covers all neutral optimal mixtures without enumerating any.
When the implication graph is strongly connected only the pure parents
exist; their direct augmentation tests suffice. The code skips strongly
connected cases on the assumption both parents individually maximal;
that is appropriate for our known maximal baselines, not a generic
negative result for arbitrary parents.

Generalization: delete any chosen set R of matched pairs. The remaining
pairs produce a size M-|R| mixture iff implications on the induced
graph are satisfied. To add |R|+1 mutually compatible outside words,
combine the above exact closure tests on the remaining graph. If the
induced graph is strongly connected, it only mixes trivially, so a
pure-parent repair suffices (when explicitly checked). For one dropped
pair, test all M pair positions, but first reject strong-graph cases.
The implication and deletion tests passed independent exhaustive
binary-choice controls (8000 and 14000 cases respectively; see logs).
One-deletion code checks only outside words, not the case of adding back
a previously dropped endpoint; that case reduces to the neutral
closure test. These are exact tests around chosen parents, not a global
bound or a new code construction.

## Experiments (Dec 25)
- Same-seed translations plus random isometries, exact two-parent max
  matching: 30k on 352 (6.68s), 80k on 76 (1.85s), 15k on 512 (7.71s),
  no gain. Shift stabilizers reduce identical parent sets.
- 2000 each with neutral closure and extra word: 512,352,76 all no gain.
- Diversified 76-word parents by puncturing eight different coordinates
  of the published 9,6,76 code (Laaksonen/Ostergard author data,
  attribution in PRELIMINARY.md); verified distance by scalar Python.
  160,000 parent pairs tested. In ~92% the implication graph was strong
  (only parents); remaining mixtures were tested using reachability,
  over 800 million outside-word feasibility tests in total. No gain.
- 500 two-parent trials on (8,5), one matched-pair sacrifice and two new
  outside words. 35,146 deleted-pair cases strongly connected and
  skipped after pure-parent repair tests; 2,854 nontrivial cases tested
  exactly (186,609,094 outside tests); 38.22s, no gain. Scope is the
  sampled two-parent pairs and one sacrifice, not general repairs.
- Published 9,4,1152 punctures yield four layers of 288 words; conflict
  degrees only 27--33, or 28--32 for last coordinate. Interesting
  candidate pool for exact constructive multipartite search.

Theorems use standard bipartite matching, implication closure, and
vertex connectivity; not a claim of novelty in graph theory.

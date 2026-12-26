# Formal polynomial exceptional-family bound for normalized head edits

The previously ordinary local sparsity argument is now checked in Lean:
`BalancedTailTwisted.sparse_twisted` proves that a mean-one integer
word, with head in [-1,3], tail range width ≤3, and no repairing head
letter in its five-symbol residue word, has at most six nonzero
integer twisted differences. All standard axioms.
Supporting lemmas:
- FreeHeadRunReduction.run_reduction: if a tail has four runs and
  no head repairs it, all its symbols belong to the same adjacent pair.
  Uses the prior exact small-word rules and a strict increasing
  embedding, inserting a third distinct symbol in any of five positions.
- BalancedTail.adjacent_tail/adjacent_changes: mean-one and two adjacent
  integer values imply at most two deviations from 1, at most four
  changes.
- BalancedTailSparse.bounded_changes: combine both via List.destutter,
  sublist/order embedding, and the residue map injectivity within
  width three.
- BalancedChecksum.weighted_twisted/zero_checksum_means_integer:
  position-weighted twisted-difference checksum is
  sum(word)-length(word)*last(word), so zero checksum implies
  integral mean.

The remaining link from a forced orbit to a normalized integer lift
is the mathematical rotation construction described in the earlier
checksum-research/README.md; it is independently exact in the
generator but not yet composed into an all-orbit Lean theorem.
The bound covers absence of a free head at the normalized phase,
not all matching or global connectivity conflicts.

Further independent ordinary census at N=13: 531,435 forced types,
790,357 candidate helpers, 531,288 matched (99.9723%), only 147
unmatched, of which 117 have no helper. Every unmatched necklace in
this exact instance has ≤7 nonzero differences. 46.58s. No general
bound on the matching conflicts is claimed.

Hybrid forest experiment reuses the prior witness on the core,
exceptional paths and boundary. Iteratively add old paths for still
unresolved forced types before reconstructing the remaining
colors/joins using checksum-matched helper reservations. N=8 found
complete terminal subsystem, independent representative checker
passed; pruning yields 4,893 nodes (old pruned witness 5,015),
195,940 states, 4,892 swaps. This is an exact smaller *hybrid*
certificate, not an independent new optimum or a from-scratch
N8 construction. N9 after 8 iterations still has 8 unresolved;
neighborhood expansion, releasing reservations, and leaf recoloring
did not fix the last conflicts. The full earlier N9 Lean proof
remains valid and separate.

# Astra's antichain interval potential — 24 Dec 2026
Astra 6.3 suggested a stronger lower bound on selection leaves: for each ordered partition L,M,U with L and L∪M down-sets and M an antichain, |L|=k−1−2i, |M|=2i+2j+1, |U|=n−k−2j, add binom(i+j,i). The two axes give the published combined Fussenegger–Gabow potential; interior terms can strengthen it.

## Lean verification (standard axioms only)
The formalization uses a particularly simple Pascal injection: add a Boolean word with i true bits and j false bits to every partition, thereby representing its weight. A partition is represented by a three-color labeling monotone along the poset, with no edge wholly in the middle block. If the compared two keys are both in that antichain, pop the first bit and move the pair into the indicated extreme block. Map it into the right child. Otherwise map the unchanged token into the compatible child, choosing left when both orientations are possible. The resulting injection has an explicit left inverse: in a right-child token with both compared keys in the same extreme block, restore both to the middle and prepend the appropriate bit. All count/rank conditions are verified.

- IntervalGeometry.lean: interval geometry and preservation under adding a comparison or moving the middle pair.
- IntervalTokens.lean: exact token rank/count validity and pair move.
- IntervalInjection.lean: finite token universe, maps-to and left inverse, intervalTokens_subadd.
- IntervalLeaf.lean: token uniqueness at any solved leaf, intervalTokens_le_leaves, and intervalTokens_le_two_pow_of_cost for arbitrary finite posets, rank, and pathwise comparison limit.
These are Lean-checked, three standard axioms only. The explicit identity between the token cardinality and the binomial-weight histogram follows by ordinary combinatorial counting of words with fixed number of true/false bits; that numerical identity is not yet Lean-formalized. Do not use the C++ numerical screen as a kernel proof.

## Independent numerical audit
interval_potential.cpp computes the formula from ideals and counts of minimal available keys. It reproduces Astra's five empty-state examples, published R16 opening and the separating example (old 978, new 1032, 10-comparison budget refuted). All integer computations exact. emit_interval_full_input.py reconstructs every grouped parent from the immutable claim table and checks ID/rank/budget against the exact profile.

**Actual existing certificate:** across all 132,870 grouped parent states and 1,869,806 grouped obligations, the new bound closes zero whole parents directly. The 5,018-parent stratified one-level screen (227,519 individual query reps) compared old KEY + combined FG with new potential added: 30,843→31,362 individually closed queries (+519), but the same 113 whole parents (395 groups). No demonstrated major compression of the existing proof. See the saved results log.

## Further work
Prove the token cardinality/histogram identity and a weighted variant if used in a formal numerical certificate. Seek a stronger bound or different proof architecture rather than adding this bound everywhere when it closes no additional whole states. Astra's separate seven-key asymmetric median witness is reported externally, not independently replayed here. Earlier internal small-case search also found both feasible and infeasible asymmetric cases.

20:44 UTC: IntervalMarked.lean additionally verifies the restricted marked-low token subadditivity theorem, standard axioms only. The injection preserves membership in the original lower block; this supplies the weighted potential's central combinatorial inequality but not yet the final weighted pathwise theorem or numerical histogram bridge.

# Complementary K6 two-zero insertion square (optional local construction)

This is a second pumpable local family, complementary to the widened square in `k6-insertion-both-prefix.md`. It covers some residual sources with exactly one 1 after the first zero. It is not needed if the direct-star residual policy can be joined to the global construction more simply. It supplies an independent alternate nonconstant-reservoir route.

Take source

    x=(1,1^m,0,0,0^p,1,0^r),  m,p>=0, r>=1,

excluding p=0,r=1 when combining with the prior insertion square. The canonical parameters are unique: m initial tail ones, p+2 zeros before the sole following-one, r terminal zeros. At N=5 the base m=p=0,r=1 word is valid locally (but belongs to the combined-family overlap exception). Pair y replaces its first1 by3, and define the four square tags

    W_uv=(2,1^m,(3 if u else 0),(5 if v else 0),0^p,1,0^r).

Edits are at I=1+m and J=I+1, marking first/second zeros. Use the q-dependent switch table

    q    i/v0 i/v1 j/u0 j/u1
    0      1    0    0    0
    1      1    0    1    0
    2      0    1    0    0
    3      0    0    0    0
    4      0    0    0    1
    5      0    1    0    1

The base N=5 finite checker verifies one cycle, exact recurrence, full interval safety, and uniform W00 at marked phases0,3N. Add ordinary x/y marked pair swaps and join both parity cycles through X/W00 at q0,3. At tag01 phase I the word is s=(0,5,0^p,1,0^r,3,2^m), with base buffer (1,0,2,1,1,1). Edit head0→4 to obtain V=(4,5,0^p,1,0^r,3,2^m), free with missing2 witness1 before3. The compatible constant star is anchor2/depth5 (transfer +e1−e5). Then edit its second symbol5→2 to obtain uniform free U=(4,2,0^p,1,0^r,3,2^m), missing5 witnessed by4 before0. Rotate the edited position1 to head and translate by5, giving transfer +e5−e2. The exact checker merges all eight orbits into one cycle.

The all-order safety proof is the same common insertion/subdivision as the previous square: retain head2, first two edited zeros, first later1, and one terminal0 as the N=5 skeleton. Additional leading ones and zero runs only stretch ordinary edges and add nonnegative histogram counts. All q-specific marked swaps line up on equal tails, and the free exit contacts use the original retained coordinates. No unsafe phase can appear under insertion. Disjoint full F periods follow from the exact language checks below.

`k6-insertion-two-zero-nfa.py` compares the new stage languages against themselves, every previous widened insertion stage, and ordinary canonical binary-marker chart. Since p=0,r=1 is excluded, use the disjoint subfamilies p>=1,r>=1 and p=0,r>=2. The result is **5,336 exact all-length tests, zero unintended overlaps** (ordinary source matches deliberately skipped). This includes cross-source uniqueness. The first trial also allowed one further 1 in the terminal tail, but those templates genuinely overlap the previous first insertion family, so we removed them. Without the p=0,r=1 exclusion, V can coincide with an old V1 (different color) and U with an old uniform U (same color) at every corresponding N: cut V at unique5 and translate4 gives `(3,4^p,5,4^r,1,0^m,3)`, matching old V1 exactly when p=0,r=1. Excluding that one parameter choice per N removes the conflict.

Independent `k6-insertion-two-zero-verify.py` exact sampled 39 valid triples m,p,r through N50, with every resulting permutation a single cycle on8KN states, full interval safety/recurrence, fixed free star/uniform colors, and no cross-source overlap. These are supplementary to the all-length proof. The N5 switch pattern was found by a tiny DFS following the single cycle with concrete buffers (2,778 path nodes). It does not require any new search for larger N.

The construction covers a quadratic-sized subfamily of the previous cubic local residual. The root's independent direct-star residual policy may be simpler and broader, so we do not combine both without checking that their additional prescribed colors agree. Global connectivity of all uniform exits remains separate.

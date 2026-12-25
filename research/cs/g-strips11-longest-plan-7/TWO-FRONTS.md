# Constructing a shortest path from both ends

For a fixed target g and required length L, maintain a common selected
rule graph A, a forward frontier x at exact distance t from 0 and a
backward frontier y at exact reverse distance r from g. Require
d_A(0,g)>=L (infinity permitted). Any hypothetical completion contains
a geodesic of length L with both prefixes; growing either frontier by
a needed rule is legitimate. Extend the more constrained end, or keep
depths balanced; this does not exclude any completion in an untruncated
search. Defer extra rules until first needed; all retained prefixes can
be recreated this way. If d_A(0,g) becomes finite and >=L the graph is
a positive result. For a global >=L decision it suffices to search all
goals with parity matching L, because a longer geodesic has a vertex
at distance exactly L.

Three independent forbidden-rule tests come from one-new-edge shortcuts:
the forward prefix (0,x,t), reverse suffix (y,g,r), and whole path
(0,g,L). For the third, if finite F(u)+1+R(v)<L, where F=d_A(0,u)
and R=d_A(v,g), an edge u->v forbids any rule inducing it. This is true
even before the two fronts meet. Intersect these allowed-rule masks.

The remaining path must visit vertices in the allowed-rule supergraph
at absolute positions h with F(u)>=h and R(u)>=L-h. It must avoid
vertices with F<=t or R<=r except the two endpoints. Forward/backward
BFS with deadlines restricts the middle graph, and parity capacity
bounds simple length. Next use exact time-layer reachability in this
relaxed graph, forward/backward through the interval of length L-t-r.
If a layer is empty no continuation is possible. Assign distinct
vertices to middle time layers via bipartite matching: if the matching
does not cover every layer, no simple path can exist. This is a
necessary relaxation, not a sufficient condition. n5 matching beam
discarded 5,650 additional candidates beyond earlier cuts, although
unrestricted width5000 still failed. Width100000 recovered the known
29 in 7.0s, slower than one-front 0.18s. Fixed-graph controls:
known 29/39/50 reconstructed in 30/53/179 attempted moves, respectively.
No false negatives on 24 independently brute-small n=3 restricted
neighborhood checks (9 positive controls).

## Exact restricted neighborhood around paper50
Instead of repeatedly mutating complete graphs, let the selected rules
be ANY subset of the published 20 rules plus at most k additional
non-base rules. This includes arbitrarily many deletions; not just
local k-rule replacements. Keep exact labeled rule masks (no relabel
or unconditional guard replacement that might invalidate the budget).
When k extras have been selected, the remaining supergraph uses only
base and already-selected edges. Search odd target goals, use all
necessary pruning and verify whether any layer was truncated. With
k=0 all 64 goals exhausted without truncation in 0.29s, 3225 moves.
With k=1 all 64 exhausted without truncation, 3,202,880 candidate
moves in 31.90s, no witness. This is a restricted computational proof
that neither deleting arbitrary paper rules alone nor doing so plus
one new rule yields >=51. Not a global upper bound and not a submission.
Tests through k=2 started for highest old odd-target distances.

## Independent meet-in-the-middle join
Capture retained geodesic prefixes at lengths t and L-t. Reverse the
second graph and translate its endpoint so that it meets the first
frontier; the translation determines the target. Precomputed 196-bit
rule masks and two exact subset checks rule out any pair which would
violate either prefix distance under a one-rule addition. Only the
surviving pairs need BFS of the union to detect combined shortcuts.
Fixed n5/n6/n7 record halves reconstruct 29/39/50. Retained n6 beams:
1,000,000,000 pair/permutation combinations, 543 pass the first test,
3 pass both, best joined distance17, 4.54s wall. Retained diverse
n7 30k x30k, 35 permutations: 31,500,000,000 combinations, 434 passed
first mask check and 3 passed both; best39, 129s wall. No new witness.
Why independent halves are hard to align: known optimum n5 halves
share 8 of 16 total rules; n6 share 11-12 of18; paper50 share14-15
of20. A common partially constructed graph, rather than two unrelated
beams, makes this natural dependency explicit. This motivates the
two-front algorithm above, not simply trying more permutations.

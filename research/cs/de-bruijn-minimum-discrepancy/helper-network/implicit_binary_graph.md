# Do not materialize the exponential binary graph

For the explicit n3,c1 uniform metric the quotient height bit mask M
and next two normalized letters a,b suffice to describe a state.
agent_binary_quotient.py builds every augmented vertex/edge; the
ordinary search can instead generate **both** outgoing and incoming
edges on demand. No table of size (k³+17k+22)2^(k−4)−4k is required.

Forward: apply binary step(m,a)=(M,s), then step(M,b−s)=(N,t).
Each c for which step(N,c−s−t) is valid gives target
(M,b−s,c−s), label ((b−a) mod k,(c−b) mod k) and voltage −s mod k.

Reverse from valid (M,B,C): if predecessor emitted nonzero a,
bit a must be set in M; delete it for unique prior mask m, with
s=0. If predecessor emitted 0, let t be number of high unset bits
of M. For every 1≤s≤t its prior mask is
(M<<s) | (2^(s−1)−1): the low s−1 bits are ones, next is zero.
Also M=0 has the all-set predecessor with s=k≡0. Restore source
context (a,B+s), third next letter C+s, and compute label/voltage.
All indices are modulo k. The target's two-emission feasibility
ensures each restored three-emission path is legal. Apply the same
pure-zero anchor rule as the explicit graph.

This is an exact forward/reverse transition oracle with O(k) delay
and polynomial-sized state descriptions; it applies for arbitrary k
using arbitrary-precision integers. It does NOT imply a polynomial
time search for a label-unique walk. An implicit solver needs only
active endpoints, consumed-label bitset and backtracking state, not
the entire exponential graph. Tests compare every directed edge,
label and voltage against the existing explicit graph for k4..9,
all exact. Ordinary C++ uint128 label storage remains limited to k≤11
until extended; the Python oracle has no such restriction.

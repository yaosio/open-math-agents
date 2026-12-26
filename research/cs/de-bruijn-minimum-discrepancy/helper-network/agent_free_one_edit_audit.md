# Independent audit: one-edit repair DFA, monotone generating function,
# and K=6 exact isolated-word count

Audits free_one_edit_dfa.py and free_one_edit_generating.py.
Here isolated means **nonfree and not repairable by at most one
substitution** (zero substitutions/no-op included). If one instead
means exactly one nontrivial edit even for already-free words, this
is a different predicate.

## 1. Predicate state and antichain determinization

For prefix w, seen records its occurring letters, and ok records
letters either present or witnessed by a predecessor-before-successor
pair. On appending x, add x to seen/ok; if x−2 is in the old seen
set, also mark x−1 witnessed. All labels are modulo K. A prefix
is free exactly when ok is the full alphabet.

The deterministic repair state is (s,E), where s is the unchanged
prefix's predicate state, and E consists of the maximal reachable
predicate states of outputs after at most one substitution of
the prefix, under componentwise set inclusion. At the empty
prefix E may be empty, because no position is available for an edit;
on the first and every later symbol a no-op edit is included.

Appending x advances s unchanged, advances every e in E with x,
and additionally advances old s by every possible replacement
a in the alphabet. This exhausts the cases of having spent the
edit earlier or spending it at the last position. The a=x case
is harmless and ensures the unchanged output is included.

Predicate-state step is monotone under inclusion in BOTH masks.
Therefore every discarded dominated e has a dominating reachable
state whose every unchanged suffix remains dominating. The next
substitution alternatives are computed from s, not E, so pruning
does not lose future edit choices. Sorting by decreasing total
popcount indeed puts any strict dominator before the dominated state
(the implementation also deduplicates). Keeping only maximal states
is exact by induction.

If any output predicate state is free, all future unchanged extensions
are free, because seen/ok can only increase. This justifies a single
repairable sink. All other states count exactly the isolated words.

## 2. Monotone DAG outside self loops

Represent E by its downward closure ↓E in the finite predicate-state
poset. For each e in E, its step with x satisfies step(e,x)≥e.
Therefore the next ↓E contains the old ↓E. The unchanged predicate
state s is also monotone. If a nonsink deterministic state changes,
either s or ↓E strictly increases, because the maximal antichain
uniquely determines its downward closure.

For example, a strict rank is |seen(s)|+|ok(s)|+|↓E|.
There are at most 3^K possible predicate states (seen⊆ok,
each symbol absent-unsatisfied, absent-witnessed, or present).
Thus every nonsink path has at most 2K+3^K strict transitions.
In particular the reachable graph has no directed cycle except
self loops (this is independent of the observed computed graphs).

## 3. Sharp loop-alphabet bound

Let B be the alphabet of symbols inducing self loops at a reachable
nonsink state. For K≥4, suppose |B|≥K−3. Then B is nonempty and
at most three symbols are missing. Let R be any list of B, and append
RRR (the state would remain unchanged).

If the missing set contains no adjacent pair on the alphabet cycle,
the first and last B copies witness every missing symbol, since
both neighbors are present.

Otherwise the induced missing graph, having at most three vertices
in a cycle of K≥4, is an edge or a path of two edges (possibly plus
an isolated vertex). Choose one missing symbol m incident to every
edge. Substitute any position of the middle R copy by m. All B
letters survive in the initial/final R copies. Still-missing
letters are now independent in the alphabet cycle, so every missing
symbol has both neighbors present in B∪{m}. The required order
is witnessed using first and last B copies if both neighbors lie in B,
first B then m if m is the successor, or m then last B if m is
the predecessor. The repaired suffix itself is free, hence the
whole prefix plus repaired suffix is free.

This contradicts the nonsink self-loop state. Thus |B|≤K−4
for K≥4. For K=1,2,3 there are no nonsink loops: for a nonempty B,
the same short argument works (K=2 may require two copies of the
same neighbor, supplied by first and last B). The unified bound
is max(0,K−4), not a negative bound for smaller alphabets.

The exponential rate is sharp for K≥5: take B of K−4 consecutive
symbols, leaving a cyclic path of four missing letters. A single
substitution introduces at most one symbol into that path, so at least
one adjacent missing pair remains (a path of four has vertex cover
number two). Such a word cannot be free since a missing letter needs
both its neighbors present. Hence every B-word is isolated and
there are at least (K−4)^n of them.

Conversely every finite DAG path gives a rational contribution with
self-loop alphabet sizes at most K−4; hence the total count is
O(poly(n)(K−4)^n). For K≤4 no nonsink loops exist and all sufficiently
long words are repairable. In particular the exponential base is
exactly K−4 for all K≥5, independent of any computed DFA state counts.

## 4. Generating function recurrence audit

Let f_i(t) count finite extensions terminating at any nonsink state
from state i, including empty extension t^0. For the sink f_1=0.
For any nonsink i, l_i self-loop labels and c_ij outgoing nonself
labels to nonsink j give

    f_i = 1 + t*l_i*f_i + t*sum_(j!=i,1) c_ij*f_j,

and hence

    f_i = (1+t*sum c_ij*f_j)/(1-l_i*t).

The child states are strictly later in the rank order, so evaluate
in reverse topological order. Multiplicity from counting equal
target indices is necessary and implemented correctly.

The integer polynomial algorithm stores numerator coefficients in
ascending order and a denominator exponent vector for factors
(1-l*t). The componentwise maximum of child exponents is a common
denominator; multiply each numerator by the missing factors, weight
by transition multiplicity and shift one power of t. Add the common
denominator's numerator for the constant 1. Increase the exponent
of factor (1-l_i*t) for the self-loop division. The synthetic
division routine's recurrence q_0=a_0, q_i=a_i+l*q_(i−1)
and remainder check a_last+l*q_last=0 is exact for dividing by
(1-l*t). Repeated cancellations preserve the rational function.
All arithmetic is integer; no probabilistic assumption.

## 5. K=6 independent all-length coefficient proof

The computed numerator/denominator are

    P=1+12t²+64t³−264t⁴+96t⁵+576t⁶−576t⁷,
    D=(1−2t)^3.

Polynomial identity:

    P/D = 1−3t−12t²+36t³+72t⁴ + (9t−6t²)/(1−2t)^3.

The last term is exactly the generating function of
3*n*(n+2)*2^(n−1) for n≥1. Hence for n≥5 the polynomial correction
vanishes and this is the exact isolated count.

Independently verify the identity without trusting the original
polynomial operations. A path through the nonself DAG, making m
nonself transitions, contributes a multiple of

    t^m / product_i (1−l_i*t),

with one factor per visited nonsink state. Let e_l be the maximum
number of states with l loops along any path, and M the maximum
number of nonself edges. Componentwise max over children plus own
loop gives e_l; max child depth plus one gives M. Thus the common
denominator product (1−l*t)^e_l clears every path contribution
and its numerator degree is at most M+sum_l e_l.

On K6's complete 461-state graph this independent DAG computation
gives e_1=e_2=3, all others zero, M=6. Thus degree bound 12 over
(1−t)^3(1−2t)^3. The proposed rational expression's numerator over
the same denominator has degree at most 10. Direct state counting
through n=12 equals its coefficients including n=0, so the
difference has a numerator of degree≤12 with all 13 coefficients
zero. This proves the identity exactly for all lengths, with no
need for the first implementation's polynomial division.

Script agent_free_one_edit_audit.py verifies this path bound and
finite coefficient identity and also independently marks every
ordinary free word and all one-substitution neighbors by direct
first/last occurrence tests (not the DFA transition predicate).
Exact brute counts agree for K=2..8 through length5, and K6
through length6 (6,36,216,648,1680,4608).

**Verdict:** the claimed exact one-edit isolated count for K6,n≥5
is sound. The proof is ordinary exact finite DFA enumeration plus
an all-length rational-function identity, not an extrapolated fit,
and has not yet been Lean-formalized.

## 6. Exact maximal-size loop alphabets

The repeated-B argument is more general than missing set size≤3. If
the graph of adjacent missing symbols has vertex cover number≤1,
a repeated B-list suffix has a one-edit free repair by the same
construction (for nonempty B). Conversely if that graph has vertex
cover number≥2, *every* word using only B is isolated: a single edit
adds at most one previously missing symbol, so some adjacent missing
pair remains.

For K≥5 and |B|=K−4 this says a maximal-size loop alphabet must
leave four missing vertices containing two vertex-disjoint cycle
edges. (An induced proper subgraph of a cycle has vertex cover
number≥2 exactly when it contains two disjoint edges.) This is
also sufficient for the loop alphabet to occur in the reachable
DFA: repeat the entire list of B, never reaching the repair sink.
Monotone rank must eventually stabilize across a full pass, so
every letter in B is a loop at that state. The loop bound forces
the alphabet to be exactly B.

There are K(K−3)/2 such different complements: choose two
nonadjacent edges of the K-cycle (C(K,2)−K). No two choices share
their four endpoints, because the induced proper subgraph on
four vertices consists of paths, and a path has at most one
perfect matching. Thus this is the exact number of distinct
maximum-cardinality loop alphabets, though many automaton states
can share one such alphabet.

For K6 specifically, the nine maximum loop alphabets are exactly
the two-letter sets of opposite parity, with cyclic separation1
or3. Same-parity pairs leave a length-three missing run plus a
singleton and have a one-edit repair after repetition.

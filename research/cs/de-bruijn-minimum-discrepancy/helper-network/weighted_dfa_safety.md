# Exact all-length reservoir safety via weighted finite automata

Let a regular word language be given by a DFA whose states also
record the segment of a prescribed finite switch pattern. A twisted
phase cuts a word into P S. After translating by q, this phase is

    translate_q(S) translate_(q+1)(P).

For any fixed alphabet subset I, count of its letters in the phase
equals the sum of two path weights: each prefix edge labeled a costs
1 if a+q+1∈I; each suffix edge costs 1 if a+q∈I. At a fixed DFA cut state
s, the minimum over all words and cut positions passing through s
is exactly

    shortest_weight(start → s, prefix_weights)
  + shortest_weight(s → any_accept, suffix_weights).

Indeed the independent paths concatenate to an accepted word at that
state, and every accepted word/cut gives such paths. Infinite
languages and zero-weight cycles pose no problem: the weights are
nonnegative (0 or1), and finite shortest paths suffice. Minimize over
all cut states designating a given switch segment. Thus a finite 0-1
graph shortest path, not enumeration of long words or conservative
mandatory-position bounds, proves sharp universal count lower bounds.

For reservoir z on that segment, a cyclic alphabet interval I of
length l≥2 requires count(I)+sum_I z≥l, and the relevant upper bound
follows using the complement. Singleton upper H_a≤N is equivalent to
count(alphabet\{a})≥z_a. Therefore all safety constraints are exactly
finite interval shortest-path minima plus nonnegativity/sum of z.

Implementation weighted_dfa_safety.py uses the 18-state regular templates
from agent_square_orbit_automata.py. For the four square variants, segment
0 consists of cuts before first donor (translation 0) or after second
donor (translation −1 relative to current normalized reservoir).
Segment1 is between them (translation0). The DFA body progress records
the consumed donor markers, so the cut sets are exact. Checks all
48 segment states of K6 and 64 of K8 at every possible word length.
The switch recurrence itself and orbit noncollision remain separate
finite checks; this routine establishes the universal safety side.

Replacing the prior conservative mandatory-position bounds in the
same finite switch-pattern DFS gives K7 beta1,2 and K9 beta1..4
exhausted failures (under the 200,000 node cap), K8 beta2 exact positive
at 4,208 nodes and other beta choices fail. This does not exclude
other templates, nonconstant segments/switch architectures, or any
unrestricted de Bruijn conjecture. Search and safety code preserved.

## Small formal certificates rather than importing an optimizer

Both automata checks have natural integer/Boolean certificates.

For weighted safety, store a lower-potential P(s) for each prefix
DFA state and S(s) for each suffix state (or a special unreachable
flag proved by transition closure). Require P(start)=0 and
P(t)≤P(s)+w(a) on each edge s -a→ t. Induction along an arbitrary
path gives its prefix weight ≥P(end); for suffix potentials use the
reversed edges and S(accept)=0. Thus checking P(s)+S(s) against every
permitted cut state's reservoir inequality proves the entire regular
language at all word lengths. Shortest-path potentials are one
choice, but Lean need only check these local integer inequalities.

For twisted phase orbit disjointness, the synchronized products used
in agent_square_orbit_automata.py can be certified by a Boolean
reachable-set superset closed under all transformed transitions.
The starting pair is included (or all one-edge successors if a
nonempty path is required); no forbidden endpoint pair belongs to
the closure. Again the induction is over an arbitrary word, not
over an enumerated length cutoff. For split prefix/suffix products,
certify each reachable-set relation and exclude common intermediate
state pairs.

These two generic proof interfaces should turn arbitrary regular
template safety/disjointness into finite local checks without needing
Lean to implement BFS, shortest paths, or search. They are a proof
plan, not yet kernel-checked modules.

A reachability-only bitset experiment (orbit_dfa_bitset.py) matched
every collision result of the original tuple-carrying BFS for K6/7/8,
including both K7 collisions. On these tiny DFAs it was slower
(0.25–0.46× throughput); do not replace the original by default.
Its value is a simpler Boolean reachability formulation, not measured
runtime improvement on these templates.

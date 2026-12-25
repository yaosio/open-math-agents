# Goal-conditioned incidence search

A weak conditional dependency bin is a connected component of the
literal graph, with unconditional actions not treated as dependencies.
Each variable connects the bins containing its two signs. The previous
bridge and rank-2 proofs remain valid. This note concerns new independent
ways of avoiding work within a fixed seven-variable incidence topology.

## Structural goal envelope

Every action effect of a shortest plan is demanded by the goal or a
later conditional action via its guard. To see this, if an effect is
not a final demanded value and is not used before its next overwrite,
remove the action and that overwrite (whose effect is the original
value), preserving every later action. For a nonterminal occurrence
choose one conditional user; an action has at most one guard, hence
chosen children are distinct. The resulting causal forest's paths end
in final goal literals.

Consequently:
* A bin containing no final goal literal cannot receive **any** moves
  along a shortest plan. Its incident variables move only away from
  that bin, never back. These are one-way/monotone variables.
* A bin with no unconditional action cannot regain occupancy once all
  its literals become false. If the goal has a true literal in such a
  bin, every state of the path must have at least one true literal there.

For an incidence topology and subset of bins with unconditional effects,
precompute an upper bound for every goal. Let W contain all variables
incident to goal-empty bins. Group admissible states by the subset of W
already matching the goal. Along a geodesic these subsets only increase,
one variable at a time. A fixed cell uses only r=7-|W| other variables,
and has at most C distinct admissible states. Thus the number of states
in any consecutive cell segment is at most min(C,L(r)+1), by the frozen
window theorem. A longest weighted chain of nonempty cells gives a
sound upper bound on the total number of visited states. Subtract one
to bound moves. This is computed before examining any concrete graph.
The table uses conservative L(r) bounds [0,1,3,7,15,29,39,127].

## Terminal direction and SIMD occurrence bounds

The conditional graph within a bin never leaves that bin. A literal
with no directed route to a final literal cannot be produced on a
geodesic. If it has no directed cycle through it, each causal chain
contains it at most once. Its number of occurrences is therefore at
most the number of reachable final literals, including itself if final.
A cyclic literal with a reachable final literal gets the trivial cap 51;
a row with no actions gets cap 0. Any 51 plan changes all seven variables
by the 6-variable bound, so the goal direction of each variable must
have a nonempty row.

For a selected goal, let f be its literal for a variable and o the
opposite. Because the start is arbitrary, c_f-c_o is 0 or 1. If their
individual upper bounds are F,O, the maximum combined count is
2 min(F,O)+[F>O]. If O=0, the variable flips exactly once. Four such
variables already give a bound 4+5 L(3)=39. This inexpensive exact
cut can be implemented in partial topology enumeration using 128-bit
goal sets and threshold counts per bin. After full graph assembly,
evaluate the individual caps for *all* goals together with AVX-512,
then sort their seven per-variable upper bounds in parallel. If the
sum q of the k smallest caps satisfies q+(q+1)L(7-k)<51, reject that
goal. For k=4,5,6,7 the respective inclusive q thresholds are 5,11,24,50.
All remaining goals are checked by exact reverse shortest-path BFS
and the same already-validated directed-center bound (applied to the
time-reversed state graph).

Another refinement uses the injection from nonfinal effects to
distinct causal children directly: c_p <= [p final] + sum_{p->e} c_e.
Peel variables whenever one of their signs p has no outgoing arc
to a remaining variable. In that order, tighten p using already
bounded neighbors, then tighten its opposite using endpoint balance.
This does not depend on either sign being acyclic individually; it
can cap a whole mutually dependent set through finite neighbors. A
nonempty residual paired-outgoing core is left unrestricted by this
particular rule. The implementation's caps remain safe even if only
one pass is used.

## Exact symmetry and measurements

The signed-variable permutations preserving the incidence partition
are enumerated directly. A graph is skipped only if a permutation's
lexicographically smaller row vector is already determined by the
assigned prefix. Skips count entire suffix products, so every graph is
accounted for. Any skipped graph has an equivalent witness if it has
one at all. We do not claim the number of graphs checked equals the
number of distinct global graphs excluded: topology labellings and
other previously excluded families overlap.

**Identical rank-3 topology 0, 57,630,125 raw connected-bin graphs,
all starts and all goals, exact threshold 51:**
- original graph scan 347.624 s wall, 1,108,956,209 actual BFS centers;
- signed incidence symmetry 44.365 s, 145,671,157 centers;
- goal-envelope and goal-monotone pruning 6.385 s, 13,546,898 centers;
- SIMD exact endpoint occurrence caps 1.759 s, 1,265,985 centers,
  474,736 actual graphs reaching the final exact check.
That is ~198x wall-time improvement against the original scope and
~876x fewer BFS centers; timings from different concurrent runs,
not identical machine scheduling. Each run exhausted exactly the
same topology, with no witness. The observed center depth is not the
exact maximum distance of the class.

Independent Python BFS checked 196,157 shortest paths across all 38
rank-3 bridgeless topologies, including 1,217 with all variables used:
the precomputed envelope, occurrence bounds, endpoint bounds and
sorted-window bounds all passed. Sources: incidence_goal_envelope.py,
incidence_goal_controls.py; C++ implementations in
complement_incidence_{automorphism,goal_envelope,goal_cap,goal_peel}.cpp.
All results are ordinary exact computational work, not a global
51-impossibility proof. Goal cap files are regenerable using the
topology input and Python script, so the large derived table is not
needed in the archive.

## Reach-minimal representative reduction; large-bin domain solver

Given any reachable pair at distance >=51, repeatedly delete any action
whose deletion preserves reachability. Distances cannot decrease. The
result is inclusion-minimal for reaching this endpoint pair. Every selected
action is the *only* enabled rule for its effect at some step on every
plan, including every geodesic of this minimal graph; otherwise that plan
would survive the deletion. Thus the number of selected rules in a row
is a lower bound on its effect occurrence count. Compare with the upper
caps above, including the opposite-sign cap plus at most one for the
goal sign. Deletion can split weak conditional bins but cannot merge
them, so the complement-incidence cycle rank cannot increase if still
connected. If connected and rank stays equal, the bin partition and its
bridgeless topology are unchanged. A disconnected minimal graph or
rank<=2 graph has already been proved impossible. This is why the
rank-three proof may restrict to reach-minimal graphs without omitting
a possible witness of the original family. For any distance >=51,
an odd distance >=51 can be chosen (a length-51 subpath of a shortest
path), then minimized. It is not correct to report minimal-only
measurement as an identical full raw-graph scan.

On topology 0, restricting to reach-minimal candidates reduces the
complete enumeration to 0.230s, just 616 final graph candidates and
785 reverse centers. Compared with 347.624s original all-graph scan,
roughly 1,510x wall speed in proving the same no-51 statement via the
rank-reduction argument. For the two-way peeling refinement alone,
same raw-graph case reached only 5,649 check graphs and 25,259 centers,
but overhead made it 1.958s, slightly slower than SIMD caps alone.

For big bins, explicitly constructing all local configurations is
unreasonable (type37 has 1.274 billion possible connected six-sign
bin configurations). Instead enumerate all small-bin configurations,
precompute remaining goals using an optimistic unknown bin cap, and
restrict each large-bin row by the fixed opposite sign's occurrence
cap plus one. Enumerate only one representative of each (small-bin
prefix, goal) under exact signed incidence automorphisms. Starts are
all odd-distance parity candidates; any variable with nonfinal cap
zero must start opposite its goal because all variables change.

Search each remaining row-domain product without storing it:
* the intersection of allowed transitions per unassigned row is a
  lower graph, the union an upper graph. Any start candidate outside
  upper reverse reach or inside lower reverse ball of radius 50 is
  impossible. Fewer than 52 upper-reachable states cannot support a
  geodesic of length 51.
* Each selected essential rule must have an exclusive enabled
  transition with both endpoints in upper reverse reach.
* For a shortest path of length >=51 traced backwards from goal,
  the state at distance t cannot lie in the lower graph's reverse
  ball of radius t-1. The path has distinct states and alternating
  parity. Count eligible states of each parity; if there are fewer
  than the number of remaining slots t..51, the entire row subtree
  is impossible. This is a cheap necessary Hall/slot bound.
* A fixed selected rule is redundant if every transition it solely
  enables is reproducible with a three-flip macro: flip another bit,
  use an alternative guard for the desired effect, restore the
  other bit. Bitset shifts test all unique source states at once.
  The path uses only lower graph transitions excluding the rule.
  Redundancy persists under every completion; a minimal graph
  cannot contain this rule.

699 independent random reach-minimal path tests and 360 independent
three-flip macro redundancy tests passed. The already-validated
goal-envelope, full exact computations and this additional
minimal representative argument now exclude **all 38 rank-three
bridgeless incidence topologies**. Their raw connected-bin graph
counts sum to 1,029,809,283,490 (topology representative counts, not
global labeled counts). First thirty types' partition counters
account for 36,806,455,365 raw graphs. Eight large-bin types were
covered by 14,915 signed-orbit endpoint boxes, a total overlapping
raw domain upper of 15,429,586,068, using 146,922,412 actual row
nodes. Every box was exhausted and its explicit partition weight
audited; no 51. Most extreme type37 (796,439,731,250 raw graphs)
was reduced to 76 goal-prefix orbit boxes and 15,950,157 row nodes
in 12.669s wall. This is a complete restricted topology result,
NOT a global solution. The rank-three incidence cases with bridges
are still open and must not be claimed covered.

Separate new general consequence: a bridge variable flips at most
once in each direction on any geodesic. In a reach-minimal graph,
each of its two rows therefore has at most one selected action.
The exact count for the 145 still-unresolved bridged rank-three
topology shapes drops from 228,980,107,924,369,323,860 raw connected
configurations to 80,793,085,604,231,798 with the bridge-minimal rule
(about 2,834x smaller, still far too many to scan). See
incidence_bridge_minimal_counts.py. Further structural bridge-block
or phase reasoning is needed.

### Direct bridge-residual phase search (partial)

For the remaining directly attached one/two-leaf shapes, if a leaf
starts inward, never activates, or activates unconditionally or via
another already activated leaf, one fewer core-move phase suffices.
Using D6<=39/P6<=24 for one leaf, and D5<=29/P5<=14 for two,
that cannot reach 51. Thus the only candidates have every leaf
initially outward and exactly one inward core-literal guarded move
per leaf; its outward rule is unconditional iff required by the
final outward endpoint, otherwise the outward row is empty in a
reach-minimal graph. Enumerate all inward orders, postpone resets,
and use the phase graph with only the prefix flag subsets active,
no outward moves. Let r be # eventual outward resets: a valid
original length>=51 implies a phase shortest path >=51-r. An
abstract candidate is not necessarily a real candidate and must
be verified in the actual original state graph.

The final core segment must have length at least (51-r)-k-kP,
where k is number of leaves, P=24 for the residual six-core type
and P=14 for the five-core types. Its entry state is a legal
destination of the final inward move, within the final phase.
For an unassigned row domain, require an entry in upper final
reverse reach that is outside the lower final reverse ball
through required_length-1. If no such entry exists (or too few
reachable final states), the whole subtree is impossible. This
is a necessary condition; it does not claim the chosen entry can
be reached by the earlier phases. Phase row-domain solver only
uses macro and exclusive-action checks on non-outward actions.
Four bounded pilots stopped after 289/899/176/135 complete phase
boxes respectively, all with additional capped UNKNOWN boxes,
no global rank-three bridge proof. See incidence_bridge_phase_*.*
and incidence-bridge-phase-final-*.log. The large derived box
files are reproducible and intentionally not uploaded.

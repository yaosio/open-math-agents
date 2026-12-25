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

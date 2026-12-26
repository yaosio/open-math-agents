# Alternative H4 attack: exact directed-metric discrepancy boxes

This is a separate constructive approach to the same de Bruijn
minimum-discrepancy conjecture, especially order 3 and alphabet size
8. No new full order-3/8 construction is established yet. Literature:
Álvarez, Becher, Mereb, Pajor and Soto, *De Bruijn Sequences with
Minimum Discrepancy*, https://arxiv.org/abs/2407.17367 (binary exact
bound n, larger alphabets n+1 by incremented cycle register). Earlier
alphabet-extension experiments in this research branch preserved old
edge order; the present model does NOT require that restriction.

## Exact structural equivalence

Choose origin at the beginning of the unique pure 0^n window in an
optimal cyclic word. Let c_a(t) count letter a before position t, and
set d_ab = -min_t(c_a(t)-c_b(t)). Every pairwise difference range is
exactly n: each pure a run rises by n and each pure b run falls by n.
Thus 0<=d_ab<=n, d_ab+d_ba=n, and d_0a=0 for a<>0 (the pure 0
run starts at the minimum of each difference involving 0). Also

    d_ac <= d_ab + d_bc.

At the start of the pure a run, c_a-c_b=-d_ab and c_a-c_c=-d_ac.
Subtracting and applying the lower bound for c_b-c_c gives the
triangle inequality. So the unknown prefix box is a finite directed
metric with complementary distances.

For any such box, let x_a=c_0-c_a, x_0=0. Every actual prefix obeys
0<=x_a<=n and -d_ab<=x_b-x_a<=n-d_ab. Emitting 0 increases all
nonzero deficits by 1; emitting a<>0 decreases x_a by 1. Both are
permitted only if the resulting vector remains within the box.
Build the graph with vertices (deficit vector, last n-1 letters), and
arcs labeled by the length-n word completed at the transition.
Select exactly one arc per length-n word, balance indegree/outdegree
at every vertex, and require a connected selected support. An Euler
tour of that support is precisely a cyclic de Bruijn word with
pairwise discrepancy at most n, hence exactly n. Conversely any
optimal word gives such a metric and such a selected circulation.
This is an exact reduction, across all directed metrics, not merely
a sufficient greedy construction.

## Restricted cases and an obstruction

The fully ordered box is equivalent to n indistinguishable tokens on
a directed k-cycle (adjacent count gaps); only C(n+k-1,n) states.
`ordered_tokens.py` verifies a binary control. Solver infeasibility
reports for other tested boxes are only solver results, not formal
negative certificates. General metric boxes allow many other
relative count ranges. `metric_box.py` produces independently
verified order-3 words on 3 and 4 symbols from simple 1/2 tournament
metrics, while the full cyclic k8 box (550 deficit states, 34,609
arcs) timed out in a 45-second MILP.

A rigorous obstruction rules out one tempting symmetry reduction:
if we require the selected circulation to be invariant under cyclic
rotation of q=k-1 nonzero symbols, every arc label other than 0^n
has orbit size q. The unique 0^n arc has fixed but distinct source
and target vertices (all deficits n-1 and n respectively, last n-1
letters all zero). At either fixed vertex all contributions from
nonzero-label arc orbits are multiples of q. The unique pure-zero
arc contributes +/-1 modulo q, contradicting flow balance for q>1.
Thus no *fully* symmetric selected circulation can work, even though
the box itself may be symmetric. The quotient is not a general
negative answer. `metric_cuts.py` breaks symmetry for all labels
containing 0 and uses valid conditional connectivity cuts rather
than extra flow variables; its first k8 pilot timed out.

## Extracting a small box from known lower-alphabet witnesses

The independently verified old7 order-3 word produces a surprisingly
near-ordered box: among the 15 distances between nonzero labels,
13 are 3 and just two are 1 or 2. Extend that exact directed metric
by one symbol while enforcing the triangle/complement rules. Of
4^6=4096 possible distances to the nonzero symbols, only 122 survive.
Their deficit-state counts range from 172 to 294 rather than the
unrestricted 4^7=16,384. The smallest extension has 172 states and
4,017 labeled arcs, versus 550 states and 34,609 arcs for a cyclic
1/2 tournament box. No old-word ordering constraints are retained.
This is a genuinely different way to shrink the model. Initial MILP
pilots time out; the exact combinatorial presolver proves 88 arcs
unnecessary by singleton labels/flow/SCC, modest improvement. The
SAT model compares unary in/out degree counters and uses valid
conditional connectivity cuts; positive solutions are independently
checked as full cyclic words. No claimed negative result is based
solely on these numerical solver timeouts.

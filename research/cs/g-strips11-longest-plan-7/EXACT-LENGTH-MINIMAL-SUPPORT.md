# Exact-length minimal witnesses and rule support (Dec25 12:40 UTC)

## Exact length and reach-minimality can be required together

If any shortest path length is at least L, a length-L contiguous subpath
is also shortest. Choose such a subpath; delete any rule whose removal
preserves endpoint reachability. Distance cannot decrease; if the new
distance is greater than L, again choose a length-L shortest subpath.
Whenever minimization changes the graph, the number of rules strictly
decreases. If it does not, the selected pair already has a reach-minimal
graph and exact distance L. Thus the iteration terminates at a graph
that is reach-minimal for a pair at distance EXACTLY L. Normalize its
start by complementing variables. This does not preserve an arbitrarily
fixed endpoint or arbitrary non-symmetry-closed template class. In
particular, the global exact-L minimal-representative reduction must
cover all normalized endpoint types, not just one fixed goal.

Every selected rule in a reach-minimal graph must occur as the *sole*
enabled rule for some transition on every path for its endpoint pair.
Otherwise the path would still work upon removing that rule. Thus a
51-geodesic uses at most 51 distinct selected rules. This is separate
from the causal excursion argument (nonfinal flips must support a later
exclusive use of that literal before it flips again).

## Rule support through exact-length path-domain relaxation

For a guard p on effect e, overapproximate its exclusive source states
by available e transitions whose source has p true, after deleting all
source states in which any required OR clause on e excluding p is
entirely true. In the latter case every satisfying actual rule set
must have a true alternative guard. Intersect with sources of possible
e transitions between consecutive exact-L path-domain layers.

* If a potential rule has no remaining exclusive support time, it
  cannot belong to any reach-minimal completion; remove it.
* Choose pairwise-disjoint required guard clauses for each effect
  (greedy packing suffices for a lower bound). Each must be satisfied
  by a different selected rule, including across effects. Every
  selected rule has an exclusive occurrence at a distinct time, so
  the clause union of possible exclusive-support time positions must
  admit an injective matching across those jobs.
* Joint guard quotas: each effect row must be flipped at least as many
  times as the number of disjoint clauses. Balance of positive and
  negative flips from the endpoints gives lower bounds on both signed
  counts. All variables are used for a 51 witness by the exact six-bit
  maximum39. Nonfinal flips require later exclusive guard uses. The
  number of possible exclusive guard times therefore also supplies
  an upper bound on each sign's flip count. For any guard p, mandatory
  singleton-rule jobs already count against p's minimum guard quota;
  add only the residual number of jobs with the union of possible p
  support times. This second matching is necessary; do not add
  disjoint non-singleton clause jobs again (they may overlap quotas).

Independent explicit-state controls on 1,051 randomly generated
reach-minimal paths, 3,606 moves, 3,600 selected rules, 2,102 exact
and relaxed support checks also test the exact-length iteration.
The combined joint-quota filter is being tested separately.

Same 83-state checkpoint, 500,000-node cap: prior triple-motif
solver 12.185s, new support 13.485s with 5,971 direct support cuts,
75,831 potential-rule deletions and 54 disjoint-clause Hall cuts.
Both UNKNOWN, different search trees, no demonstrated net speed win.

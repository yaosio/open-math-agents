# Robust completion by blocks, and early seed endpoint pruning

Two extensions of the two-literal theorem, both conditional on the
target being reachable in the actual unary-precondition planning graph.

## Robust block completion

Let T be a set of target variables already satisfied, and let B be a
disjoint new block of one or two target variables. Freeze T. If every
state agreeing with T can reach a state also agreeing with B within
the frozen slice, then each such attainment costs at most

  f = n-|T|             if |B|=1,
  f(f+1)/2              if |B|=2.

The frozen slice is again a unary-precondition/unary-effect graph:
guards on frozen variables are constants, effects on them are removed.
Apply D1 or the sharp D2 theorem directly. Exact uniform worst cost
can also be determined with one multi-source backward BFS in the slice.

Thus a block can be robustly added even if no order of freezing its
individual literals is robust. Previously the subset DP only tested
single additions. For seven variables, start with any two target
literals (cost <=28). Partition the remaining five into successive
blocks of size one or two. The worst possible sum of block upper
bounds is 15+6+1=22 (blocks of sizes 2,2,1). Consequently **any
uniformly robust such completion from a two-literal seed proves
distance <=50**. This holds in either direction. Other orders, larger
blocks with measured robust cost, and singleton seeds can improve the
upper bound further. The result is not an upper bound for all tasks:
there need not be any robust block order.

For branch-and-bound, the guaranteed transition graph can certify
that a frozen slice is reachable even when it is not itself a unary
rule graph. The actual rule graph contains the guaranteed edges and
is unary; the universal D1/D2 bound still applies to its slice.
Also restrict the uniform quantifier to states reachable from the
original source in the available supergraph. All actual states reached
during the sequential construction belong to this overapproximation.
Do NOT restrict to states that can reach the final target in the
available graph, since an optimal seed-attainment route may leave
that set. Do NOT use this conditional upper bound as an unconditional
guaranteed path to arbitrary vertices.

## Early seed endpoint theorem

Suppose actual shortest path source->target has length at least L.
Let S be a reachable partial goal (for instance one or two literals
of the full target), with an independently proved upper attainment
bound b. Let F(x) be shortest distance from source in the available
supergraph (lower bound on actual distance), and J(x) shortest
distance from x to target in the guaranteed subgraph (upper bound).
Then at least one state x satisfying S must satisfy

  F(x) <= b and J(x) >= L-b.

Proof: an actual seed-attainment path of length at most b exists.
Its endpoint satisfies F<=b. If its guaranteed suffix cost were
<=L-1-b, concatenating would contradict minimum L. This is an
endpoint condition, not a claim that the seed lies on a chosen
source-to-target geodesic.

Apply simultaneously to every target singleton (b=n) and pair
(b=n(n+1)/2), and symmetrically under time reversal. The two bad-endpoint
sets at seven variables are just two 128-bit masks. If even one of
the 28 singleton/pair subcubes misses its bad-endpoint set, reject
the branch. The criterion allows different guaranteed suffix routes
from different seed endpoints, unlike one fixed regression chain.

### Rule lookahead

For an available rule r and each candidate seed endpoint x with
F(x)<=b and J(x)>L-1-b, check whether r would allow one move x->y
where J(y)<=L-2-b. If this holds for ALL bad endpoints of a required
seed, r is forbidden: assuming it selected makes all possible
early seed endpoints too close to the full target. Compute using
bitset subset inclusion and the common literals of the bad endpoint
set, in both directions. Minimal bad endpoint sets dominate supersets.
No extra complete BFS or speculative search needed per tested rule.

## Measurements (Dec25 14:03 UTC)

* Multi-source slice BFS exactly matched independent explicit-state
  BFS on 60,000 random frozen contexts and 18,214 reachable endpoint
  bounds. Pair blocks improved 7,124 over singleton-only completion.
* On published 50 graph, bound <=50 certifies 40 of 104 reachable goals
  rather than 35 with single blocks, without requiring target analysis
  below. On two hard 49 and 42 graphs, allowing arbitrary-size measured
  blocks improves 47/80 to 80/80 and 47/92 to 92/92.
* Available/actual/guaranteed random controls:19,344 reachable endpoint
  cases; 19,221 endpoint cuts, 18,226 forward and 18,137 reverse
  robust-block caps. These easy-random rates are not representative
  of difficult 51 candidate branches.
* Same full root, n7 goal31, 50,000-node bounded pilot: baseline
  2.568s, endpoint 2.030s (390 endpoint cuts); with blocks 2.367s,
  no extra block cuts in this sparse guaranteed graph. Lookahead
  2.068s, 2,707 removed rule alternatives, 4 extra direct branch
  contradictions. Best39 in each, all UNKNOWN. Concurrent CPU
  scheduling affects timings; not a global measured speedup.
* No 51 witness; reusable sufficient upper bounds and rule deletions.

Sources: robust_block_completion.cpp, robust_endpoint_bounds.hpp,
seed_endpoint_lookahead.hpp, controls and pilot logs.

* Stronger actual-threshold controls (using exact attained seed costs, real path lengths as L): 6,402 forward/reverse endpoint and rule-lookahead checks; all 1,460 forward and 1,447 reverse forbidden rules confirmed absent.

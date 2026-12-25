# A universal bound for two-literal partial goals (Dec25 12:46 UTC)

In unary-precondition, unary-effect Boolean planning on n variables,
let D_2 be the maximum shortest attainment distance of a reachable
partial goal consisting of two consistent literals, over all initial
states and allowed action sets. Then

**D_2 <= binom(n,2)+n = n(n+1)/2.**

In particular D_2<=28 for seven variables. D_1<=n by following a
shortest literal activation chain. (An achievable literal has a
dependency path from some initially true literal; stop at the first
true literal when traversing the path backwards, so there are at most
n false literals before it.)

## Proof

Use the exact partial-goal regression graph. Each regression move
replaces a required effect literal by its guard; if the guard is
already required the two tokens merge; reject conflicting literals.
Every state on a successful regression path has one or two consistent
tokens, each independently reachable from the original initial state.
Normalize the initial assignment: let T be its n true literals and F
their n complements. In the reverse literal dependency graph, call
false literal c a strict dominator of false literal p if every path
from p to T visits c. For distinct independently reachable p,c, both
cannot dominate each other: take a simple p-to-T path and its suffix
from c, which avoids p.

Call a consistent token configuration EASY if it has a regression
route of length at most n to a subset of T. Singletons are easy; two
initially true tokens are easy. For a pair consisting of false p and
true complement of c, if c does not dominate p, choose a shortest
p-to-T path avoiding c. Its interior consists entirely of false
literals, so moving p along it never conflicts with the fixed true
token; arrival can merge or satisfy both. Length at most n.

For two false tokens p,c, if c dominates p, take a shortest p-to-T
path. It visits c; move p along it until merging with the token c,
then continue to T. All interior literals are false, so this is
legal. Total length at most n. The same holds if p dominates c.

For each unordered pair of variable coordinates, let p,c be their
initially false literals. There are four possible two-token sign
configurations. Both true is easy. If neither p nor c dominates the
other, both mixed configurations are easy and only the both-false
configuration may be hard. If one dominates the other, both-false
and one mixed configuration are easy and only the other mixed
configuration may be hard. If one false literal is independently
unreachable, states requiring it cannot lie on a successful route;
the remaining mixed configuration is covered by the same path
argument. Therefore at most binom(n,2) configurations on successful
routes are not easy.

Take any shortest successful regression route. Its states do not
repeat. Before its first easy configuration it visits at most
binom(n,2) hard configurations, so reaches an easy configuration
within that many moves. Finish in at most n. Regression corresponds
to a legal forward plan of at most the same length, ignoring
unnecessary no-ops. This proves the bound.

## Consequence for complete target states

In the directed graph induced by the n literals true in a reachable
target state, use action edges whose guard and effect are both target
literals. If there are s source SCCs, choose one seed literal from
each. Every target literal reachable from the seeds within that
directed graph can be established while preserving every previously
established target literal; use a spanning reachability forest, at
most n-s additional flips. Seeds are a reachable partial goal.
Thus target distance <= D_s+n-s, where D_s bounds reachable
s-literal partial goals on n variables.

For seven variables, a target with one source SCC needs <=13 moves;
with two source SCCs <=33. This applies already to the induced
target-literal arcs from any guaranteed subset of the true action
set, because additional actions do not invalidate the construction.
A seed already true in the initial state is free; two initially true
seeds cost zero. If a target state is reachable and a seed pair has
a single-activation route from the initial state keeping the other
seed stable, this gives a smaller explicit bound.

The same argument in the time-reversed planning system bounds
distances from a state to the final goal. It can therefore tighten
each time window of a candidate exact-51 path even when the guaranteed
transition graph itself does not connect the endpoints.

This is a reusable theorem, not a solution of the 51-move problem.
It does not give a universal bound for three or more tokens.

## Validation and solver integration (12:49 UTC)

Independent explicit-state validation enumerated every canonical n2
and n3 rule graph and every start (256 and 1,000,000 graphs); exact
max D2=3 and6 respectively, attaining the general bound. 80,145,600
reachable n3 partial-goal checks. Random n4-7 controls add millions
of partial goals and complete-target source-forest bounds; all pass.
The dense uniform n7 samples observed only 5, not the actual D2
maximum (known sparse partial guide attains22).

Window implementation constructs each unary virtual rule guaranteed
by the current monotone clauses (an effect edge is guaranteed at
every state with the guard true and old effect sign), uses forward
and time-reversed induced reachability closures, and bounds a target
whose literal graph is reachable from one/two seeds. The seed
distance may be improved by a guaranteed-graph shortest partial
goal distance. Apply the conditional upper bound only to states
on a proposed reachable path, not to arbitrary unreachable states.

50,000-node pilot: 115,905 window-state upper bounds tightened,
27,016 waypoint-based guard deletions (previous rule-support pilot
1,140), 1.572s versus 1.266s per 50k nodes; both capped UNKNOWN,
different trees, not yet a net end-to-end speed gain.

## Sharpness for every n ≥ 2 (12:57 UTC)

The upper bound is attained, not just approximate. A constructive
regression-state evolutionary search found examples at n=3,4,5,6,7
with D2=6,10,15,21,28. Minimizing their rules revealed the same
alternating triangular-wave family. The following explicit construction
uses exactly 3(n−1) actions and proves equality for all n≥2.

Write P_i and N_i for the positive and negative literals of variable
i (1≤i≤n), with initially all N_i true. Add the forward actions

1. P_i → P_(i+1) for 1≤i<n, and N_n → P_1.
2. N_i → N_(i−1) for 2≤i<n, and P_(n−1) → N_(n−1).
3. P_(n−r+1) → P_(r+1) for 1≤r≤floor((n−1)/2).
4. N_r → N_(n−r−1) for 1≤r≤floor((n−2)/2).

Request just N_floor(n/2) and P_(floor(n/2)+1).

A regression configuration consisting of P_i and N_j with i>j is
called triangular. The initial partial target is triangular. Reverse
the actions above. A triangular state can move inside the triangle by
i→i−1 (if i−1>j), j→j+1 (if j+1<i), or the two shortcut moves
i→n−i+2 and j→n−j−1 in the indicated ranges. Its ONLY possible exit
from the triangle is (i,j)=(n,n−1), by regressing N_(n−1) to
P_(n−1), yielding two positive tokens P_n,P_(n−1). The exit
P_1→N_n is not available inside the triangle, because i>j≥1.
Moving to a conflicting complement is invalid.

Order all binom(n,2) triangular states as follows. For r from
floor(n/2) down to 1, list the column

    (i,r) for i=n−r,n−r−1,...,r+1

(omit it when empty), then the row

    (n−r+1,j) for j=r,r+1,...,n−r.

Each state appears exactly once: its layer is min(j,n−i+1).
The first state is the requested pair and the last is (n,n−1).
Consecutive states are connected by a legal regression move: column
descents, its bottom-to-row upward shortcut, row ascents, and the
row-end downward shortcut into the next outer column.

Every other triangular move is backward in this ordering:
* i→i−1 advances one on its column; from a row it enters an earlier
  column or a strictly inner (earlier) layer.
* j→j+1 advances one on its row; from a column it enters a strictly
  inner layer.
* i→n−i+2 is the next move precisely at a column bottom j=i−1;
  otherwise it goes to a larger i earlier on the same column.
* j→n−j−1 is the next move precisely at a row end i=j+1;
  otherwise it goes to a smaller j earlier on the same row.

Thus every path from the first state to the exit needs at least
binom(n,2) moves (including the exit). This lower bound is attained
by following the ordered list and exiting.

After the exit, follow the ancestry of the required P_n token,
even if it merges with the other token. To attain an initially true
literal, its only exit from the positive literal subgraph is
P_1→N_n. All descending index moves are by one, and shortcut moves
only increase the index. Its ancestry needs at least n moves to
reach N_n. This is attained by moving P_n to P_(n−1), merging,
descending to P_1, and exiting. Hence every successful regression
route needs at least binom(n,2)+n and one attains it.

Together with the upper bound this gives the exact universal value
**D_2(n) = n(n+1)/2 for every n≥2**.

Independent regression code replayed this explicit family for
n=2..60, all distances match. Ordinary cube BFS independently
verified the n=3..7 evolutionary maxima. The source family does
not provide a 51-move full state example on seven variables.

Novelty calibration: Edelkamp et al. 2026
https://arxiv.org/html/2602.08708v1 explicitly models fully
specified goals (Section STRIPS 1^1) and discusses quadratic
families of complete-goal instances. The paper gives no
two-literal partial-goal theorem or dominator argument. Initial
literature search found standard regression, not this exact
bound. This is a mathematically established result in our
research; claim of first publication requires broader review.

## Combining the source-SCC condition with exact counted projections

For an exact-51 minimal representative, at least three source SCCs
must occur in the full target-induced virtual unary literal graph.
A local quartet retains the 12 possible directed edges between the
four target literals. Count the full quartet validity constraints,
semantic redundancy and controlled corridor exclusion jointly with
these edge masks and unconditional flags. Canonicalize each
(goal, flag mask, target edge mask) tuple under variable permutations
by sorting the per-variable goal/flag category and minimizing the
edge mask within equal category groups. The 24/tie-divisor weighting
from the sorted full-row enumeration gives exact tuple-orbit counts;
expand by their multiplicities. All 16 unconditioned target-edge
histograms and every previous unconditional-flag count independently
match exactly.

There are 1,701 choices of three disjoint nonempty source SCC vertex
sets on seven labeled variables (up to interchange of the three).
For each, local bounds forbid all incoming arcs to the selected
source sets from outside and require internal strong connectivity
whenever a quartet contains an entire selected SCC. Use Shearer
and a union bound. Unconditioned union is weaker than the previous
bound; conditioning on all 14 unconditional flags and taking the
minimum of both projections and their time-reversed flag strata
gives only a modest further tightening:
**224,305,589,696,458,998,009,596,296,518** necessary normalized
minimal candidate orbits, 2.8946803475e-9 of original. Factor
1.006326 improvement; no global solution. The general exact
D2 theorem is more valuable than this particular numerical cut.

## Implementation correction (13:17 UTC)

The mathematical source-seed upper bound is conditional on the target
state being reachable. It is correct to tighten time windows for
vertices on a proposed actual path. However, the first experimental
solver edit also inserted source_bounds into waypoint's array of
*unconditional guaranteed* reach distances. That is unsound: a
hypothetical vertex outside the actual reachable region need not be
reachable just because its conditional bound is finite. We removed
the extra insertion from waypoint and retain the bound only in
windowok. The prior capped pilot's waypoint-deletion numbers must
not be used as evidence of valid pruning or speed. No completed
exclusion was claimed from that pilot, so the theorem and all exact
candidate-count results are unaffected. Corrected source has
waypoint's original guaranteed-only distances.

## Guaranteed regression forbids whole state subcubes (13:18 UTC)

For a hypothetical exact-51 geodesic from start to target, use any
subset of actions guaranteed to be present. Regress the full target
under those actions. If a reachable regression state Q consists
of two literals and is reached in d<=22 moves, **no vertex of the
hypothetical geodesic may satisfy Q**. Otherwise Q is a reachable
partial goal from start, has a plan in <=28, and the guaranteed
regression suffix completes the target in <=22 more, contradiction.
Similarly a singleton reached in <=43 forbids every state satisfying
it (and refutes an all-variables-used path immediately). Union these
forbidden subcubes with the same condition in the time-reversed
system, then constrain exact-length path state domains. This is
stronger than testing only whether a pair Q is a subset of the
target literals.

Independent direct BFS controls on exact and relaxed selected-rule
subsets: 600 complete shortest-path DAGs, 22,380 geodesic states,
1,440 forbidden states; no false positive. Corrected window-only
solver same 83-state starting frontier/50,000 cap: source window
85015 tightened states in 1.800s; new regression forbidden 37,978
forbidden-state occurrences and 370 direct cuts in 2.151s. Both
UNKNOWN. No end-to-end speed claim.

## Adaptive guaranteed-graph refinement (13:25 UTC)

If two initially false literals p,c have a common reachable initially
true terminal in the reverse dependency graph, with false-only
interiors, their pair can also be achieved in <=n. Choose two paths
forming an in-arborescence toward that terminal and merge when they
meet. If their first meeting is the terminal and its complement lies
on one branch, move that branch first; the other avoids its complement.
If there is an earlier meeting, merge there before moving to the
terminal. Traversed false vertices are distinct except at the merge,
so at most n moves.

For any guaranteed graph subset A, a coordinate pair can contribute
no hard configuration to the upper-bound count if (a) p can reach an
initially true literal in regression while avoiding c, (b) c can
similarly avoid p, and (c) they have a common reachable terminal as
above. Each test remains true after adding actual rules. Let H be
the number of coordinate pairs not discharged by this test. The
same proof as before gives D2<=n+H in any actual completion, and
individual mixed or both-false easy pairs have bound n. Both-true
pairs have bound 0. Compute reach tests by deleting each false
literal in turn and compute common terminal sets by false-only
closure from each initially true literal in the forward graph.

Independent actual random graphs and random guaranteed subsets:
553,448 reachable pair checks, 8,508 improved graph-specific
bounds among 18,000 trials n2..7. All pass. In a sparse ongoing
solver frontier the adaptive test made no further cut in the
50k sample, overhead, so it is optional rather than default.

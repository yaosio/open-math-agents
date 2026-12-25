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

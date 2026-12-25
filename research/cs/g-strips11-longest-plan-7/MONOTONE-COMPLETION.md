# Uniform goal completion by literal activation (Dec25 13:02 UTC)

Let T be already satisfied literals of a target state and hold their
variables fixed. For an unfrozen required literal e, build the
reverse literal dependency graph, removing complements of T.
Let A_d be the literals that can reach e in at most d arcs in this
restricted graph (including e at d=0).

The worst-case cost of attaining e over **every** state agreeing
with T is exactly the smallest d such that A_d contains an element
of T or both signs of some unfrozen variable. If neither ever
occurs, the worst-case cost is infinite.

Indeed, in each state the cheapest single-literal attainment cost
is exactly the shortest literal-chain distance from some true
literal in that state. Necessity follows by tracing the final write
of e and recursively the final write of its single guard. Sufficiency
follows by executing the chain, skipping any action whose effect
is already true. Removed complements ensure the frozen variables
are preserved. Every state agreeing T contains one literal of each
free variable. A set of literals intersects every such state iff
it contains a known true literal or both signs of some free variable:
otherwise choose the opposite sign for each mentioned free variable.
This proves the minimax formula. If finite, cost <=n-|T|, because
a shortest path from the first initially true literal uses only
previously false literals after that point, one per free variable.

Let C(T) denote an upper bound on uniform completion cost from any
state satisfying T, with monotone freezing of additional target
literals. Set C(all)=0 and compute backwards on subset lattice:

 C(T) = min_{e outside T} (activation(T,e) + C(T union {e})).

This is an upper bound for a valid sequential strategy; it need not
be the exact optimal policy because adaptive order choices could help.
For any reachable full target, any two of its literals are reachable
as a partial goal and cost at most n(n+1)/2 (see TWO-TOKEN-BOUND.md).
Therefore if some two seed literals have finite C, the full target
cost is <= n(n+1)/2 + sum_{j=1}^{n-2} j = n^2-n+1.
For n7 this is **43**, so any exact-51 witness must fail all such
uniform monotone completion orders from all one/two-literal seeds.
One seed costs at most n plus sum_{j=1}^{n-1} j = n(n+1)/2.
Additionally replace universal seed bounds by the actual available
guaranteed partial-goal distances, even for seed sets >2, via a
subset minimum transform of known exact state distances.

This holds for any guaranteed unary subgraph of a completion,
and for the time-reversed system. It complements source-SCC
seed reachability by allowing temporary non-goal values of
unfrozen coordinates and activation from either sign of a free bit.

Independent explicit-state random controls compared minimax
activation exactly to every state agreeing with T: 19,360
activation checks, 63,086 reachable complete-target upper-bound
checks for n2..7, all passed. Known paper-equivalent 50 guide has
35/128 targets provably <=50 with this criterion; new hard-partial
guide 75/128, sharp D2 family 45/128. These are restricted measured
counts, not global exclusion. Direct solver 50k pilot +3 direct
cuts and overhead2.439s compared with source-window solver1.572s;
both UNKNOWN, no net speed gain. Larger guaranteed seed variant
uses subset minimum transform and is being tested separately.

Implementation correction: the source-seed and uniform-completion
bounds assume target state reachability. Only use them in exact-path
window restrictions or for the actual reachable endpoint, not as
guaranteed paths to arbitrary states. An initial script edit inserted
these conditional bounds into waypoint shortcut propagation as
well; that insertion was unsound, removed. All earlier source-window
and monotone node-cap pilots were UNKNOWN; their shortcut-deletion
counts must be disregarded. The general theorems, independent tests,
SAT filters, entropy counts and constructive searches are unaffected.

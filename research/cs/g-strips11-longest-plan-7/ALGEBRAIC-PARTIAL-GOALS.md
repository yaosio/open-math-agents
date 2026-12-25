# Algebraic partial-goal bounds and exact width search (Dec25)

## General theorem

For an arbitrary binary unary-precondition, unary-effect planning task
with n variables, every reachable conjunction of at most k goal
literals has a shortest attainment plan of length at most

    D_k(n) <= sum_{j=1}^k binom(n,j).

This recovers D1<=n and D2<=n(n+1)/2 by a much shorter independent
argument than the two-token dominator proof; the explicit construction
in TWO-TOKEN-BOUND.md shows D2 is sharp. For k=3,n=7 the bound is
63, so it does not settle the full 51-move target.

Proof. Take a shortest goal attainment plan, with state sequence
s_0,...,s_d. Regress the goal through its actual suffix to obtain the
weakest precondition Q_i at s_i. Each action in a shortest plan must
have its effect literal in the current regressed conjunction: if
not, it can be removed and the remainder executed from that state.
Since an action has at most one precondition literal, regression
substitutes that guard for the effect (or removes the effect for an
unconditional action). Thus |Q_i|<=k. Further, Q_i holds at s_i
but at no s_j with j<i, since the suffix could then be used earlier,
giving a shorter plan.

Over GF(2), write the indicator of a conjunction Q as the product
of x_v for positive literals and (1+x_v) for negative literals.
Its multilinear polynomial has degree <=k. The space of such
polynomials has dimension R=sum_{j=0}^k binom(n,j).
The evaluation matrix of Q_0,...,Q_d at s_0,...,s_d is triangular
with 1s on the diagonal (Q_i(s_j)=0 for j<i). Consequently its
rank is d+1 and cannot exceed R. This proves the bound.

The same reasoning applies whenever the weakest preconditions
along an optimal plan have indicators belonging to a fixed
finite-dimensional linear space. For finite-valued variables,
using an indicator basis with d_i-1 nonconstant coordinates
for a domain of size d_i gives dimension at most

    R = sum_{|S|<=k} prod_{i in S}(d_i-1).

(Requires the same regression arity property.) No claim that all
k>=3 bounds are tight.

## Graph-specific rank caps

Let F be an available supergraph and H be a guaranteed subgraph.
Let R_F be the rank of degree<=k feature rows of all states reachable
in F from the source. Let r_H(b) be the feature rank of states reachable
in H within b actions. Then, conditional on the actual k-goal
being reachable, its exact distance satisfies

    d <= min(R_F-1, min_b [ b + R_F - r_H(b) ]).

Reason: for i>b, each Q_i vanishes on every guaranteed state
reachable within b; by shortestness it also vanishes on every
earlier path state. Thus the d-b feature rows after b are independent
modulo that early span. For b>=d the inequality is trivial.
This is stronger than a state-count bound because distinct state
rows can be algebraically dependent. The quotient dimensions are
nondecreasing in k by projection. Therefore if the degree-k cap
already >=51, no larger degree can improve below 51. This statement
is conditional, not a guaranteed path to arbitrary vertices.

Use the cap in guaranteed regression: if a guaranteed suffix of
length h has a precondition Q with <=k literals and cap_k+h<=50,
then no state satisfying Q can occur on a shortest-51 path, because
Q would be reachable and could be attained within cap_k. Apply in
both directions. The cap is part of the memo key.

42,000 independent random actual/available/guaranteed profile checks
matched both rank implementations; in 4,750 of 6,000 sampled graphs
the degree-3 cap was <=46. These frequencies are not global search
exclusions. On hard known guides with actual graph fully available
and guaranteed, degree-3 feature cap coincided with exact D3 in all
nine tested cases (27 for paper50, 39 for hard three-goal guide,
36 for new hard-count counterexample). Degree-4/5/6 occasionally
looser.

## Exact breadth-first algebraic novelty search

Run BFS but retain only states whose degree<=k monomial feature rows
are linearly independent of previously retained rows. A rejected row
is a linear combination of retained rows of no greater BFS depth.
Any conjunction of <=k literals true at that rejected state must
then be true at at least one of those earlier/equal-depth retained
states (its polynomial evaluates nonzero on the combination).

This suffices for optimality for every reachable <=k-literal goal.
Along an optimal plan each suffix Q_i is in the feature space.
Starting from a retained state at the optimal depth satisfying
Q_i, generate the next action. If the successor is rejected, a
retained state no later than that depth satisfies Q_{i+1}.
Its depth cannot be strictly smaller, otherwise the optimal
goal plan were shorter. Repeat. In particular some retained
state at the optimal depth satisfies the full goal.
At most R states retained, each expanded once; fixed k gives a
polynomial bound. If rank reaches R no further states can be novel.

Related prior work: IW(k) width search (Lipovetzky/Geffner),
https://www.ijcai.org/proceedings/2021/702, retains states that
make a new tuple of <=k literals true. An IW-novel state is
necessarily linearly independent of earlier rows because its
novel tuple indicator separates it. Thus the very same R bound
also improves the crude tuple-count upper bound on IW's retained
states for binary variables. Importantly rank rejection can be
*weaker* than signed tuple-novelty rejection, so this does not
establish rank search as a uniformly better algorithm. The
rank dimension supplies an early termination condition for IW
as well. The algebraic representation provides a different
proof/upper bound and graph-specific refinement. Initial literature
search found standard width and transition-length upper bounds
(https://ijcai.org/proceedings/2013/348), not the precise rank
argument, but field novelty is unconfirmed.

## Reproducible benchmarks

algebraic_width_search_fair.cpp enables appropriate early termination
for both IW and rank. On 2,400 random cases n3..10, all 340,000 exact
partial-goal distances agreed with ordinary BFS. Rank did not
retain fewer states than IW in these controls.

One dense random n20, k=3 task (full reach; seed1415):
 ordinary BFS 1,048,576 retained, 19,668,992 generated, 0.257s;
 optimized signed-tuple IW 1,336 retained, 15,586 generated, 0.00796s;
 rank novelty 1,351 retained, 15,606 generated, 0.00616s.
Search time only (not goal profile construction); one concurrent
measurement, no claim of a stable advantage over IW.
The all-goal IW/rank profiles agree; 128 independently sampled
goals matched full BFS. Unconditional graph same n,k:
BFS 0.378s, IW 0.00198s, rank 0.00271s (both 1,351 states).
The major reduction vs ordinary BFS comes from partial-goal
structure; IW is already very efficient.

## Adversarial three-goal tests

A tempting shortcut "at most 18 reachable three-literal state
patterns have distance >28" is FALSE. Independently full-BFS
verified three-rank-counterexample-1408.rules: 32 above28,
19th-largest31, D3=36, full40. Peak second distance on same
three coordinates was28; six million targeted experiments
did not find two patterns above28, but no theorem. Five million
targeted 12th-rank tests found max33, none >35; not a proof.
A first-merge length<=18 is also false (24 observed).
Do not base the global lower/upper proof on these conjectures.

Original target remains unsolved. The rank bound is useful
general math and an independent proof of the two-goal upper
bound, not an exact D3 bound.

## Dual rank calculation and search pilot

Degree-k and degree-(n-k-1) evaluation-column spaces on the entire
Boolean cube are orthogonal over GF(2): any monomial product has
degree <n and sums to zero across the cube. Their dimensions add to
2^n. This is standard Reed-Muller duality. For any subset X of rows,

    rank_k(X) = |X| - R_(n-k-1) + rank_(n-k-1)(X complement).

For n7, degree>=4 calculations now use complementary degree<=2;
degree6 is min(|X|,127), degree7 is |X|. The dual algorithm matched
all 42,000 independent controls exactly. With full 51 target and
available/guaranteed graph caps, the ordinary rank pilot and dual
variant visited the same 50,000 nodes with identical outcomes:
2,431 direct rank cuts, 160,309 additional forbidden-state
occurrences, 2,639 total regression cuts. Ordinary 4.350s, dual
3.884s. On a fixed source template, same 50k states, identical
cuts and outcomes, 4.327s ->3.374s. Previous simpler full-root
lookahead 2.068s/50k, so this is still more expensive per node;
global speedup unmeasured. All pilots UNKNOWN. No 51.

# Exact graph criterion for conjunctions of tuple comparisons

Original question: https://mathoverflow.net/questions/106892/generalization-of-order-dimension-and-interval-orders
LTS: https://lefttosolve.com/p/mo-106892

The official formal target only checks the four-inequality identity for two ordered
real endpoints. That identity does not characterize generalizations. This archive
addresses the broader question for arbitrary **conjunctions** of strict coordinate
comparisons, not disjunctions/arbitrary Boolean combinations. No claim is made that
this is the first discovery or an accepted LTS solution. A source and wiki search initially found no directly matching classification. A subsequent GitHub review search found [siddsg7’s prior comment](https://github.com/lefttosolve2/open-math-agents/issues/216945#issuecomment-7569871184) giving the unrestricted and sorted classification and a broader Boolean framework, and [chalu72’s proposed corrected statement and checked proof](https://github.com/lefttosolve2/open-math-agents/issues/386599) of the unrestricted finite classification. Credit those earlier contributions. This archive independently formalizes the sorted classification, heterogeneous composition and arbitrary natural-valued index types, with an ordinary Catalan count and quadratic algorithm; it does not claim priority for the shared mathematics.

## Exact result (Lean checked)

Given a relation E between coordinate indices, define x <_E y iff x_i < y_j for
every edge (i,j) in E. For natural-valued tuples (even infinitely indexed):

- E,F,G may connect three different coordinate types. The implication
  x <_E y and y <_F z implies x <_G z universally iff every edge of G factors
  through two edges, one in E and one in F.
- For a nonempty E the strict-order criterion is exactly E contained in E composed
  with E. If an edge fails to factor, values in {0,1,2,3,4} give a counterexample.
- Irreflexivity follows from a smallest positive difference x_j-x_i along an
  edge if x <_E x: any factorization produces a smaller positive difference.
  On finite coordinate sets this also rules out self-loops for any linearly
  ordered values, by ranking each coordinate among all coordinates.

For sorted tuples (monotone coordinates), intermediate comparisons may follow
the index order. An edge (i,j) factors iff there are E- and F-edges (a,k),(l,b)
with i<=a, k<=l, b<=j. The same five-value witness is monotone.

**Stronger finite sorted classification.** On n ordered coordinates a
conjunction defines a strict partial order iff E is nonempty and every (i,j)
in E is dominated by a backward/diagonal edge (a,b) of E with i<=a, b<=a, b<=j.
For such an order, all forward edges can be deleted without changing it.
Proof: if any edge lacks a dominating backward edge, choose a dominating E-edge
of minimum forward gap b-a. Two-step factorization either creates a dominating
backward edge or a strictly smaller forward gap. The reverse implication uses
the same backward edge twice.

Each backward edge (a,b) means the interval [x_b,x_a] precedes [y_b,y_a].
Thus every strict order in this sorted conjunctive class is an intersection of
interval precedences. No new primitive comparison direction is needed.

## Algorithm and ordinary combinatorial count

Unsorted test: Boolean matrix multiplication E² and containment E <= E²;
O(n³) using ordinary loops, rather than enumerating triples of 5^n tuples.
Sorted test: a two-dimensional prefix/suffix OR table
D[i,j] = (E[i,j] and j<=i) OR D[i+1,j] OR D[i,j-1], with zero boundary.
Every present E[i,j] must satisfy D[i,j]; also require nonempty E.
O(n²) time and memory; O(n) working space for row streaming if the input permits.
These complexity bounds are ordinary algorithm analysis, not Lean claims.

Remove all dominated (weaker) backward edges. The remaining antichain is unique:
a comparison not dominated by another set has a two-level threshold witness
(on ordered x set x_a>=1 exactly when a>=i; on y set y_b=1 exactly when b<=j).
Thus distinct conjunction orders correspond to nonempty antichains in the
triangular interval containment poset, which has Catalan(n+1) antichains.
Indeed k incomparable intervals have strictly increasing left and right endpoints
with b_r<=a_r. The standard ballot reflection count is
binom(n,k)^2 - binom(n,k-1) binom(n,k+1); summing gives Catalan(n+1).
Therefore there are Catalan(n+1)-1 distinct strict orders. This count is an
ordinary corollary; it is not included in the Lean proof.

## Reproduction

- source/CrossOrder.lean: exact composition, strict-order and sorted classification
  theorems. Checked in Lean 4.33.1 with Mathlib, only standard axioms.
- source/replay.py: finite independent check of all 2+16+512 graphs in both
  unsorted and sorted 1,2,3-dimensional domains, using direct relation rows
  on all 5-valued tuples (not used in proof).
- notes/check.log, notes/replay.log: recorded output.

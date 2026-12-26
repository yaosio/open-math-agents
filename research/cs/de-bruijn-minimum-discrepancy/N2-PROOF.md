# All alphabet sizes for order-two minimum-discrepancy de Bruijn sequences

**Ordinary mathematical proof, not yet a formal Lean proof of the infinite statement.**
The order-two portion of the LTS conjecture follows for every alphabet size k≥5
(and k=2 by the binary construction). The excluded k=3,4 are not asserted.
The overall problem for n≥3 remains open. The construction below uses only
elementary finite permutation operations and explicit Latin squares; it does not
depend on a SAT search beyond six small seed certificates. Independent Python
constructor/verifier: db_full_n2.py. It reads dbextend-seed.json,
dbextend-certificate.json (first five extension paths only), dblayer-5-3.json.
The proofs and verification programs here are original derivations; the
cutting operation is Tillson's standard one (see references).

## 1. Path arrays and discrepancy

Write a *path array* of order m for m permutations of m symbols, whose
consecutive directed arcs partition all m(m−1) ordered pairs of distinct
symbols. Every symbol starts and ends exactly one row: its total outdegree
and indegree are m−1 and it occurs exactly m times. Thus the map f from row
start to row end is a permutation. Call an array **cyclic** if f is a
single m-cycle.

Concatenating its rows according to f gives a cyclic word of length m².
All unequal-symbol pairs occur inside rows exactly once. Each boundary repeats
its common symbol, so the m equal-symbol pairs occur once too. A circular
interval can be written as whole permutation rows and at most two partial
rows; each partial row contributes at most one to any signed pairwise count
difference. Hence discrepancy ≤2. For intervals longer than one full word,
remove full copies, which contribute zero. The bound is attained by any
equal-symbol pair.

We prove existence of cyclic path arrays for all k≥6 by strong induction.
The finite k=5 exception to this *sufficient construction* is handled by the
explicit verified 25-letter word in dblayer-5-3.json. The two-letter word
0011 is another direct witness.

## 2. Alternating paths from a Latin square

For each m≥3 there is a Latin square L of order m with a transversal,
i.e. cells (i,t(i)) meeting every row, column and value exactly once.
For odd m take L(i,j)=i+j mod m and t(i)=i.
For even m=q+1, q odd≥3, begin with the idempotent square
K(i,j)=(i+j)/2 mod q. Extend by a new symbol e=q: replace its diagonal
entries by e, place i in (i,e) and (e,i), and e in (e,e).
The off-diagonal shift (i,i+1 mod q) together with (e,e) is a transversal.
Indeed K(i,i+1)=i+1/2 runs through all old values.

Use two disjoint copies A and B of Z_m. For each color r (a value of L),
let F_r(i) be the unique column j with L(i,j)=r. Relabel the B columns so
column t(i) is B_i. Draw the alternating directed Hamilton cycle
  A_i -> B_{t^{-1}(F_r(i))} -> A_{i+1}
for each i modulo m. Every cycle visits every A and every B once. All m
cycles partition the 2m² cross-group arcs: each row and each column of the
Latin square has every color once. For every color r, cut the unique
transversal arc A_i -> B_i belonging to that color. We obtain m alternating
Hamilton paths, one from B_i to A_i for each i, partitioning all cross-group
arcs except the directed matching {A_i->B_i}.

### Doubling lemma
Given path arrays P,Q of order m, concatenate each A-row of P ending at
A_i with the B-row of Q starting at B_i. These m heavy rows use all
within-group nonloop arcs and exactly the directed matching above. Adjoin
the m alternating rows. The result is a path array of order 2m. If f and
g are the endpoint permutations of P and Q, its endpoint map is
  A_i -> B_{g(f(i))},   B_i -> A_i.
Therefore its cycle structure is obtained by doubling every cycle of gf.
It is cyclic iff gf is a single m-cycle.

## 3. Odd extension: 2m+1 from *any* path array of order m

Given P, choose a last arc u->v; relabel u=0,v=1. Let Q be P with every
row reversed and then labels 0 and 1 exchanged. Thus P has last arc 0->1
and Q has first arc 0->1. Form the doubled array R as above, without
requiring its endpoint map to be cyclic. Its heavy rows are indexed by
the A endpoint/B start i, and its alternating rows by their B start i.

Consider the Hamilton path through the 2m symbols
  B_0 B_1 A_2 B_2 A_3 B_3 ... A_{m−1} B_{m−1} A_0 A_1.
Its BB arc B_0->B_1 belongs to heavy row 0 and AA arc A_0->A_1 belongs
to heavy row 1. Every matching A_i->B_i for i≥2 belongs to heavy row i.
The remaining m−1 arcs are B_i->A_{i+1 mod m}, i=1,...,m−1. This arc
belongs to alternating row i, since that row is the cycle whose cut
transversal is A_i->B_i. Thus the path is rainbow: it takes exactly one
arc from each row except alternating row 0, which starts at B_0.

Adjoin a fresh x to every row of R to make directed Hamilton cycles.
The path x B_0 B_1 ... A_1 uses exactly one arc of each of the 2m cycles,
including x->B_0 in the omitted row. Cut those arcs, rotating each cycle
so its cut arc head starts the row and its tail ends the row, and add
the rainbow path as the last row. All arcs partition the complete
directed graph on 2m+1 vertices. Each cut (a,b) makes an endpoint map
b->a; the new row maps x to its end. Consequently the endpoint
permutation is the reverse cyclic ordering of the rainbow path. This
produces a CYCLIC path array of order 2m+1.

## 4. Even endpoint parity from a doubled odd order

We will need a path array of order m (m even) whose endpoint permutation
is even. If m≡0 mod4, use the standard translates modulo m of
  0,1,-1,2,-2,...,m/2.
The adjacent differences are all nonzero residues once; the endpoint
map i->i+m/2 is m/2 disjoint transpositions and therefore even.

If m=2u with u odd≥7, the following construction works from any path
array P of order u. The cases m=6,10 have finite certificates: start
with the seed cyclic array and its Hamilton-cycle augmentation, remove
a suitable old vertex rather than the added vertex (code checks every
row/arc and parity). In this construction:
- adding x to each row of any path array makes a partition of the
  loopless complete digraph into Hamilton cycles;
- at any vertex v the transitions predecessor->successor on the other
  vertices form a permutation; removing v makes a path array whose
  endpoint permutation is the inverse of that transition, with the same sign.

### Mixed-parity Latin square (explicit, with transversal)

Let q=u−2, odd q≥5, and t=(q+1)/2. Start with K(i,j)=t(i+j) modulo q.
Prolong once by e=q at the diagonal as in section 2, obtaining L of order
q+1. Prolong again by f=q+1 at transversal (i,i+1 mod q) for old i, plus
(e,e). Here prolongation means replace every selected cell by the new
symbol, move its old value to the new end of its row and new bottom of
its column, and put the new symbol in the bottom-right. This preserves
the Latin property since selected old values are all distinct.

In the resulting square M row e is the identity permutation with its
last two entries swapped, so has odd sign. Row f consists of
  j-t modulo q (j=0,...,q−1), followed by e,f;
it has even sign because translation on an odd cyclic group has only
odd-length cycles. Thus both row signs occur. A transversal in M is:
  (0,4), (1,e), (2,2), (e,3), (f,f),
  plus (i,i+2 mod q) for i=3,...,q−1.
Its first five values are 2,1,e,3,f. The remaining values are i+1 modulo q.
Hence all rows, columns and symbols occur once (q≥5 is enough). No embedding
theorem or Latin-square conjecture is needed.

### Control one transition sign

Double P with another copy of P, using the mixed-parity Latin square M
in the alternating rows. We may permute M's rows arbitrarily before
constructing these rows, moving the transversal with them. Let X be a new
vertex added to the doubled array to make a Hamilton-cycle decomposition.
Consider the transition permutation at A_0 and divide its other vertices
into S={all other A vertices, X} and the B vertices.

The transitions through A_0 of heavy rows equal the transition σ of the
old P augmented by X, except that the old output X at the terminal row is
replaced by B_0. The transitions of the alternating rows, if the missing
matching arc were restored, form a permutation ρ on the B vertices.
It is the correspondence matching equal Latin values in rows u−1 and 0:
column F_r(u−1) -> F_r(0), with the same fixed B relabeling on both sides.
Its sign is therefore the product of the signs of those two Latin rows.
In the actual doubled graph the one output B_0 is replaced by X, since
that alternating row ends at A_0. Hence the true transition permutation
is the disjoint union σ⊔ρ followed by transposing outputs X,B_0. Its sign
is −sign(σ)sign(ρ).

Because M has both signs and at least three rows, there exist different
rows of equal signs and different rows of opposite signs. Permute them
into positions u−1,0 to choose whichever product makes the actual sign
positive. Remove A_0 from the Hamilton-cycle decomposition. This gives
a path array of order 2u with even endpoint permutation, as required.
No cyclic endpoint hypothesis on the input P is needed here.

## 5. Elementary permutation-cycle factorization

For any even permutation g of a finite nonempty set, construct an m-cycle
f for which gf is also an m-cycle (composition right-to-left).

Decompose g into disjoint cycles. Each odd-length cycle can be treated
on its own: take f=g on that block, so gf=g² is still one cycle.
The number of even-length cycles is even; pair them. On the union of
a pair of even cycles initially take f=g. Then f has two cycles and gf=g²
has four. Right-multiply f by a transposition selecting one element of
each original cycle; this joins the two f cycles and joins two of the
four gf cycles, leaving three gf cycles. Choose one point in each of
these three cycles. Right-multiply by a 3-cycle of those points, oriented
in the order the points occur on the single f cycle. This preserves
that f cycle (following the redirected arcs traverses all three cut
segments in a new order) and joins the three gf cycles. Thus both f
and gf are single cycles on that block. This includes 2-cycles, where
the squares have singleton cycles.

Finally, on each disjoint block f and gf now have one cycle. Repeatedly
right-multiply f by a transposition between the same two blocks; it
joins the corresponding cycles of both f and gf. This gives the desired
m-cycles on the whole set. This is the full-length special case of
Bertram's two-cycle factorization theorem, but the construction above
is elementary and implemented in cycle_partner(). Any two full cycles
are conjugate by relabeling the points in corresponding cyclic order.

## 6. Strong induction and finite bases

The independent finite seed/extension replay yields cyclic path arrays
of orders 6,7,8,9,10,11 (the first five paths in the saved extension
certificate suffice). For m=6,10, removing a different vertex as in
section 4 gives even endpoint permutations; explicit witnesses and
their parity can be checked from those same small arrays (no search
beyond at most m+1 alternatives).

For a new order k≥12 put m=floor(k/2)≥6. By strong induction there is
a cyclic order-m array P.
* k odd: section 3 constructs the cyclic array of order 2m+1.
* k even, m odd: double P with itself. f² is an m-cycle because m is odd.
* k even, m even: choose Q of order m with even endpoint map g by section
  4. In its m=2u≡2 mod4 case u≥7, use the smaller order-u cyclic array
  available by induction. The finite exceptions m=6,10 and m≡0 mod4
  have already been covered. By section 5 choose a full cycle f with gf
  a full cycle, and relabel P so its endpoint map is f. Double P,Q,
  obtaining a cyclic array of order 2m.

Every induction branch uses only smaller orders. This proves the
assertion for all k≥6. Section 1 converts it into the order-two
discrepancy bound and the separately checked k=5 word supplements it.

## References
- T. W. Tillson, A Hamiltonian decomposition of K*_{2m}, 2m≥8,
  J. Combin. Theory B 29 (1980), 68–74,
  https://doi.org/10.1016/0095-8956(80)90044-1 (cutting construction).
- T. Etzion, Hamiltonian decomposition of K*n, patterns with distinct
  differences, and Tuscan squares, Discrete Math. 91 (1991), 259–276,
  https://doi.org/10.1016/0012-365X(90)90235-A (description of cutting,
  zigzag Roman squares, prior literature).
- E. Bertram, Even permutations as a product of two conjugate cycles,
  J. Combin. Theory A 12 (1972), 368–380,
  https://doi.org/10.1016/0097-3165(72)90102-1 (generalizes section 5).
- Original discrepancy conjecture: https://arxiv.org/abs/2407.17367.

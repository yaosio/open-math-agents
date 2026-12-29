# Weighted Vega hosts: all inner orders by finite structural certificates

Status: **ordinary proof with exact rational certificates**, not a Lean
formalization. Together with ANDRASFAI.md this closes the entire Andrásfai
family and all Vega blow-ups at the one-third minimum-degree threshold
under the independence bound in R3.H1. The proof treats inner order
parameter \(k\ge9\) via a uniform compression, and \(2\le k\le8\)
via exact finite linear branch certificates covering **all real weights**.
The original Brandt conjecture, including sparse host regimes, remains
unsolved here.

## Definition and target

Use the Vega graph \(\Upsilon_k^{\mu\nu}\), \(k\ge2\),
\(\mu,\nu\in\{0,1\}\), as in Łuczak–Polcyn–Reiher,
*Strong Brandt–Thomassé Theorems*, §4, https://arxiv.org/abs/2406.10745.
Its inner Andrásfai graph has the three consecutive colors
\[
 R_0,\ldots,R_{k-1},\quad G_0,\ldots,G_{k-1},\quad
 B_0,\ldots,B_{k-2},
\]
with \(G_{k-1}\) deleted if \(\nu=1\). Missing vertices have weight zero.
The cross-color red edges are exactly
\[
 R_iG_j\ (i\le j),\qquad G_iB_j\ (i\le j),\qquad
 B_iR_j\ (i<j).
\]
For each color \(j\in\{R,G,B\}\) there are two hexagon vertices
\(A_j,C_j\), both adjacent to every vertex of color \(j\). The outer
hexagon edges are \(A_iC_j\) for \(i\ne j\), no others. The additional
vertex \(x\) joins all \(A_j\) and \(y\); \(y\) joins all \(C_j\) and
is absent when \(\mu=1\).

All weights are normalized to sum one, representing class sizes in a
blow-up. Write \(w_j\) for inner-color total, \(p_j=A_j+C_j\) for
the mass of an opposite hex pair, \(P=\sum_j A_j\), \(Q=\sum_j C_j\),
\(T=\sum_j w_j\), \(X=w(x)\), \(Y=w(y)\), and \(z=X+Y\).
The total outer mass is \(O=P+Q+z=1-T\).

Assume all actual weighted vertex degrees are at least \(1/3\). Our
goal for \(k\ge9\) is two independent sets with union mass at least
\(1/2\) and intersection mass at least
\[
 \tau=63/500=0.126.
\]
This suffices for the complement to contain every sufficiently large
connected \(n\)-vertex guest with at most \(2n+1\) edges, since the host
has order \(2n-1\), and the overlap bound \(\tau(2n-1)\) exceeds
\(n/4+o(n)\) by a positive linear margin. The needed pathwidth and
embedding facts are proved in ANDRASFAI.md using the primary
pathwidth results at https://arxiv.org/abs/2611.05146.

Suppose, toward a contradiction, there is no such pair of independent
sets. Single independent sets of mass \(\ge1/2\) also immediately
contradict this assumption (use the same set twice).

## Step 1: small color and hexagon masses

For every inner index \(i\) in cyclic coordinates \(0,\ldots,3k-2\),
except \(0,2k-1\) and also \(k-1\) when \(\nu=1\), the three
inner vertices indexed \(i-k,i,i+k\) modulo \(3k-1\) exist and
belong to three distinct colors. Their inner neighborhoods cover each
inner class once, and class \(i\) twice; their outer neighborhoods
cover the six hex classes once. Their degrees add to \(1-z+a_i\).
Since each degree is \(\ge1/3\), their sum is at least one, hence
\[
 a_i\ge z,\qquad z\le T/(3k-3-\nu).
 \tag{1}
\]

When \(y\) exists, \(d(x)+d(y)=O\ge2/3\), so \(T\le1/3\).
When \(y\) is absent, \(P=d(x)\ge1/3\); summing the three degrees
of \(A_j\) gives \(2Q+3X+T\ge1\), hence \(Q+2X\ge P\).
Thus \(T\le1/3+X\). By (1), for \(k\ge9\) this gives \(T<1/2\)
in either case.

If both \(w_j,p_j\ge\tau\), consider two pairs of independent sets:
the two neighborhoods \(N(A_j),N(C_j)\), and the two sets consisting
of the opposite pair \(\{A_j,C_j\}\) united with either of the other
two entire inner colors. Their intersection masses are respectively
\(w_j,p_j\), and their union masses are respectively
\(O-p_j+w_j\) and \(p_j+T-w_j\), adding to one. One pair works.
Therefore if \(w_j\ge\tau\), then \(p_j<\tau\), and the first pair
would have to satisfy \(O-p_j+w_j<1/2\). This would force
\(p_j-w_j>1/2-T\ge0\), impossible. Therefore all \(w_j<\tau\), so
\[
 T<3\tau,\qquad z\le3\tau/23.
 \tag{2}
\]

If \(A_j\ge\tau\), use \(N(x)\) and the neighborhood \(L\) of any actual
inner vertex of color \(j\). Their intersection is exactly the class
\(A_j\). Since \(d(C_j)=d(x)-A_j+w_j\ge1/3\), their union has mass
\[
 d(x)+|L|-A_j\ge2/3-w_j>1/2.
\]
Likewise if \(C_j\ge\tau\), use the independent set consisting of all
the \(C\)-vertices together with \(x\) (valid even when \(y\) is absent),
and that same inner neighborhood. Its mass is \(Q+X\), and
\(d(A_j)=Q+X-C_j+w_j\ge1/3\) yields the identical contradiction.
All six individual hexagon class masses are therefore \(<\tau\).

## Step 2: a unique heavy atom in each inner color

Fix an inner color \(j\) and one side (the \(A\)-side or \(C\)-side)
of the hexagon. Let \(h,l\) be the other two colors. Use the outer
neighborhood \(K=N(C_j)\) for the \(A\)-side, or \(K=N(A_j)\) for the
\(C\)-side. It consists of the two side vertices of colors \(h,l\), all
inner vertices of color \(j\), and a special vertex of mass \(Y\)
or \(X\) respectively. Write this special mass as \(\sigma\).

Consider a cut splitting the ordered color \(j\) into a prefix and a
suffix. At every interior cut, two actual adjacent inner vertices of
the other two colors have neighborhoods \(L_1,L_2\) which partition the
color \(j\) at precisely this cut and contain their respective opposite
hex pairs. Here are the exact correspondences:

- Color \(R\): \(G_s\) uses \(R_{\le s}\), \(B_s\) uses \(R_{>s}\),
  for \(0\le s\le k-2\).
- Color \(G\): \(R_s\) uses \(G_{\ge s}\), \(B_{s-1}\) uses \(G_{<s}\),
  for \(1\le s\le k-1\).
- Color \(B\): \(R_s\) uses \(B_{<s}\), \(G_s\) uses \(B_{\ge s}\),
  for \(1\le s\le k-2\).

Every listed pair is present even when \(\nu=1\), and is adjacent in
the red graph, so its two neighborhoods are disjoint.
Their intersections with \(K\) have masses adding to the constant
\[
 M=|K|-\sigma
   = w_j+\text{side}_h+\text{side}_l
   \ge1/3-z>2\tau.
 \tag{3}
\]
If both intersection masses were at least \(\tau\), both unions would
have mass \(<1/2\) by the no-pair hypothesis. But the union masses add
to \(|L_1|+|L_2|+|K|+\sigma\ge1+\sigma\), a contradiction.
Thus at every interior cut exactly one overlap is \(<\tau\). The other
is \(>M-\tau>\tau\).

At each exterior endpoint (empty prefix or empty suffix), the empty
part contributes only its side hex mass, \(<\tau\); the full part
contributes the complementary mass \(>M-\tau\), by (3).
This endpoint argument does not require a neighborhood of an actual
vertex or its degree bound. It also handles the absent last \(G\) or
\(B\) coordinate. As the prefix grows monotonically from empty to full,
the low side switches exactly once, at a single atom of color \(j\).
The jump is at least \(M-2\tau\).

By (2) this atom has weight at least
\[
 1/3-z-2\tau
 \ \ge\ 1/3-3\tau/23-2\tau\ >\ \tau/2.
 \tag{4}
\]
Since the entire color weighs \(<\tau\), it is the unique atom of
weight \(>\tau/2\). In particular the two choices of hexagon side
force the **same** atom. Write \(H_j\) for its weight and \(r_j=w_j-H_j\)
for the rest of this color. The jump bound gives the two linear
inequalities
\[
 r_j+\text{side}_h+\text{side}_l\le2\tau.
 \tag{5}
\]
Furthermore, whenever an inner window with exterior pair \(p_h\)
contains the heavy atom of color \(j\ne h\), its intersection with
either corresponding \(K=N(A_j)\) or \(N(C_j)\) is at least \(\tau\):
the cut is on the heavy-containing side after the forced switch.
This holds also for the virtual independent set consisting of the
whole other color and the opposite pair of color \(h\), since it
corresponds to the full-part endpoint. The no-pair hypothesis then
forces its union with each of those two \(K\)'s to have mass \(<1/2\).

## Step 3: all three heavy positions are next to each other

Adding the degrees of opposite hex vertices in color \(i\) yields
\[
 1-T-p_i+2w_i\ge2/3,\qquad
 p_i\le1/3-T+2w_i.
\]
If any actual inner vertex of color \(i\) has a neighborhood missing
both other heavy atoms, its degree is at most
\[
 p_i+r_j+r_l\le1/3+w_i-H_j-H_l<1/3
\]
by \(w_i<\tau\) and (4), a contradiction. Let \(r,g,b\) denote the
inner index positions (not the masses) of the three heavy atoms.
The ordered adjacencies now imply
\[
 b\le g\le r\le b+1.
 \tag{6}
\]
Indeed:
- if \(g<b\), \(R_{g+1}\) misses both \(G_g,B_b\);
- if \(r<g\), \(B_r\) misses both \(R_r,G_g\);
- if \(b+1<r\), \(G_{b+1}\) misses both \(B_b,R_r\).
All these vertices exist under the specified conditions, including
the two possible endpoint deletions.

## Step 4: compress without losing any necessary inequalities

Mark positions \(0,k-1,r,g,b\) in the common ordered coordinate.
Between two consecutive marked positions at distance at least two,
aggregate all intermediate positions into a single bucket, separately
adding weights within each color. A gap of length one is unchanged.
The compressed position count \(k'\) is at most nine: five anchors
give at most four gaps, each reduced to length at most two.
The last \(B\) coordinate and possibly last \(G\) coordinate remain
absent as before. All heavy positions remain singletons. Relation (6)
is preserved.

This compression is not claimed to preserve the entire red graph,
nor to be a graph homomorphism. The following specific facts are used:

- Every compressed \(R\)-vertex neighborhood has **exact** weight
  and membership on buckets as the first original \(R\)-vertex
  in that bucket: its neighbors are \(G\) positions \(\ge\) that
  position and \(B\) positions \(<\) it.
- Every compressed \(B\)-vertex neighborhood similarly corresponds
  exactly to the last original \(B\)-vertex in its bucket.
- Every compressed \(G\)-vertex at a marked singleton position has
  an exact original neighborhood.
- For an unmarked \(G\)-bucket, its compressed neighborhood may be
  larger than the original neighborhood of the first \(G\)-vertex
  in that bucket: the new neighborhood includes all its bucket's
  \(R\)-weight rather than just the prefix. It cannot be smaller.
  Thus all compressed vertex degrees are \(\ge1/3\), but these
  unmarked \(G\)-neighborhoods are **not** used in the independent-set
  union inequalities.
- Outer neighborhoods and whole colors, as well as the virtual
  independent sets used above, are preserved exactly. Any pair of
  exact sets therefore preserves its intersection and union mass.

Consequently the following finite linear system is a necessary
relaxation of a failed pair criterion for each compressed pattern:

1. All weights nonnegative summing to one, all compressed degrees
   \(\ge1/3\).
2. All inner-color masses and individual hex class masses \(\le\tau\),
   \(z\le3\tau/23\).
3. Heavy mass and residual inequalities (4) and (5), and
   \(2H_j\ge w_j\).
4. All exact neighborhoods, virtual sets \(p_h\cup I_j\) for \(h\ne j\),
   and both \(A\)- and \(C\)-side cliques with their allowed special
   vertex have weight \(\le1/2\).
5. For each exact inner window of missing color \(h\) containing heavy
   atom \(j\ne h\), its unions with both \(N(A_j),N(C_j)\) have
   weight \(\le1/2\), by the switch argument. Also for any two exact
   independent sets sharing two heavy atoms, their union weighs
   \(\le1/2\), because their overlap exceeds \(\tau\).

All strict inequalities were weakened in this system, so its
infeasibility rules out an actual failure. The 54 possible patterns are
generated in source/vega_heavy_patterns.py: \(k'\le9\), three allowed
heavy indices obeying (6), all gaps between the five anchors at most
two, and at least one gap two unless \(k'\ge9\) (otherwise the original
order could not have been \(\ge9\)). There are 14 patterns for each
choice of \(\mu\) when \(\nu=0\), and 13 when \(\nu=1\).

## Step 5: exact rational certificates

The file source/vega_heavy_certificates.json contains one sparse
Farkas certificate for each of the 54 linear systems. For a system
\[
 A u\le b,\quad u\ge0,\quad \mathbf1^T u=1,
\]
each certificate supplies a nonnegative rational row multiplier \(y\)
and rational constant \(c\), satisfying
\[
 y^T A+c\mathbf1^T\ge0,\qquad y^T b+c<0.
\]
Multiplication and addition of constraints would give a nonnegative
quantity bounded above by a negative number. This proves
infeasibility over the reals.

The exact verifier uses Python's rational Fraction arithmetic; the
matrix has integer entries and its right sides are the explicit
rationals in Steps 1–4. Floating optimization was used only to
discover candidate multipliers, not to verify them. Each certificate
uses only 4–14 rows, and the smallest contradiction margin is
\(29/6000\). Replay:

    python erdos1182-brandt/source/vega_heavy_patterns.py --verify erdos1182-brandt/source/vega_heavy_certificates.json

Expected result: "Exact rational replay: 54 of 54 patterns infeasible".
The verifier checks completeness of the generated pattern list as
well as the multipliers. This is a finite compression **independent
of the actual inner order and weights**, not merely bounded testing.

An independent verifier (standard-library Python only, with a separate
edge-list construction and capped-gap enumeration) also replays the
complete certificate set:

    python erdos1182-brandt/source/verify_vega_heavy.py erdos1182-brandt/source/vega_heavy_certificates.json

Expected result: "INDEPENDENT EXACT PASS 54 patterns; minimum gap 29/6000 ; rows 4 to 14".

## Step 6: the fixed base graphs \(2\le k\le8\)

There are exactly 28 remaining base graphs (seven values of \(k\),
four choices of \(\mu,\nu\)). Their blow-ups can have arbitrarily many
vertices, so a finite graph-order search would be inadequate. Instead
the certificates cover the entire continuum of normalized weights.
In addition to nonnegative weights summing to one and degrees
\(\ge1/3\), they use the independence bound \(\alpha/N\le99/200=0.495\).
This follows from R3's assumption \(50\alpha<49n\), with \(N=2n-1\),
for every \(n\ge50\):
\[
 \frac{\alpha}{N}<\frac{49}{100}\left(1+\frac1N\right)
 <\frac{99}{200}.
\]

The generator source/vega_small_cert.py enumerates maximal independent
sets of the unweighted base graph. It suffices to consider these sets:
any independent set in the blow-up maps to independent base classes,
and enlarging to all clones of a maximal independent set cannot
decrease union or intersection. The no-pair hypothesis gives, for
every pair of distinct maximal sets \(I,J\) with nonempty intersection,
the disjunction
\[
 w(I\cap J)<\tau \quad\text{or}\quad w(I\cup J)<1/2.
\]
Pairs with empty intersection cannot qualify, and equal maximal sets
cannot qualify because their weight is at most \(0.495\).

Each branch certificate uses the weaker non-strict alternatives
\(w(I\cap J)\le\tau\) and \(w(I\cup J)\le1/2\), and carries both
branches. At every terminal leaf a rational Farkas multiplier proves
the corresponding system infeasible in exactly the same sense as
Step 5. Thus every assignment of real weights satisfying all the
necessary assumptions is ruled out.

The independent verifier source/verify_vega_small.py constructs
all base edges from their defining list, enumerates maximal independent
sets by a separate include/exclude recursion, reconstructs each
branch, and checks its terminal rational multipliers. Replay:

    python erdos1182-brandt/source/verify_vega_small.py erdos1182-brandt/certificates

Observed result: 28 bases, 1,834 branch-tree nodes, 931 infeasible
leaves, all independently replayed. The 54 large-order compression
certificates together with these 28 small-base certificates cover
every \(k\ge2\).

## Scope

It follows that every weighted Vega blow-up with \(\delta\ge N/3\)
and \(\alpha/N\le0.495\) has the required independent-set pair, and
hence its complement is universal for the connected sparse guests in
R3.H1 for sufficiently large guest order. By the Brandt–Thomassé
classification, the Andrásfai and Vega proofs together establish the
**entire dense R3.H1 host regime at ordinary-mathematics level**.
R3.H2 and R3.H3 remain separate open regimes. The classification
and recent pathwidth bounds have not been formalized here, so this
does not constitute a Lean proof that can be submitted as solving
R3.H1. No novelty claim.

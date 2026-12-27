# Exclude the cap11 19/30 split with zero even-side centroid

This is an ordinary analytic proof conditional on the established
Walsh cap11 and the exact zero-centroid rigidity in
a49-19-30-parity26.md. No new computational search is needed.

Let B30,T19 ⊂ H=F2^9, with T independently translated to centroid
zero and XOR B=0. Write T*B=J+e, e≥0 mass58, e≤3. Rigidity gives
S=odd support(e), |S|=30, D=(e−1_S)/2 a 14-set. Also
T*S=1_{B^c}+2C, C nonnegative integral mass44. The three allowed
branches from the exact slack identity are:
  A) squared e mass138; |D∩S|13, B∩S=B∩D=empty, Z=0.
  B) squared e mass142; D⊂S, B∩S=B∩D=empty, Z=0 (N=2).
  C) squared e mass142; D⊂S, |B∩S|2, B∩D=empty, Z=1.
Here Z counts unordered distinct B pairs with direction in T.
In every case T contains0. All set indicators below use ordinary
integer arithmetic. The convolution graph uses addition in a
binary group.

The following further exact identity is critical:
    2 Σ_{b∈B} C(b)
       = Σ_{b∈B} T*S(b)
       = Σ_{s∈S} T*B(s)
       = Σ_{s∈S} (1+e(s))
       =60+2|D∩S|.
Hence C has mass43 on B and1 outside B in A; in B,C its entire
mass44 is on B. The S vertex degrees from B are T*B(s)=2 or4:
seventeen/thirteen vertices of degree2/4 in A, sixteen/fourteen
in B,C.

## A general labeled square propagation observation

Use a bipartite graph on distinct copies of B and S, with labels
t∈T: edge b-s if b+s=t. Labels at any fixed vertex are distinct,
including label0 when B and S overlap.

If two edges at b have labels t,u, their opposite square vertex
b'=b+t+u satisfies two distinct representations by T+S.
When b'∈B, the square closes with the original two S vertices
and swapped labels. Similarly two edges at s have opposite
s'=s+t+u represented at least twice by T+B, and close if s'∈S.

If every such square closes, active label sets are identical at
both endpoints of every edge: an additional label at one endpoint
is transferred to the other by the square. Thus every connected
component containing an edge has constant degree and equal numbers
of B and S vertices. Since all S vertices have positive degree
and |B|=|S|, there are no isolated B vertices, and the degree
distribution on B equals that on S.

More generally call a two-edge wedge defective if its opposite
square vertex falls outside its required set. For an endpoint
outside B having h neighbors in S, at most choose(h,2) defective
wedges at B map to it, since every unordered pair of its neighbors
uniquely determines the original wedge. Analogous for outside S.
Across each existing B–S edge, a label present at one endpoint
but absent at the other necessarily arises from a defective
wedge at the former. Each defective wedge contributes at most two
such discrepancies, one along each of its two edges. In particular,
    Σ_edges |degree(b)−degree(s)|
       ≤ Σ_edges |labelsets(b) △ labelsets(s)|
       ≤ 2*(number of defective wedges).
This bound applies without assuming all components regular.

## Spectral inequality

Let f=1_B−1_S. Its total mass zero because the two sets have
equal size. All nontrivial Walsh eigenvalues y=That satisfy
|y|≤11 and y≡3 mod4. Thus (y+5)(y+1)≥0 for all such y.
Parseval yields
    ||T*f||² + 6⟨f,T*f⟩ +5||f||² ≥0.
We use this in each branch. The exact convolution identity is
    T*f = B+S+2D−2C
where the symbols on right stand for indicators, except C.

## Branch B (energy142, disjoint)

Both kinds of square close: T*S can have repeated representations
only on B (C supported B), and T*B only on S (D⊂S).
Degree propagation proves exactly sixteen B vertices of degree2,
fourteen of degree4. Thus C=1 or2 on B and squared norm
16+14*4=72.

B and S disjoint, B has no T-nonzero internal edge by Z=0.
Since T*S=1 on S, S also has no such edge.
Therefore ⟨B,T*B⟩=⟨S,T*S⟩=30, and cross inner product88.
Hence ||f||²=60, ⟨f,T*f⟩=−116.
Since D⊂S and C supported B,
    ||T*f||²=4*72−4=284.
But the spectral inequality requires ≥696−300=396.
Contradiction.

## Branch A (energy138, disjoint, two exceptional positions)

Write d for the unique element of D outside S; it is outside B
also. Write c for the unique point outside B of C multiplicity1.
Then T*B repeated positions outside S can only be d, which has
three B neighbors. T*S repeated positions outside B can only be
c, which has three S neighbors. (Neighbors here include label0.)

S has no T-nonzero internal edge: an edge between two distinct
S vertices would raise T*S above1 at both vertices outside B,
but c is the sole exception. Hence T*S(s)=1 for each s∈S,
and c is outside S. In B, independence follows Z=0 as before.
Thus B,S are disjoint and internally independent.

By the defective-wedge observation, the two exceptional positions
yield at most choose(3,2) wedges each. Therefore total edge
degree discrepancies ≤12.

All S vertices have degree2 or4. All B vertices have even degree,
with degree sum86. A B vertex of degree k≥6 contributes at least
k(k−4) to edge degree discrepancies. Thus at most one B vertex
has degree≥6, and if it exists it has degree6.

Write z for the number of isolated B vertices. If there is no
degree6 vertex, the numbers of B vertices of degree2,4 must be
17−2z,13+z; hence z≤8 and
    Σ_{b∈B} C(b)² =69+2z≤85.
If there is one degree6 vertex, the corresponding numbers of
degree2,4 are18−2z,11+z; z≤9 and
    Σ_{b∈B} C(b)² =71+2z≤89.
Both bounds include only B (not exceptional c).

We have ||f||²=60, ⟨f,T*f⟩=30+30−2*86=−112.
The exact convolution gives squared norm on B
    30−4*43+4 Σ_B C² =−142+4 Σ_B C²,
on S
    30+8*13 =134,
and outside B∪S at most8 (2δ_d−2δ_c squared norm).
Thus ||T*f||²≤4 Σ_B C²≤356.
The spectral inequality requires ≥672−300=372.
Contradiction.

## Branch C (energy142, overlap of size2)

The graph uses distinct copies of B,S, so square closure works
exactly as branch B, including edges with label0. It proves
C=1 or2 on B, squared norm72.

Each overlapping vertex has e=1 (since B∩D empty), and every
B vertex includes its self-neighbor label0. The two overlapping
vertices have one nonzero B-neighbor each, and the unique internal
B edge Z=1 must join them. For S, any vertex in S\B has
T*S=1, so no S-internal nonzero edge can touch it. The two
overlapping vertices are joined by the B edge, now also an S edge,
and neither has any other nonzero S neighbor. Both therefore
have T*S=2 and C=1.

Thus ||f||²=56, ⟨B,T*B⟩=32, ⟨S,T*S⟩=32, and cross inner
product88. Hence ⟨f,T*f⟩=−112. At overlap vertices
T*f=B+S+2D−2C=0 (D absent,C=1). The squared norm is the
disjoint branch's expression 284 minus 4 (two entries counted
separately in each side), namely280.
The spectral inequality requires ≥672−280=392.
Contradiction.

All three possible branches are excluded. Thus an A49 difference
basis with a 19/30 hyperplane cut and the established Walsh cap11
cannot have zero centroid on its 30-point even side. The nonzero
centroid branch is not covered.

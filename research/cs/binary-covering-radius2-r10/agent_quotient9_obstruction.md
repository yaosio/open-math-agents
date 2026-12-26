# No eight four-point fibres with all opposite-pair sums tiling F₂⁶

**Theorem.** There is no family of eight four-element subsets (A_x\subseteq D=\mathbb F_2^6), indexed by (x\in H=\mathbb F_2^3), with the following property: for each nonzero (d\in H), the four unordered-pair sumsets (A_x+A_{x+d}) have size16 and partition (D).

In particular, this rules out the quotient-nine profile for a 50-point difference basis in F₂¹⁰ in which eight labels form an affine 3-space with size-four fibres, and the sole remaining label outside that space has size18. In any nonzero quotient direction of the 3-space, the eight small fibres alone must cover the 64-point kernel, using exactly 64 available pairs. The large fibre cannot contribute there. Thus the required tiling follows. The theorem assumes no affine structure in the four-point fibres.

## 1. Fourier autocorrelation of the tiling

Write (t_x=\sum_{a\in A_x}a\in D) (sum in F₂). A four-set is an affine 2-plane exactly when (t_x=0); otherwise it is an affinely independent tetrahedron.

For every nontrivial linear character (c\in D^*\setminus\{0\}), define
$$
F_x(c)=\sum_{a\in A_x}(-1)^{c(a)},\qquad a_x=F_x(c)/2\in\{-2,-1,0,1,2\}.
$$
The tiling and injectivity of pair sums imply, by summing the character over the four disjoint sumsets,
$$
\sum_{\{x,x+d\}}F_x(c)F_{x+d}(c)=0 \quad(d\ne0).
$$
Equivalently the autocorrelation of the real length-eight sequence (a=(a_x)_{x\in H}) vanishes at every nonzero shift:
$$
\sum_{x\in H}a_x a_{x+d}=0.
$$
The Walsh transform on (H) therefore has constant squared magnitude. Indeed,
$$
\widehat a(u)^2=\sum_{d\in H}(-1)^{u(d)}\sum_x a_xa_{x+d}=\sum_xa_x^2.
$$
All \(\widehat a(u)\) are integers. Consequently \(\sum_xa_x^2=r^2\) for an integer (r\ge0).

## 2. The parity labels must be affine, except one isolated tetrahedron

The parity of (a_x=2-\#\{a\in A_x:c(a)=1\}) is (c(t_x)).
Reduce the *unordered* tiling equation divided by four modulo two. For each (d\ne0), the number of unordered pairs in (T_c=\{x:c(t_x)=1\}) with sum (d) is even.

An eight-point F₂³ subset with all nonzero unordered difference multiplicities even is one of:
- the empty set or a singleton;
- an affine 2-plane of size4;
- the full eight-point space.

Proof: \(\binom{|T_c|}{2}\) must be even, so sizes allowed are 0,1,4,5,8. For size4, each difference has multiplicity 0 or2, and precisely three differences occur. Translating one member to0 shows that the other three are the whole nonzero part of a 2-space: the difference of two distinct nonzero members must be the third. For size5, its complement C has size3. The perfect matching of four edges for any nonzero d leaves exactly (1+m_C(d)) edges in (T_c), where (m_C(d)) is the number of C-pairs of sum d. This is odd for any of the four differences absent from C, contradiction.

The image of the map (c\mapsto (c(t_x))_{x\in H}) is a linear code. If it contains a singleton indicator, every other nonzero word is impossible: adding the singleton to a different allowed word gives weight 2,3,5, or7. Hence it is one-dimensional supported at a single coordinate, and all but one (t_x) are zero. Otherwise every image word is the indicator of an affine hyperplane, or the constant 0/1 word, i.e. an affine linear function on H. Taking a basis of D* shows the vector labels themselves are affine:
$$
t_x=t_0+Lx
$$
for a linear map (L:H\to D).

## 3. One tetrahedron is impossible

Suppose exactly one (A_z) is tetrahedral. Fix any planar fibre (A_y) with affine direction (U_y), and take any character c with (c(t_z)=1). Then (F_z(c)=\pm2). Every other fibre is planar and its Fourier value is0 or ±4. In the tiling equation for (d=z+y), all terms except the unique z–y pair vanish modulo16. Thus (F_y(c)=0), because otherwise that term is ±8 modulo16.

Equivalently every functional annihilating (U_y) must annihilate (t_z). By elementary duality (t_z\in U_y). But all seven planar directions are pairwise disjoint off zero: otherwise a common nonzero internal difference produces a collision in their pair sumset, contradicting its size16. Therefore (t_z=0), contradiction.

## 4. The decisive Walsh-square restriction

We may now use the affine label case. For a nontrivial c, the number N of odd (a_x) is 0,4, or8. If N=8, then every (a_x=\pm1), so \(\sum a_x^2=8\) is not an integer square. Thus N=8 is impossible.

If N=4, let k be the number of entries equal to ±2. Then
$$
r^2=4+4k,\quad0\le k\le4.
$$
The only square possibilities are k=0 (r=2) and k=3 (r=4). The latter is impossible. In fact, since all \(\widehat a(u)=\pm4\), invert the Walsh transform to obtain
$$
a_x=\frac12\widehat s(x),\qquad s(u)=\widehat a(u)/4\in\{-1,+1\}.
$$
The Walsh values of any length-eight sign word s are all congruent modulo4. For nontrivial character x, its sign vector has four negatives; multiplying s by that character changes the count of negative entries by an even integer, so the Walsh sum changes by a multiple of four. Therefore all (a_x) have the same parity, contradicting N=4. We conclude k=0.

**Consequence:** whenever some (c(t_y)=1), every (F_x(c)) is 0 or ±2, never ±4.

Denote by (W_x) the linear space generated by all differences in the four-set (A_x). A functional vanishing on (W_x) has (F_x(c)=\pm4), because it is constant on (A_x). It must therefore vanish on every (t_y). Duality gives the universal containment
$$
\boxed{\operatorname{span}(t_y:y\in H)\subseteq W_x\quad \text{for every }x.}
$$

If two or more fibres are planes, their direction spaces intersect trivially, forcing every (t_y=0). If exactly one fibre is planar, the affine map (x\mapsto t_x) has exactly one zero, hence its linear part is injective of rank3. Its image contains zero, so its span is 3-dimensional. This cannot lie in the single planar direction of dimension2.

If no fibre is planar, the affine label image avoids zero, so (t_0\notin\operatorname{im}L). There is a functional c annihilating \(\operatorname{im}L\) with (c(t_0)=1). This gives N=8, already impossible.

Only the all-plane case remains.

## 5. All eight planes: elementary geometric contradiction

Write each (A_x=b_x+U_x), with U_x a 2-dimensional direction. Injective pair sums imply all eight U_x have pairwise trivial intersections. Their span W has dimension at least5, since they contain 24 distinct nonzero vectors.

Fix a nonzero d. The four pair-sum directions (P_i=U_x\oplus U_{x+d}) have dimension4. Their affine translates are disjoint (tiling D), so any two (P_i,P_j) have sum of dimension≤5, equivalently intersection dimension≥3. If W has dimension6, these four directions span W, and they must share a common 3-dimensional S. To see this without a Grassmann-graph citation, select distinct (P_1,P_2), with sum R of dimension5 and intersection S of dimension3. Some (P_3\not\subseteq R) exists since they span W. Then (P_3\cap R) has dimension3, and the intersections with both (P_1,P_2) must equal this same space, so it is S. For any remaining direction outside R the same reasoning applies; one inside R must intersect (P_3) in at least three dimensions and hence contains S.

Each U_x lies in one of the P_i; since its dimension is2, its intersection with S within P_i has dimension≥1. Eight pairwise disjoint U_x cannot all contain distinct nonzero elements in S, which has only seven. Thus W has dimension5.

Every affine 4-flat in the tiling lies in one of the two W-cosets of D, with exactly two flats in each coset (each coset has size32). Within a W-coset, two disjoint affine hyperplanes must be parallel: if directions differed, their sum would be W and the two translates intersect. Hence some two distinct pair sums have the same 4-dimensional direction P. Their four underlying U_x are distinct and contained in P. Each of the other four U_x must also meet P in at least a 1-space, since (2+4>5). Pairwise trivial intersections would put at least (4\cdot3+4=16) distinct nonzero points in P, which has only 15. Contradiction.

This eliminates the all-plane case, completing the theorem.

No computational search or external mathematical assumption is required beyond finite-dimensional linear algebra and elementary Fourier orthogonality.

# The three KY9 direct lifts: no odd correction of at most 15 flips

**Scope:** all three published 9-variable truth tables in Kavut and Yücel,
[arXiv:0808.0684, p. 9](https://arxiv.org/pdf/0808.0684), extended by
the direct sum with a two-variable bent function. This is a local exact
exclusion, **not** a global nonlinearity upper bound. The proof and
replayer use no solver-dependent claim.

Run `python3 source/ky11_odd_flip_certificate.py` from this directory's parent.

## 1. Walsh reduction

Write the 9-variable sign function as $f(x)\in\{1,-1\}$, and its Walsh
transform $W(u)=\sum_x f(x)(-1)^{u\cdot x}$. Each seed has exactly 210
peaks $|W(u)|=28$. Direct sum with $b(y)=(-1)^{y_0y_1}$ gives the
four blocks $b_y f$, and peak magnitude 56.

We want an **odd** number $r\le15$ of flips that would strictly beat
the lift's nonlinearity 996. This requires max Walsh magnitude at most
54. Affine variants of the two-variable bent function give equivalent
cases under translations/renumberings and sign changes; all four bent
blocks have sign product -1.

If at most two blocks are modified, two unchanged coefficients at an
old peak have magnitude 28. The four rows of the order-4 Walsh matrix
(up to overall signs) contain two rows agreeing on the two chosen
coordinates and cancelling on the other two. Their signed average is
56 in absolute value. At least one has magnitude at least 56. This
argument does not assume any bound on the number of flips in a block,
so it covers the large-single-block caveat.

Otherwise at least three blocks are nonempty. A block contains at most
$r-2\le13$ flips. At any old peak, therefore, its Walsh coefficient
cannot pass through zero or reverse sign. Define its signed correction
$d_y(u)=\sum_{x\,\text{flipped in block }y} f(x)(-1)^{u\cdot x}\operatorname{sgn} W(u)$. Hence its modified magnitude is $28-2d_y$.
The four coefficient signs have negative product. For such a
four-vector the largest absolute Walsh combination is the sum of the
four magnitudes minus twice the smallest magnitude. Indeed the rows
of the 4x4 Walsh matrix, with both global signs, are exactly the eight
sign patterns of positive product; one must disagree with at least one
of the four coefficient signs, and disagreeing only at a minimum
magnitude is achievable.

Consequently max magnitude <=54 implies, at every old peak,
[
D(u)-2d_y(u)\ge1\quad(y=0,1,2,3),\qquad D=\sum_y d_y.
]
Adding the inequalities gives $D\ge2$. The parity of (D) is that
of the total odd flip count, so $D\ge3$.

## 2. Exact weighted dual bound

The replayer contains three nonnegative integer weight vectors $a_u$
on the old peaks, written compactly as 3-rotation/reversal orbits.
It evaluates all 512 signed flip columns $d_x(u)=f(x)(-1)^{u\cdot x}\operatorname{sgn} W(u)$ independently.

For each seed, it verifies
[
Y=\sum_u a_u=5M,\qquad
\sum_u a_ud_x(u)\le M\quad \text{for every }x.
]
Here $M=280,1056,2720$, respectively. Every flip in any block contributes
the same signed column. Since (D(u)\ge3), a putative correction must
satisfy $3Y\le rM$, hence $r\ge15$. All odd $r<15$ are excluded.

At equality $r=15$, every chosen flip must belong to the tight set
of columns with weighted value $M$, and $D(u)=3$ at every peak with
positive weight. The four inequalities then require $d_y\le1$;
the only integer tuples summing to 3 are permutations of (0,1,1,1).
The parity of each $d_y$ is fixed by its block flip count. Thus
exactly three blocks have odd counts and are identically 1 on all
positive-weight peaks, while the other is identically 0 there.
For each odd block, weighted sum (Y=5M) requires at least five flips.
There are only 15 total, so the three odd blocks have exactly five
flips each, and the even block is empty. Consequently each odd block also
must have d_y(u)>=1 at EVERY old peak: if one is negative, the sum of
the other two minus twice their maximum is nonpositive, and the even
block contributes zero, contradicting the inequality.

## 3. Tiny final exact check

For each seed, the replayer enumerates the meet-in-the-middle condition
for five distinct tight columns whose signed sum is 1 at each
positive-weight peak. Equivalently there must be exactly two bad
flips at each such peak. Pack their bad bitmaps into base-8 digits
(one digit per peak). The sum of five has no carry; equality with
the integer having digit 2 everywhere is exactly the required
componentwise condition. Store all two-subset sums and match the
complementary sums of all three-subsets. Require all five indices
distinct (distinct flips in a block) and independently check the signed
sum >=1 at every peak, including those of zero certificate weight.

There are 71/73/86 tight positions and 74/86/85 positive-weight peaks
for the three seeds. Zero matching five-subsets survive the all-peak check in each.
Hence no odd correction at distance at most 15 can improve any of
these specific lifts.

## 4. Restricting the 17-flip branch

For any odd r<25 **provided every block has at most 13 flips**, only three odd blocks are possible: with just one
odd block, $D=3$ is impossible at every peak, so the same weighted dual
gives $r\ge25$. If the fourth block is empty, each odd block must have
$d_y(u)\ge1$ at every peak; the same certificate excludes odd counts
less than 5, and the meet-in-the-middle check excludes count 5.
Thus an empty fourth block needs at least 21 flips.

If the fourth block is nonempty, the three-odd parity pattern and
$d_y\le(D-1)/2$ imply $d_y\ge(5-D)/2$ for any odd block. Weighting
this inequality and using the dual upper bound for (D) gives
$r_y\ge(25-r)/2$ for each odd block. In particular $r=17$ forces
the count partition (5,5,5,2). The sign-wrap caveat at r=17 is also
excluded: if one block has >=14 flips, the other three have total
<=3. If at least three blocks are nonempty, two of the small blocks
have counts (1,1) or (1,0). At each old peak, the maximum absolute
Walsh combination is at least the sum of those two magnitudes
(same Hadamard-row cancellation argument as Section 1), so their
signed corrections must sum >=1. In either case a one-flip block
would have to reduce every old peak. A direct check of all 512 points
for each seed shows no such point exists. The next section closes that branch exactly.


## 5. Complete 17-flip exclusion with weighted slack

For the only remaining count partition (5,5,5,2), the pointwise
inequalities imply:

- Each of the three odd corrections is at least -1. Indeed, for a
  correction <=-3, the sum of the other two odd corrections minus
  twice their maximum is nonpositive, and the even correction is <=2.
- At most one odd correction can be negative: two negative odd
  corrections, even correction <=2, and subtraction of twice the
  maximum cannot leave a positive margin.
- When an odd correction is -1, the even correction must be 2 and
  the other two odd corrections must be equal and >=3. Thus D>=7.

As before, D>=3 at every peak. The total weighted surplus above 3 is
at most 17M - 3Y = 2M. Each negative odd correction requires at least
4 units of surplus and negatives in distinct odd blocks occur at
disjoint peaks. Thus the sum of the three weighted negative-peak
counts is <=M/2. At least one odd block has negative-peak weight
B <= floor(M/6).

In that block, d>=1 except for negative peaks, where d=-1.
Consequently its weighted signed correction is >=Y-2B. If the
five individual column scores are s_x<=M, their total nonnegative
deficit sum(M-s_x) is <=2B. This restricts every candidate point to
deficit <=2 floor(M/6). There are only 149/117/161 candidate points.

The exact replayer source/ky11_odd17_certificate.py checks this one
necessary five-subset condition, rather than enumerating four-block
patterns. It branches on increasing candidate indices sorted by
deficit, pruning using the cheapest possible remaining completion.
It maintains bitmaps of peaks with >=1, >=2 and >=3 bad flips. A fourth
bad flip is forbidden, and the weighted bitmap of >=3 bad flips may
not exceed floor(M/6). Both restrictions are monotone under extension.

The node counts at depths 0..5 are:

- Seed 1: [1, 74, 2917, 11598, 45, 0]
- Seed 2: [1, 72, 2628, 7194, 45, 0]
- Seed 3: [1, 95, 4744, 14822, 45, 0]

All final counts vanish. Therefore no odd correction of 17 or fewer
flips improves any of the three direct-lift seeds. This is exact
local pruning, not a global nonlinearity bound.

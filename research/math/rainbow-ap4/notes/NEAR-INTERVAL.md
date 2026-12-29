# Robust interval obstruction for balanced rainbow-4AP-free colorings

**Theorem.** Let p=4q+r be prime, r∈{1,3}, and k≥0 an integer. Suppose q≥300k+400. If two color classes in a balanced four-coloring of Z/pZ each contain an arithmetic interval of length at least q−k in a common nonzero direction, then there is a rainbow 4AP.

Thus the interval obstruction has a quantitative, uniform stability margin. It does not settle arbitrary color classes.

## Setup and robust connected-core lemma

By an affine transformation and swapping the colors, put the two contained intervals at A0=[0,a−1], B0=[a+g,L−1], L=a+b+g, with q−k≤a,b≤q+1. The gaps have lengths g≤h=p−L. The full classes A,B can have extra vertices outside A0,B0; call their set T and let e=|T|≤2k+2. In either gap, call surviving points the vertices not in T. They belong to E=(A∪B)^c.

Join x,y∈E if some AP contains x,y, one A, one B. A component of size >q+1 rules out balanced rainbow-free completion.

Write the gap preceding B0 as M and the final gap length as H; thus L=a+b+M. Let D=6e+4 and
K=2D+4k+4+max(0,M−q).
Suppose H−2K−2D≥3e+3. Then all surviving points of [L+K,p−1−K] lie in a single component.

Take x=L+t in this core, y=p−1−t+δ with |δ|≤D satisfying y≡x−p mod3. As K≥D, y lies within the gap. If y survives, the AP with d=(y−x+p)/3 and middle points a0=x+d−p,b0=x+2d−p certifies x~y: 0<d<p and
- 3a0=2L−p−1+t+δ≥−4k−4+K−D≥0;
- 3a0≤L−2−K+D≤2q+M−K+D≤3q−3k−3≤3(a−1);
- 3b0=L+p−2−t+2δ≤L+p−2−K+2D≤3L−3, using p−2L≤4k+3;
- 3b0≥2L−1+K−2D≥3(a+M), using 2b−a−M≥q−2k−1−M.
Every listed inequality follows directly from the definition of K.

Two consecutive surviving core points of the same residue class have separation 3j for some 1≤j≤e+1. Choose δ with |δ|≤3e+1 of the required residue such that y survives: there are at least 2e+1 choices of that residue, and at most e holes. The same y is a neighbor of x+3j, since its new δ is δ+3j and |δ+3j|≤6e+4=D. So each of the three residue classes in the surviving core is connected.

For each residue there exists a surviving point at distance at least D from both ends of the core: this interior has length ≥3e+3, giving at least e+1 of each residue. Choose a surviving neighbor y as before with |δ|≤3e+1≤D; y remains inside the core. Its residue is x−p, and since p≢0 modulo 3, the three residue classes are linked into one component.

## Apply the robust lemma to both gaps

Since g≤(p−a−b)/2≤q+k+1, the larger gap has K1≤29k+37 (using D≤12k+16). Also h≥q because the actual two remaining balanced color classes each have ≥q vertices. Hence h−2K1−2D≥q−82k−106≥3e+3.

The larger connected core has at least h−2K1−e surviving points. If this exceeds q+1 we are done. Otherwise
h≤q+1+2K1+e≤q+60k+77,
g≥q−60k−77 (as g+h≥2q).
After swapping intervals, use the robust lemma for the smaller gap with M=h and H=g. Its K2≤88k+113, and g−2K2−2D≥q−260k−335≥3e+3.

## Bridge the two cores despite holes

Set x_s=a+⌊g/2⌋+s for each integer 0≤s≤2e; use the AP x_s−q,x_s,x_s+q,x_s+2q. We show the first and third terms belong to A0,B0 and the second and fourth to the two corresponding core intervals. With q≥300k+400 and q−60k−77≤g≤q+k+1 we have:

- x_s−q≥−k+⌊g/2⌋≥0 and x_s−q≤a−1 since ⌊g/2⌋+2e≤q−1.
- x_s distances from the ends of the small gap are at least ⌊g/2⌋ and g−1−⌊g/2⌋−2e, both ≥K2.
- (x_s+q)−(a+g)=q−⌈g/2⌉+s is nonnegative and ≤q−k−1≤b−1, since ⌈g/2⌉≥k+1+2e.
- (x_s+2q)−L=2q−b−⌈g/2⌉+s≥q−1−⌈(q+k+1)/2⌉≥K1.
- p−1−(x_s+2q)≥q−2+r−⌊(q+k+1)/2⌋−2e≥K1.

The constants here are intentionally conservative. At most 2e of the 2e+1 choices of s can have either x_s or x_s+2q in T (each hole forbids at most one choice per term). Thus at least one AP bridges the two connected surviving cores.

Their combined component has size at least
g+h−2K1−2K2−e≥2q−236k−302>q+1,
contradicting balanced rainbow-free completion. This completes the theorem.

## Stronger variant: density ≥0.997 in quarter-length templates

**Theorem.** Let p=4q+r≥5 be prime, r∈{1,3}. Suppose there exist two disjoint cyclic interval templates A0,B0 of exactly q points in a common nonzero direction. They need not be contained in their corresponding true classes A,B. Define m=|A0∖A|+|B0∖B|. If q≥150m+400, then a balanced four-coloring has a rainbow 4AP. In particular, if each template has at least 99.7% of its designated color, then m≤0.006q, and the conclusion holds for all q≥4000.

This differs from the preceding theorem: missing points inside templates can be scattered arbitrarily. A true color class of size q or q+1 has at most one more point outside its template than the number of missing template points. Thus at most e≤m+2 points of A∪B lie in the two gaps; denote their set by T. Normalize as above, now a=b=q, L=2q+g, g≤h=p−L.

### Connected surviving core despite missing template points

For a pair of templates with intermediate gap M and final gap H, put L=2q+M and define
R=⌈3(e+2m+1)/2⌉,
D=R+3(e+1)≤8m+14,
K=2D+4+max(0,M−q).

Suppose H−2K−2D≥3e+3. Then the surviving points (outside T) of [L+K,p−1−K] are in one component.

The same anti-diagonal AP calculation applies for x=L+t and y=p−1−t+δ with |δ|≤D and y≡x−p mod3. To verify the bounds explicitly, now
- 3a0≥K−D−4≥0;
- 3a0≤L−2−K+D≤3q−3 because K≥M−q+D+1;
- 3b0≤L+p−2−K+2D≤3L−3 because K≥p−2L+1+2D;
- 3b0≥2L−1+K−2D≥3(q+M) because K≥M−q+1+2D.
Here p−2L≤3. These inequalities place the middle points in A0,B0; to guarantee membership in the actual classes A,B, the following choice avoids the missing template points.

For consecutive surviving core points of one residue, x and x+3j with 1≤j≤e+1, choose a δ of the required congruence from [−R,R]. There are ≥e+2m+1 such choices. As δ varies over one residue, y, a0 and b0 are each injective (their respective changes per increment 3 are 3,1,2). Thus e points of T forbid at most e choices of δ; missing points in A0,B0 forbid at most m choices for the AP starting at x, and at most another m choices for the AP starting at x+3j. A choice remains. The second AP uses δ′=δ+3j, bounded by D; hence both APs give edges to their common surviving y. This connects each residue class.

In the interior of the core trimmed another D on each side there is at least one surviving representative of each residue, because its length is ≥3e+3. For such x, every δ∈[−R,R] places y in the core; the same counting argument (only one AP now) finds a surviving y and real A,B middle points. Since y≡x−p mod3 and p≢0 mod3, these edges connect all residue classes. This proves the robust core statement.

### Two cores and bridge

For the larger gap, M=g≤q+1, so K1≤16m+33. Also h≥q, so h−2K1−2D≥3e+3. If its core alone has more than q+1 surviving points we are done. Otherwise h≤q+1+2K1+e≤q+33m+69, and g≥q−33m−69 (since g+h=2q+r).

For the smaller gap use M=h and H=g, giving K2≤49m+101. Then
g−2K2−2D≥q−147m−299≥3e+3,
so both connected-core conclusions apply.

Set x_s=q+⌊g/2⌋+s, for 0≤s≤2e+m≤3m+4, and take the AP x_s−q,x_s,x_s+q,x_s+2q. The four terms lie in A0, the smaller core, B0, and the larger core, respectively. For clarity the relevant margins are:
- x_s−q=⌊g/2⌋+s is in [0,q−1] since g≤q+1 and s≤3m+4.
- For x_s, both distances to the gap endpoints are ≥⌊g/2⌋−1−(3m+4)≥K2, using g≥q−33m−69 and q≥150m+400.
- (x_s+q)−(q+g)=q−⌈g/2⌉+s lies in [0,q−1] since ⌈g/2⌉≤q and ⌈g/2⌉≥3m+5.
- (x_s+2q)−L=q−⌈g/2⌉+s≥q−⌈(q+1)/2⌉≥K1.
- p−1−(x_s+2q)=q+r−1−⌊g/2⌋−s≥q−⌊(q+1)/2⌋−(3m+4)≥K1.

The missing points in A0,B0 forbid at most m choices of s, and the gap holes T forbid at most 2e choices. There are 2e+m+1 choices, so one AP bridges both surviving cores. Their combined component has ≥g+h−2K1−2K2−e≥2q−131m−270>q+1 by q≥150m+400. Therefore no balanced rainbow-free completion exists.

### Finite-case reproducibility (exact interval theorem)

For m=0 with both real classes exact intervals (lengths q or q+1), the more precise theorem in interval-proof.md applies uniformly when q≥120, and check.cpp performs the exact remaining 15,266 cases for 5≤p≤479 using direct AP enumeration and union-find, with no completion-formula assumptions. Run:
    g++ -O3 -std=c++17 check.cpp -o check && ./check
Expected output: All 15266 cases through p=479 have an oversized connected component; min margin over q+1 is 0.
The checker took 3.08 seconds. The zero margin occurs when both remaining classes have size q. This completes the finite obligations only for the exact interval theorem; no claim is made for arbitrary noisy templates below the explicit thresholds.

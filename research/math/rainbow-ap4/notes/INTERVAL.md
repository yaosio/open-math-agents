# Two quarter-length cyclic interval colors are impossible in a balanced rainbow-4AP-free coloring of a prime cycle

**Theorem.** Let p≥5 be prime, q=⌊p/4⌋. If two color classes in a balanced four-coloring of Z/pZ are disjoint intervals in a common cyclic direction of nonzero length (i.e. ordinary consecutive intervals after a common affine change of coordinates), then there is a rainbow four-term arithmetic progression.

This is a restricted, uniform theorem, not the unrestricted balanced rainbow conjecture.

## Graph reduction

For two disjoint classes A,B, let E be their complement. Join x,y∈E whenever some four-term AP consists of x,y, one vertex of A and one vertex of B. A rainbow-free completion requires each connected component of this graph to be monochromatic. Consequently a component containing >q+1 vertices rules out balanced completion. In finite checks one may use the exact maximum remaining class size, which is q if |E|=2q and q+1 otherwise.

Write p=4q+r, r∈{1,3}. Rotate and, if needed, swap interval colors so that A=[0,a−1], B=[a+g,L−1], L=a+b+g, with a,b∈{q,q+1}. The two complementary gaps have lengths g and h=p−L, and we may choose g≤h. Here and below integer closed intervals are used. A valid balanced completion requires 2q≤g+h≤2q+2.

## A connected-core lemma

More generally consider such a pair of intervals with intervening gap length M and final complementary gap length H=p−L, L=a+b+M. Put K≥max(12,M−q+10) and suppose H−2K≥5. Then all vertices of the core [L+K,p−1−K] belong to one connected component.

Take x=L+t with K≤t≤H−1−K, and y=p−1−t+δ for integer |δ|≤4. Such y is in the final gap since K≥12. Whenever y≡x−p (mod 3), set d=(y−x+p)/3, a0=x+d−p, b0=x+2d−p. Then d∈(0,p) and the four-term AP is x,a0,b0,y modulo p.

The following exact expressions and bounds place its middle two vertices in A,B:
- 3a0=2L−p−1+t+δ ≥ K−8 ≥ 0, since L≥2q and p≤4q+3.
- 3a0≤L+2−K ≤2q+M+4−K ≤3q−3 ≤3(a−1).
- 3b0=L+p−2−t+2δ ≤L+p+6−K ≤3L−3 since p−2L≤3 and K≥12.
- 3b0≥2L−9+K ≥3(a+M), since 2b−a−M≥q−1−M and K≥M−q+10.

For each t choose the unique δ∈{−1,0,1} congruent to the required value modulo 3. If x+3 is also in the core, it shares the same neighbor y, because expressing y relative to t+3 changes δ to δ+3∈[2,4], and all the inequalities still hold. Thus each residue class modulo 3 is connected inside the graph. For each residue there exists a representative t at distance at least 1 from both ends of the core (its length is ≥5); its chosen y also lies in the core. These edges connect residue r to r−p modulo 3. Since p is not divisible by 3, all three residue classes are joined. This proves the connected-core lemma.

## Uniform proof when q≥120

Use the larger gap H=h, M=g. Since g≤(p−a−b)/2≤q+1, the core lemma applies with K=12; also h≥q (because the two remaining color classes each have ≥q vertices). If h≥q+26, its core has h−24>q+1 vertices, proving the claim.

Otherwise h≤q+25, and hence g=p−a−b−h≥q−26. Rotate to make the smaller gap final, taking H=g, M=h. Apply the lemma with K=36, giving a core of g−72 vertices.

Now bridge both cores. Set x=a+⌊g/2⌋ and d=q. The four points x−q,x,x+q,x+2q form an ordinary integer AP. They lie respectively in A, the smaller gap's core, B, and the larger gap's core. Indeed:
- 0≤a−q+⌊g/2⌋≤a−1, using a≥q and g≤q+1.
- x's distances from the ends of the small gap are ⌊g/2⌋ and g−1−⌊g/2⌋, both ≥36 as g≥q−26≥94.
- (x+q)−(a+g)=q−⌈g/2⌉ lies between 0 and b−1 as 1≤⌈g/2⌉≤q.
- (x+2q)−L=2q−b−⌈g/2⌉≥q−1−⌈(q+1)/2⌉≥12.
- p−1−(x+2q)=2q+r−1−a−⌊g/2⌋≥q+r−2−⌊(q+1)/2⌋≥12.

The two previously connected cores therefore belong to one component of size at least h−24+g−72=p−a−b−96≥2q−97>q+1. This settles every prime with q≥120.

## Remaining finite cases

The independent C++ checker check.cpp enumerates all primes 5≤p<481, all valid a,b∈{q,q+1}, and all g≤h. For each pair of intervals it directly traverses all APs (t,t+d,t+2d,t+3d) modulo p with 1≤d≤(p−1)/2 (every AP orientation is covered up to reversal), builds connected components with union-find, and checks that the largest component exceeds the maximum possible remaining balanced class size. This is not an open-ended search: it completes precisely the bounded exceptions to the uniform proof. No six-completion formula is used by this checker.

Run: g++ -O3 -std=c++17 check.cpp -o check && ./check

Result: All 15266 cases through p=479 have an oversized connected component; min margin over q+1 is 0. Runtime 3.08 seconds. The zero margin occurs when remaining classes must both have size q.

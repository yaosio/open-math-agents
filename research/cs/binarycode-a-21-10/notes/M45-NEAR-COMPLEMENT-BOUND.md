# A 45-word code needs at most four distance-20 pairs

Partial reduction, not an upper bound of 44. Normalize parity by adjusting one coordinate, preserving the minimum even distance 10 (as in the published upper-45 proof). The resulting 45 rows have even pair distances. Put (t,r,p,q,a) equal to the unordered counts at distances 20,18,16,14,12 respectively and let

$$
 S=a+2q+3p+4r+5t,\quad Q=a+4q+9p+16r+25t.
$$

The odd column-sum bound gives $S\le363$. Since all 210 column-pair sign inner products are odd, their squares sum to at least 210. For the 45-by-21 sign matrix $X$, the total trace $\operatorname{tr}((X^TX)^2)$ equals $21\cdot45^2+2\sum_{i<j}(X^TX)_{ij}^2$ and also $45\cdot21^2+2\binom{45}{2}-16S+32Q$. Comparing gives $2Q-S\ge1320$, hence
$$
 10t+6r+3p+q\ge240. \tag{1}
$$
The distances 18 and 20 form a matching by the triple perimeter bound, and none of their endpoints belongs to a distance-16 edge. Write (s=45-2t), (m=s-2r).

The sum of the sign rows excluding all distance-20 pair endpoints has squared norm at least 21 (odd row count). Therefore
$$
 4r+3p+2q\le b=(s^2+20s-21)/8. \tag{2}
$$
Indeed distance-20 endpoints have no distance-14/16/18 neighbors apart from their own pair. Distance-16 graphs have maximum degree four, with degree-four vertices forming isolated stars, so $2p\le3m$. The same odd norm for the (m) residual rows yields $3p\le(m^2+20m-21)/8$.

Use the local fee/charge lemma from the [published exact upper-45 proof](https://github.com/daniel-munro/leaps-in-bounds/tree/main/formal/LeapsInBounds/Proofs/A21L45), specifically Fees.lean (totalCharge), Geometry.lean, Stars.lean, Force2/3.lean and the excluded 13-row configurations. These are local row-pattern inequalities, so the same proof for a 45-row code replaces the active count by m. Each active row's degree-14 charge is bounded in total by (16m-10p), even discarding the additional nonnegative cubic-row term. Each distance-18 pair has total distance-14 degree at most ten (Far.lean at18); each distance-20 pair has zero. Thus
$$
 q+11r+5p\le8s. \tag{3}
$$
Here the named 13-row exceptions are universally excluded (not a claim that the existing Fin 46 theorem directly applies to Fin 45).

**New short certificate:** multiply (2) by 5 and (3) by 8. With (1),
$$
 4320+p\le180t+5b+64s=4050+(5s^2-108s-105)/8.
$$
If $t\ge6$, then $1\le s\le33$, and the convex quadratic is at most the larger endpoint value, 4272, contradiction. If (t=5), then (s=35,b=238), so $p\le10$. Equations (1)--(3) also give $8r+3p\ge142$, $5r+2p\le90$. The degree bound $2p\le105-6r$ forces $r\le15$; $p\le10$ forces $r\ge14$. If (r=15), then $p\ge8$ but $p\le7$. If (r=14), then (p=10), (m=7); the residual odd-norm constraint gives $p\le\lfloor(49+140-21)/24\rfloor=7$. Contradiction.

All t>=5 eliminated. A small independent exact interval-enumeration replay is in source/m45_near_complement_bound.py. The original proof's local geometry and fee lemmas are credited above; the 45-row moment specialization and weighted combination are this work. The companion-agent found the histogram reduction independently; the direct weighted proof above removes the need for enumerating those histograms. Remaining t=0..4 profiles are still numerous. Higher Walsh mod-8 constraints and a relaxed row-energy LP did not close the remainder. Do not interpret this as a new unconditional upper bound on A(21,10).

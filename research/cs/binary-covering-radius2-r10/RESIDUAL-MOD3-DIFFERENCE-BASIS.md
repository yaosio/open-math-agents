# A second difference basis forced by the multiplicity excess modulo three

General elementary theorem. Let G=F2^(2k), k>=1, J the full group-ring indicator, delta the identity, and let A be a difference basis of G of size a (so each nonzero d occurs as an unordered pair XOR with multiplicity m_d>=1). Define R(0)=0, R(d)=m_d-1. Work in F3[G]. Its convolution square obeys

    a=0 mod3: R^2=R
    a=1 mod3: R^2=2J+delta
    a=2 mod3: R^2=2R+2J.

Proof: write f for A's indicator. Since the group has exponent two, in the commutative characteristic-three group ring f^3=f. Thus f^4=f^2. On the other hand f^2=2J+(a−2)delta+2R. We have J^2=J because |G|=1 mod3, and RJ=eJ where e=binom(a,2)−(|G|−1)=binom(a,2) mod3. Substitute these identities into (f^2)^2=f^2 and simplify for the three residue classes. This gives all three formulas, using 2^2=1.

Consequences:
* For a=1 mod3, {x:R(x)!=0 mod3} is itself a difference basis: at each nonzero d the squared coefficient is 2, so a pair of distinct nonzero-residue directions sums to d.
* For a=2 mod3, the same support with 0 adjoined is a difference basis: outside the support R^2(d)=2, while inside the support use the direction itself plus 0.
* In the latter case, partition nonzero support into P (R=1 mod3) and N (R=2 mod3). The coefficient at 0 gives |P|+|N|=2 mod3, and augmentation gives |P|−|N|=1 mod3. Hence |P|=0 mod3 and |N|=2 mod3. For any nonzero d, let s_d count same-color unordered pairs in P union N summing to d, and x_d count cross-color pairs. Then s_d−x_d=1,2,0 mod3 as d is respectively outside the support, in P, or in N. This provides another necessary coverage system on excess directions rather than on A.

Application to A50 in F2^10: its excess mass is202. Using the proved lower bound of50 points for every binary difference basis (equiv >=49 columns), |P|+|N|>=49, and the congruence sharpens to >=50. If p=|P|, n=|N|, z=1023−p−n, S=binom(p,2)+binom(n,2) and X=pn, the pointwise constraints imply
    S+X >= z+p,
    2S+X >= 2z+p,
    S+2X >= z+2p.
For example, at a zero-residue d, 2s_d+x_d>=2 and s_d+2x_d>=1; at a positive-residue d the bounds are respectively1,2. These are necessary, not sufficient.

Combine with the existing cap m<=11. To bound sum R(d)^2, enumerate p=0 mod3 and n=2 mod3 with p+n>=50, p+2n<=202 and the three pair-count inequalities. Split remaining mass into increments of three allocated to residue1, residue2, and residue0 groups. For fixed group counts and allocation, convexity of squares gives the maximum by concentrating the increments in individual entries up to the cap; residue0 entries are unrestricted in number and each is at most the largest multiple of3 below the cap. This yields the following exact relaxed upper bounds for sum R^2:
    m cap 3  4   5   6   7    8    9    10   11
    bound 404 506 794 962 962 1256 1382 1418 1700
The cap2 case is impossible. Prior elementary cap11 bound was 2020; now 1700 (15.84% lower). This is a stronger global fourth Walsh-moment bound and independent of the tetrahedron lemma. It does not determine the optimum.
The exact auxiliary computation verify_a50_residual_mod3.py uses only integer arithmetic for the bounds and checks the group-ring identity on random covering sets. Independently a50_residual_mod3.py implements the same relaxation as integer optimization, obtaining the same maxima. This is an ordinary mathematical result, not yet a Lean theorem. Scoped literature/Wiki searches found general group-algebra coverage results but no directly matching excess transformation; no priority claim is made.

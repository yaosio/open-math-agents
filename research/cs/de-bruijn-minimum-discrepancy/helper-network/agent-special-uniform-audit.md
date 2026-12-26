# Uniform primitive contact: independent gauge and reconstruction proof

Let `(σ^j v)_a = v_(a-j mod k)`. Anchor W at its pure 0^n run and use prefix counts P_t. Assume balance. A candidate uniform contact at positions t,u with translation difference r requires W[t+i]=W[u+i]+r mod k for 0≤i<n−1. With h^j denoting cycle j's initial quotient height, the contact for each j is

    h^j + σ^j P_t = h^(j+r) + σ^(j+r) P_u   mod all-ones.
    
Thus v=P_t−σ^r P_u, h^(j+r)=h^j+σ^j v in the quotient. Because gcd(r,k)=1, starting h^0=0 determines every row uniquely. Forty-dimensional or other MILP is unnecessary: traverse k−1 generator steps. Closing edge follows automatically since sum over j of σ^j v=(sum_a v_a)·1=(t−u)·1.

A common global height translation changes every h^j by the same vector. This is not just a within-row constant: the enclosing box moves too. For original metric d, subtracting h^0 across all cycles and normalizing each row gives

    d'_ja = d_ja − d_0a + d_0j.
    
This adjusts the lower box face by the same amount: (x'_a−x'_b)=(x_a−x_b)−d_0a+d_0b. Hence all common-box inequalities and all exact contacts are invariant. Triangle inequalities of d ensure d'≥0, and complementarity ensures d'≤n. In h^0=0 gauge use d'_ja=h^j_a−h^j_j. Check all integer metric/common-box inequalities exactly. The k contact edges indexed j→j+r connect every translate, so a balanced lift splices to an optimal word.

## Stronger corollary: contact forces metric gauge-equivalent to its cyclic average

The quotient recurrence implies H^(j+l)=H^j+σ^j H^l for arbitrary j,l (induct along primitive shifts). Define F=(1/k)Σ_l H^l in the rational quotient. Averaging over l gives F=H^j+σ^j F, so H^j=F−σ^j F. Consequently

    d'_ja = F_a−F_(a−j)−F_j+F_0.
    
Averaging over all simultaneous cyclic label shifts eliminates F_(a+shift)−F_(j+shift); the cyclic average is exactly

    dbar_ja = F_0−F_(a−j).
    
Therefore a primitive uniform contact metric is uniquely gauge-equivalent to its cyclic rational average. For even k and odd n this average may be fractional, even though the gauge-reconstructed d' is integral. The recurrence and box tests do not imply every possible lift has a primitive uniform contact; this remains a sufficient structured subclass only.

## Independent exact positive controls

The script `agent_special_uniform_audit.py` tests all four supplied tuples directly rather than using the original direct-search procedure. It verifies closure explicitly, all context equalities, exact height equality for every translated contact, every complement and triangle condition, every translated prefix box constraint, exact gauge identity with previously found metric, and a complete independent cyclic interval discrepancy scan (not merely prefix extrema).

k | r | t | u | closure vector | all contacts verified | Euler witness length | discrepancy
--|---|---|---|---|---|---|---
5 | 1 | 14 | 9 | 5·1 | 5 | 125 | 3
6 | 1 | 17 | 8 | 9·1 | 6 | 216 | 3
7 | 1 | 0 | 17 | −17·1 | 7 | 343 | 3
8 | 3 | 19 | 34 | −15·1 | 8 | 512 | 3

All four pass, and reconstructed d' equals exactly the prior witness matrix transformed by the stated gauge. No external writes.

Reporting caveat: existing verify() returns sorted(map(sorted,contact)), which sorts adjacency rows themselves and destroys the row/vertex correspondence; its connectivity check before sorting is correct, but printed row ordering cannot be read as adjacency for vertex j. Use the independent exact height/contact check if identifying shifts or graph edges.

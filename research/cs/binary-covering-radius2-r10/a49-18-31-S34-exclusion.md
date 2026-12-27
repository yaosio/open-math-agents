# Rule out S34 and all larger odd-support cases of zero-centroid 18/31

Let B18,T31 ⊂ F2^9 be the even/odd sides of a hypothetical A49 difference basis with B centroid0, under established global cap13 and multiplicity cap10. Write T*B=J+e, E=46, e≤9, S the odd support, D=(e−1_S)/2 nonnegative multiset with point cap4.

Parity T*S=1_{B^c}+2C, |C|=(31|S|−494)/2. Counting duplicate representations of T*S in characteristic2 gives an even total number of unordered collisions: each common pair of a T-pair and S-pair with the same nonzero difference contributes two collisions. At each point with r=1_{B^c}+2C, C(r,2)≡C modulo2. Thus C mass is even, forcing |S|≡2 mod4. Earlier bound |S|≥18 applies; we show |S|≤30.

Since B centroid zero, nontrivial B Walsh values x are 2 mod4, T Walsh y odd. Thus (x²−4)(y²−1)≥0, or x²y²≥x²+4y²−4. Parseval gives Σ e²≥134 (as previously derived in a49-even-split-notes.md).

For |S|≥38 we have D mass≤4 and
  Σ e²=|S|+4ΣD²+4D(S)≤ |S|+4|D|²+4|D|.
With |S|=46−2|D| this upper bound is ≤118 for |D|≤4. Contradiction.

For |S|=34, |D|=6. Given cap D≤4 the maximum sum squares is20, attained only by values4 and2 at two distinct points. Every other distribution has squared sum≤18 (direct elementary two largest integer summands argument). In that case Σe²≤34+72+24=130, impossible. Thus D has values4 and2. To reach ≥134, D(S)≥5; necessarily both occupied points belong to S, D(S)=6. It follows Σe²=138, and cross multiplicities r=T*B have one point g with r(g)=10, another h with r(h)=6, 32 other points with r=2, and the rest1.

## Rectangle budget contradiction
An unordered B pair and an unordered T pair of the same nonzero difference d define a rectangle giving exactly two distinct unordered collisions of representations in the cross sum: the two matchings of the pairs give a collision at each of two distinct positions differing by d. Conversely every unordered collision of cross representations comes uniquely from one such rectangle. Total rectangles therefore
    R = (Σ_q C(r(q),2))/2 = (Σe²+E)/4 = (138+46)/4 =46.

Translate T by g so the intersection X=B∩T has size10. Every unordered X pair defines a rectangle (the identical X-pair in both B,T), yielding 45 distinct rectangles, each with one cross collision at0 and one at the pair difference d. If X has a repeated nonzero pair difference, say two distinct X pairs of that direction, the two off-diagonal rectangles pairing one X-pair in B with the other in T are distinct additions to the 45, exceeding the total46. Thus X has all pair differences distinct. Every nonzero cross position consequently receives at most one collision from the 45 diagonal X rectangles. Only one rectangle is left, and it contributes at most one collision to any single position (its two collisions occur at distinct positions). Thus any nonzero shift has at most two unordered collisions, implying r≤2 there. This contradicts the required second cross position of multiplicity6 after translation.

Hence |S|=34 impossible. Combined with the parity and energy bounds, the only possible odd-support sizes for zero-centroid 18/31 are **18,22,26,30**. This is an ordinary purely analytic partial result; no full cut exclusion.

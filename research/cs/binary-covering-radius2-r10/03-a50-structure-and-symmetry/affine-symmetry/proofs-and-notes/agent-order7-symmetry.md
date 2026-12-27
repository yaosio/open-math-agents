# Excluding every nontrivial order-seven linear symmetry of a 50-point difference basis

Ordinary exact finite arithmetic, not Lean. This is a structural obstruction, not an unrestricted lower bound. A difference basis A⊂F2^10 of size50 invariant under an affine transformation of order7 is impossible: such a transformation has a fixed point (average a 7-point orbit in characteristic2), so conjugate by translation to a linear transformation. A nontrivial order7 linear transformation is diagonalizable over F8, since X^7−1 has no repeated factor. Over F2 its nontrivial irreducibles have degree3, with exponent classes {1,2,4} and {3,6,5} relative to a primitive root of F8. This follows directly from Frobenius squaring on nonzero exponents mod7. Thus it splits into fixed space F and moving W, with fixed dimensions 7,4,1. Up to changing generator, moving multiplicities are either all one type or mixed. Each nonzero W orbit has length7. A consists of f individual fixed points and b whole seven-orbits, where f+7b=50. Every nonfixed point orbit in F⊕W is specified by fixed-coordinate label in F and a W orbit.

A pair of distinct selected blocks covers at most seven W orbit types at one fixed label, by the seven simultaneous-action orbits of 49 ordered cross pairs. If same underlying W orbit, it covers at most three nonzero W orbit types (only 21 unordered different moving pair sums, orbit length7) and the fixed syndrome from matching moving entries. Within a block, sums are at label0 and cover at most three W orbit types. Fixed-point/block sums cover one W orbit at the sum of their labels. A fixed nonzero syndrome must come from two fixed points or two different selected blocks on the same W orbit.

## 1. Fixed dimension7, W dimension3

There is one nonzero W orbit; at any fixed label all nonzero W points must be covered. Counting possible labels yields

    128 ≤ fb + binom(b,2)+1.

Here b=1..7 (b=0 cannot cover W), f=50−7b. Maximum right side is 95 at b=4, contradiction.

## 2. Fixed dimension4, W dimension6

There are nine nonzero W orbits and sixteen fixed labels. Options (f,b)=(15,5),(8,6),(1,7). As b<9, at least one W-orbit type is unselected. Its fifteen nonzero fixed labels require cross-block pairs, since fixed sums and intra-block sums cannot hit them.

- f15,b5: only ten cross-block pairs; impossible.
- f1,b7: each of fifteen nonzero fixed syndromes requires a distinct pair on the same W orbit (no fixed-fixed pair), so at least fifteen same-W pairs. Across all nonzero labels need 15·9=135 nonzero W-orbit types. Even counting all fixed/block sums and giving each of ≥15 same-W pairs capacity3 and other ≤6 pairs capacity7, total ≤7+15·3+6·7=94. Impossible.
- f8,b6: exactly fifteen cross-block pairs, one per different nonzero fixed label, since any unselected W orbit requires all fifteen. Every selected W type must be distinct: a duplicate leaves at least four unselected W types, but its pair hits at most three nonzero W types at its unique fixed label. Thus there are six different chosen W types and three absent. Every cross-block pair must hit all three absent types (its label occurs only from that pair); intra-block union must also hit all three (label0, no cross-block pairs). Fixed/block sums only cover selected types and cannot help.

For two identical moving irreducibles (scalar F8 action), each intra-block sum lies in the same W orbit, excluding label0 of any absent W type. For mixed irreducibles use W=F8², generator (x,y)→(αx,α³y), α a root of X³+X+1 (α³=α+1). Direct exact check of 84 six-subsets of the nine W orbits, evaluating all pair orbits and requiring both conditions, yields zero admissible supports. Reproducer agent_order7_fixed4.py, log agent-order7-fixed4.log.

## 3. Fixed dimension1, W dimension9

Only f1,b7 is possible. Translate fixed singleton to0. Fixed nonzero syndrome needs at least one pair of opposite-bit blocks with same underlying W orbit.

For three identical irreducibles, W=F8³ with scalar action; W orbit types are the 73 projective points. Let n0+n1=7 count blocks by bit label. Label1 coverage from opposite-bit paired distinct projective points is at most seven other projective points per pair (the projective line has nine points, excluding endpoints), plus at most n1 selected points (singleton0). Duplicate pair covers only its own projective point, already included. Thus 73≤7(n0 n1−1)+n1, forcing n0,n1=3,4 in either order. But label0 coverage from same-label pairs (nine pairs) is at most 9·7 plus at most six selected projective points (because a duplicate is mandatory). Within blocks covers own projective point only. Total≤69<73.

For mixed multiplicities, W=F8²⊕F8 with generator (v,c)→(αv,α³c). The reverse mixed multiplicity is equivalent by changing generator. Each W orbit either has c=0 (one of nine infinity projective directions, v≠0, representative v any nonzero point on line), or c≠0 (unique representative c=1, v arbitrary in F8²). GL2(F8) on v commutes with generator and preserves pair coverage. Fix mandatory opposite-bit duplicate pair by this symmetry to one of (0,1),(e1,1),(e1,0). If its vector is zero, a remaining block has v≠0 and can normalize to e1. If its vector is e1, a remaining block has v outside its span (else sums cannot reach all V), and can normalize to e2 while fixing e1. For either selected remaining block, c=0/1 and fixed bit0/1 give four cases. Thus at most 12 normalized initial sets of three blocks, remaining four chosen from at most143 candidates, versus C(146,7) raw block subsets.

C++ agent_order7_mixed.cpp computes all 147 nonzero syndrome orbits (including fixed singleton), exact bitmask coverage for each block alone with singleton0 and each block pair. DFS chooses remaining four in increasing order. If k blocks decided with covered orbit count c, l=7−k remains, any extension can add at most

    l(4+7k)+7 binom(l,2)

orbit types: each new block covers at most four individual orbit types (singleton sum plus at most3 intra sums), at most seven per already-decided or future block pair. Prune only if c plus this upper bound <147. All completions needed for the existence decision are therefore included. The 12-case exhaustive normalized search reaches 3,997,728 depth6 nodes and 213,454 full leaves, none covering all147 orbit types. This is not an optimization of best partial code count: pruning is tuned to reaching full coverage. Reproducer:

    g++ -O3 agent_order7_mixed.cpp -o order7_mixed
    ./order7_mixed

Logs agent-order7-mixed.log and agent-order7-mixed.out.

All possible nontrivial order7 linear actions (and affine via odd-order fixed point) are therefore eliminated. This does NOT exclude other symmetry orders or generic asymmetric 50-point sets.

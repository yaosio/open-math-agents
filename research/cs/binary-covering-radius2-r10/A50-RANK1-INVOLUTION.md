# Rank-one involutions: only nine moving pairs could remain

Ordinary mathematical restriction for a hypothetical 50-point difference basis A in F2^10, using previously established global Walsh cap16 and pair multiplicity cap12. Not a full result.

An affine involution with rank-one linear departure from the identity has form x -> x+phi(x)g+c, phi(g)=phi(c)=0. If fixed-point free, all 25 pairs have differences in {c,c+g}; cap12 forbids this (and forbids pure translations). Otherwise translate an affine fixed point to origin, c=0. All points outside H=ker phi are in pairs of difference g. Let t be their number of pairs, F the set of 50-2t fixed points in H. The hyperplane lower side >=17 gives t>=9, cap12 gives t<=12. Project by g. H/<g> is F2^8; moving side is t distinct labels D (each double fibre); fixed side is a multiplicity function B with mass 50-2t, r double fibres. Global m_g=t+r<=12. The support of B and D must sum-cover all 256 quotient directions. Every nontrivial quotient Walsh character satisfies |Bhat|+2|Dhat|<=16 (the two ambient extensions annihilating g give Bhat +/-2 Dhat). Hence D spans the eight-dimensional affine space, since a constant nontrivial character on D would have magnitude t>=9.

Internal H differences: for any nonzero q outside the pair differences of D, weighted unordered B projected pair count m_B(q)>=2, since B pairs must cover both lifts. Accordingly C(50-2t,2)-r >=2(255-C(t,2)). This excludes t=11 (378<400) and t=12 (325<378).

## t=10 impossible
D has ten points in affine dimension8, so its affine relation code has dimension1. Either no four-circuit (all 45 differences distinct, m_D=1), or exactly one four-circuit (42 distinct differences, three multiplicity2, other39 multiplicity1). B mass30; r<=2. Let
  S_D = {q≠0:m_D(q)>0}
  P = sum_{q in S_D} m_B(q).
Then P <=435-r-2(255-|S_D|), i.e. <=15-r for Sidon D, <=9-r in four-circuit case.

The cross convolution h=D*B covers every quotient position, so h>=1, sum h=300 and sum(h-1)=44. Double-counting overlapping translates of D, including duplicate B fibres, gives
  T = sum_x binom(h(x),2)=10r+2 sum_{q in S_D} m_D(q)m_B(q).
In particular T>=44 and T-44=sum binom(h(x)-1,2).

For Sidon D, T<=10r+2(15-r)=30+8r, forcing r=2 (T<=46). If the two B double fibres have a difference in S_D, their translates of D overlap at >=2 positions, each with h>=4, and T-44>=6>2. Hence their difference is outside S_D. But the B double-double pair contributes four pair counts for that q, two beyond minimum2. This reduces P<=15-r-2=11. Then T<=20+2*11=42<44. Contradiction.

For a four-circuit D, T<=10r+4(9-r)=36+6r, forcing r=2 (T<=48). If double-double difference is outside S_D, its two spare counts reduce P<=5, giving T<=40. If that difference is in S_D with multiplicity1, it consumes >=4 of the seven available P counts, weighted sum <=4+2*3=10, so T<=40. Thus m_D=2 for the double-double direction. The two translated double images of D overlap on 4 quotient positions with h>=4, forcing T-44>=12>4. Contradiction.

## Only t=9 remains
D is an affine simplex of nine points in dimension8, hence equivalent to the Hamming ball {0,e1,...,e8}. Its cross-cover partner support(B) is a binary radius-one length8 covering code; the published K(8,1)=32 implies r=0, B itself is one of the optimal size32 binary radius-one codes. It must additionally have unordered pair multiplicity >=2 in every direction outside differences of the simplex (equivalently Hamming weight>=3 under this normalization), and satisfy the signed Fourier cap above. Published classification: P.R.J. Östergård and W.D. Weakley, Classification of binary covering codes, J. Combin. Designs 8 (2000) 391–401, DOI 10.1002/1520-6610(2000)8:6<391::AID-JCD1>3.0.CO;2-R. Switching classes also discussed in their Discrete Mathematics 341 (2018) 1778–1788, DOI 10.1016/j.disc.2017.10.020. Located abstracts but not a downloadable complete optimal radius-one catalogue. No claim t9 excluded. Four-variable orbit-averaged LP on B pair multiplicities and Walsh norms is feasible, so this relaxation alone does not suffice.

## t=9 is now entirely excluded, without needing a classification or K(8,1)

The B mass32 may be treated as an arbitrary nonnegative integer multiplicity function (not necessarily a set). D is the affine eight-simplex. Project onto the first k simplex coordinates; pivot D={0,e1,...,e8}. D has population 9-k at origin and one at each unit vector. Let L=2^(8-k). Necessary projected conditions are:
- cross count (9-k)n_x+sum_i n_(x+e_i)>=L;
- projected internal B pair count at each nonzero q at least 2*(L-d_q), where d_q=9-k for wt(q)=1, 1 for wt(q)=2, zero otherwise; at q=0, at least 2*(L-1-C(9-k,2)). This subtracts precisely D-pair differences in that projection fibre. Including additional B pairs at projected zero only relaxes the condition.
- for nonzero character q, |Bhat(q)|+2|9-2wt(q)|<=16 and |(9-2wt(q))*Bhat(q)|<=32 (cross excess mass32). Translate B to normalize all unit-character Walsh coefficients nonnegative.

Exact one-dimension population extension yields 2,9,28,10 profiles in dimensions1..4. The staged Fourier-butterfly extension stalled at k5 (566,331,472 merges, ten caps, no completed cases); a much stronger reconstruction uses all four-dimensional coordinate marginals. For a putative k+1-profile, every k-dimensional coordinate-deletion marginal must be in the independently completed k-profile list. For an old profile h and each new-bit split x_a, choosing a deletion marginal in old coordinate j fixes every adjacent sum x_a+x_(a+e_j). Once the edge sums on the cube are fixed, its connected bipartite graph determines all x from one integer x_0. Enumerating feasible compatible coordinate marginals gives only 58 nodes and 25 full candidates in dimension5; all fail exact constraints (0.010s). Independent verifier directly enumerates 9,818,625 population splits in dimension4 (0.235s for full independent run), matches the ten profiles; at dimension5 chooses only one adjacent-pair-sum marginal, exhausts 32,481 integer pair splits, 25 all-marginal matches, none valid. An additional independent replay removes the occupancy upper bound n_x<=L entirely to allow repeated original B labels; identical counts and contradiction. Thus no reliance on K(8,1) or any catalogue is needed.

All rank-one affine involutions are now excluded, including fixed-free ones. Files: a50_rank1_t9_projection.cpp, a50_rank1_t9_marginal_lift.cpp, verify_a50_rank1_t9_projection.cpp, verify_a50_rank1_t9_no_cardcap.cpp and logs. This does not exclude higher-rank involutions or arbitrary A50.

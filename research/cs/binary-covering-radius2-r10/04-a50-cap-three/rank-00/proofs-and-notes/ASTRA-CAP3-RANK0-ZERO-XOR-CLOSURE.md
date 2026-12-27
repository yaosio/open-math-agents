# No A50 with XOR zero, alternating rank zero and multiplicity at most three

This is an ordinary exact theorem, derived from Astra 6.3's user-supplied covering49 report and the already proved global Walsh cap16, and combining classical Reed–Muller low-weight restrictions. It excludes one complete subcase, not the entire cap3 branch. Astra also excludes XOR-zero full alternating rank10 under cap3; ranks2,4,6,8 and nonzero XOR remain.

Let A be a hypothetical 50-point difference basis, z=XOR A=0, and the alternating form B(u,v)=sum_A (u dot a)(v dot a) mod2 have rank0. Let m_g denote unordered multiplicity, e_g=m_g-1 for g!=0, and e_0=0. Suppose 0<=e<=2, so D=number of e=2 directions, E=sum e=202, and sum e²=202+2D. The affine plane count is (202+D)/3, hence D≡2 mod3. Write t(u)=Walsh(A)(u)/2, so t(0)=25, and Ehat(u)=2t(u)^2-24 for nonzero u, Ehat(0)=202.

Since z=0 and B=0, q(u)=wt_A(u)/2 mod2 is linear (polar B). Translating A by a point of the ambient space kills q, so all evaluation weights are multiples of4. The established |Walsh(A)|<=16 off zero then forces t∈{1,-3,5,-7}. Let m=[0∈A] and n_i counts of |t|=i off zero. The Fourier inverse at0 and Parseval give
n1=195+64m+3n7, n3=545-96m-3n7, n5=283+32m-n7.
Set R=indicator of {u: |t|∈{1,7,25}}, S={u:t=-7} of size n7. Then R has weight 196+64m+4n7. As established in Astra's report (and directly from R=1+binom(wt_A,4) mod2), its quartic top degree part is the divided square of B, so B=0 makes R a cubic polynomial. Hence weight(R) is divisible by 8 (McEliece divisibility theorem), and if below twice the RM(3,10) minimum128 it is of the form 256-2^j (Kasami/Tokura). The identical weaker restrictions on either half of R apply to the degree3 functions on F2^9: their weights are divisible by4 and, below128, must be 128-2^j, or zero.

Using integral Ehat Parseval, ∑Ehat²=1024(202+2D), D≤101, and these elementary spectral conditions, direct integer enumeration yields only four tuples (D, |R|, |S|, m):
(89,224,7,0), (95,264,1,1), (101,240,11,0), (101,272,3,1).

For g!=0 put V(g)=sum_{u∈S}(-1)^(u·g), a(g)=1_A(g). Direct substitution of the four t values gives Ehat=4t+6-32R+128(1_S+δ_0) on all frequencies including zero. Inverting:
    Rhat(g)=64 a(g)+4(1+V(g))-32e(g).
For each g!=0 both half weights (|R|±Rhat(g))/2 must meet the RM(3,9) restrictions just stated.

Case 1: R224, S7. Enumerating only a∈{0,1}, e∈{0,1,2}, V∈{-7,-5,...,7}, the half-weight restrictions force V∈{7,-1}. At g=0, V=7. The zero Fourier mean of V implies exactly128 points have V=7. This is the annihilator of span(S), so span(S) has dimension3 and S is all seven of its nonzero characters. The number of A points in that annihilator is (50+7*(-14))/8=-6, impossible.

Case 2: R264, S1. For V∈{-1,1}, the same short half-weight test shows e=2 implies a=1 in both cases. This requires D95<=|A|50, impossible.

Case 3: R240, S11. The complete Kasami–Tokura classification of RM words below twice minimum says a cubic of weight240 on10 variables is an affine linear factor times a rank8 quadratic on9 variables (the alternative sum of two cubic monomials on disjoint triples has weight224). Thus R is supported in an affine hyperplane, which contains0 since R(0)=1. Its nonzero normal g has Rhat(g)=240. But the displayed inversion identity implies Rhat(g)<=64+4(1+11)=112, impossible.

Case 4: R272, S3. D101 forces e∈{0,2}; write T={g:e_g=2}, |T|101. The short half-weight test yields a=1_T whenever V!=3. Therefore the difference of indicators A-T is supported on the annihilator U of span(S). For each u in span(S), its transform is the constant 50-101=-51. For nonprincipal u outside S, the formula for the transform of A-T gives 2t-(t²-12)=13-(t-1)², which equals13 or -3 for t∈{1,-3,5}, not -51. Consequently S is the full set of nonzero members of its span, which has dimension2. There are256 points in U, and A(U)=(50+3*(-14))/4=2, T(U)=(101+3*37)/4=53. Here That=Ehat/2 and Ehat=74 on S.
Outside U, V=-1 and a=1_T, hence Rhat=0. Inside U off0 (255 points), A count1 (m=1) and T count53. If x is their intersection size, the four types give Rhat=16,80,-48,16 respectively, with counts 201+x,1-x,53-x,x. Hence sum of nonprincipal Rhat² =179968-8192x <=179968. Parseval requires 1024*272-272²=204544, contradiction.

All four cases fail. The attached standalone arithmetic replay verifies the four spectral tuples, every local allowed type and the final inequalities exactly. No LP numerical infeasibility is required. The rank-0 subcase of zero XOR with max multiplicity3 is fully excluded.

Sources:
- Astra 6.3's user-supplied covering49 proof (rank bounds, polynomial R construction).
- Existing project global Walsh-cap proof (LOWER-BOUND-49 and related rank-eight Walsh split exclusions); no assumption of the final answer.
- Kasami and Tokura, On the weight structure of Reed-Muller codes, IEEE Trans. Inf. Theory 16 (1970), 752–759, https://doi.org/10.1109/TIT.1970.1054545; low-weight form classification.
- Kasami et al., Restrictions on weight distribution of Reed-Muller codes, Information and Control 14 (1969), 442–456, https://doi.org/10.1016/S0019-9958(69)90150-8; low-weight necessary values.
- McEliece divisibility theorem, as reviewed in https://www.aimspress.com/article/doi/10.3934/math.2024518 ; for RM(r,n), weights divisible by 2^floor((n-1)/r).

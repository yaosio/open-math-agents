# Low-weight Boolean cubic reduction for the additive case
Status: exact necessary conditions, not nonexistence of an unrestricted additive stabilizer.

## Reduction to Reed–Muller
For even S, map each Pauli symbol to binary triple (x,z,x+z). This is binary linear, with binary weight twice Pauli weight, thus the resulting code C is 4-divisible. On 12 binary coordinates parametrizing S, q(x)=wt(C(x))/4 mod2 is a Boolean polynomial of degree at most 3: the integer inclusion-exclusion formula for weight is a sum over nonempty index sets J of (-2)^(|J|-1)*wt(intersection of chosen generators), multiplied by the product of the corresponding input bits. Dividing by 4 is integral for singleton and pair coefficients because C is 4-divisible; all terms |J|>=4 vanish mod2. The same proof holds on the 11-dimensional even kernel H of an odd-containing S.

Exact Krawtchouk inequality: 386+37 K1+15 K2+3 K3+K4 bounds 512*[w=2 mod4] at every positive even weight >=10. At w=0 subtract its exact contribution. The first four MacWilliams moments give wt(q)<=1008. wt(q)>0 follows from the degree-four moment 640(A12+A24)=41472 if all weights multiples4. Thus the low-weight theorem of Kasami and Tokura, "On the weight structure of Reed-Muller codes", IEEE Trans. IT 16 (1970), https://doi.org/10.1109/TIT.1970.1054545, applies: nonzero RM(3,12) words of weight below1024 are affine-equivalent to a degree-3 monomial, an affine linear factor times a sum of mu disjoint quadratic monomials (mu<=5), or a sum of two cubic monomials on disjoint triples. Possible weights 512,768,896,960,992. Every form has nonzero translation radical. A separate exact split certificate excludes invariant direction of Pauli weight24, so all nonzero radical directions have weight12,16,20.

## Eliminating three weights and one form
Let q support W. A disjoint translating direction g satisfies W intersect (W+g)=empty. Condition on g and pair each source type (a,b,w) with (a,s-a-b,w) as in the earlier split proof. Disallow both weights equal2 mod4. Integer coefficients checked in shadow_cert.py imply:
- no such g of Pauli weight10;
- such g of weight12 or24 implies |W|<=784.

For any nonzero binary linear functional l on S, define e_l as the number of Pauli errors of weight1 or2 carrying syndrome l. Pure distance5 gives e_l in {0,1}. Write R(w)=(w-16)(w-20); 8 R=4+K1+K2 exactly. Fourier over S yields sum R=2048, sum R*(-1)^l=512 e_l; hence sum_{l=1} R=1024-256 e_l and sum_{l=0} R=1024+256 e_l.

If W is contained in the affine half l=1, all directions in it translate W disjointly; A10=0. Write T=A12+A24 on l=0, B on l=1, Q=|W|. The half l=0 is entirely weight multiple4, so 320+32T=1024+256 e_l, giving T=22+8 e_l. The half l=1 gives 32B+12Q-16A18=1024-256 e_l. Earlier degree-four identity gives A18+10(T+B)=648. Combining yields 12Q+192B=7872-1536 e_l, Q<=656. Thus factors of weights >=768 forbidden with this orientation. For Q=512, T+B=31.

If W contained in the linear half l=0 and Q>=896, every l=1 translating direction is disjoint and has weight multiple4, so cannot have weight12/24. It must have weight16/20; R sum is zero, contradicting >=768. This excludes the other orientation of factors of weights896,960,992.

Q=512 means W is an affine codim3 subspace avoiding zero; choose a functional l with W⊂{l=1}, so total A12+A24=31. In the 3-dimensional dual of the quotient, the three nonzero forms vanishing on W each have l=1 half entirely weight multiple4. Each contains at least 24 vectors of weight12/24 because R sum>=768. Every vector is counted either zero or twice among the three forms. Consequently at least36 such words, impossible.

**Even additive S: only two structural types remain**: Q=768 with W contained in a linear hyperplane, or Q=896 sum of two disjoint cubic monomials (up to affine transform). Their translation radicals have dimension7 and6 respectively.

## Odd-containing S
Let p be the nonzero weight parity functional on S, H=ker p, and q0 the weight/2 mod2 polynomial on H. Exact shadow polynomial QO=386+41K1+19K2+3K3+K4-128*[odd]-4*T1-4*T2, with Tj=(-1)^w Kj, gives Q=wt(q0)<=496<512. Thus either Q=0 or Q=256,384,448,480,496 from RM(3,11). The polynomial slack yields
Q+16(A12+A24)+64 A10+32 e_p <=496,
where e_p=number of low errors in parity syndrome. For u nonzero modulo p, sum R on H intersect {u=0} =512+128(e_p+e_u+e_{u+p}) >=512, and on H intersect {u=1} =512+128(e_p-e_u-e_{u+p}) >=256. A half of H with all weights multiples4 has R sum at most 320+32T if linear or 32T if affine nonzero, T=A12+A24. For Q>=448, T<=3, neither is possible. For Q=384 T<=7, affine nonzero half impossible. If Q=0, sum_H R=320+32T=1024+256e_p; e_p=1 implies T=30, violates slack 16*30+32>496, so parity syndrome has no weight<=2 error.
Remaining odd types: Q=0,256,384 with positive support in affine nonzero half, or Q=448 disjoint cubic sum. None are claimed excluded globally.

All polynomial coefficient checks and arithmetic contradictions replay using Python standard library in source/shadow_cert.py. The quoted Reed-Muller classification is a published theorem; no formal Lean proof is claimed.

## Complete elimination of the EVEN additive family (stronger argument)
Combining total second moment `sum R=2048` with degree-four moment gives
`T+4 A10=63-Q/16`, where T=A12+A24 and Q=wt(q). In detail: `2048=320+32T+12Q+48 A10-16 A18`; substitute `A18+45 A10+10 T=648`. For Q>=768, T<=15. Any affine half on which q=0 has all weights divisible4. If linear it requires at least22 words of weights12/24 from R sum>=1024 and zero contribution320; otherwise it requires >=24 from R sum>=768. Therefore ALL linear-factor forms with Q>=768 are impossible, in either orientation. Q512 still impossible by the three affine halves argument using T<=31. Only Q896 disjoint cubic sum remains, T<=7.

Represent S modulo the dimension-6 translation radical D as F2^3 x F2^3; q is XOR of indicators of target points a and b in its two components. Since q(0)=0, either both targets zero, or both nonzero.
- Both zero: pick any nonzero forms lA,lB on the respective components. The affine codimension-2 subspace lA=lB=1 is q=0; Fourier expansion of R gives its sum at least (2048-2*512)/4=256, since e_l ∈{0,1}. No zero vector there, so it requires >=8 words of weights12/24, contradicting T<=7.
- Both nonzero: there are four forms lA with lA(a)=1 and four lB with lB(b)=1. All 16 linear intersections ker lA∩ker lB have q=0. Fourier R sum there is 512+128(e_lA+e_lB+e_lA+lB). The zero word contributes320; thus number of weight12/24 words is 6+4(e_lA+e_lB+e_lA+lB). Since T<=7, each has exactly6 and every one of these low-error indicators is zero. In particular 24 distinct nonzero syndromes (4+4+16) annihilating D have no weight1/2 representative. The 16 intersections give at least96 incidences of weight12/24 words. Radical words occur 16 times each, and any nonradical word at most8, so at least5 of the <=7 words lie in D (4*16+3*8=88<96).
- Fourier on D (size64) now gives `320+32 T_D=32+8 E`, E the number of occupied nonzero low-error syndromes in its annihilator. Hence E=36+4 T_D>=56, contradicting E<=63−24=39.

**No even additive [[24,12,5]] stabilizer exists.** This includes all GF(4)-linear codes; the new argument subsumes that result using a published Reed–Muller theorem rather than specialized GF(4) split certificates. Odd-containing stabilizers remain open. All finite arithmetic and incidence counts verified in source/shadow_cert.py.

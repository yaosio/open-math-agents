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

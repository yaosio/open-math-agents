# Exclude magnitude48 in F=e+B for 18/31 cut with B XOR zero

Assume B18,T31 ⊂ H=F2^9 with B*T=1+e, e≥0 mass46. Normalize
XOR B=0, translate T to XOR zero, preserving ambient cap13
(max |Bhat±That|≤13 on nontrivial characters). Write T'=T+δ0
mass32, F=B+e mass64 (so B*T'=1+F).
We prove F has no nontrivial Walsh coefficient of magnitude48,
independently of the quadratic q_T.

Such a coefficient must arise from |Bhat|=6 and T'hat=+8,
as follows by Bhat≡2 mod4, T'hat≡0 mod4 and cap13.
Translate B (and hence F) to make Bhat=+6. Cut H at that
character into K=F2^8 cosets:
    B sizes12 at0,6 at1;
    T sizes19 at0,12 at1.
T' has 20 at0,12 at1. Nonzero quotient shift has cross
convolution B12*T12 + B6*T19 = 1_K+E, with E mass2.
E must consist of two distinct points: if both excesses
at same position (three or more crossing representations),
two representations come from the same one of the two pair
types. They imply a nontrivial equal-difference rectangle and
a second position with at least two representations, exceeding
total excess2.

For every nontrivial character of K let a,b be signed Walsh
sums of B12,B6, respectively, and u,v those of T'20,T'12.
The two ambient extensions give Bhat=a±b and T'hat=u±v.
Thus a,b,u,v even, a±b≡2 mod4, u±v divisible4, and
    |a+b|+|u+v−1|≤13, |a−b|+|u−v−1|≤13.
The small cross convolution gives Ehat=a*v+b*(u−1) with
absolute value≤2. Enumerate these bounded integer values:
only86 possible tuples, replay agent_a49_18_F48.py.
In particular:
 - b=0 implies u≡v≡0 mod4 (indeed v=0).
 - |b|=4 implies u≡v≡2 mod4.
 - if |b|=6 and u≡0 mod4, then |a|=|u|=|v|=4.

Let d=XOR B6. Since Ehat≡b mod4 for all nontrivial chars
(a*v divisible4 or a,b both even? see derivation below),
and both E and B6 have size2 mod4, XOR E=d.
More carefully: a±b≡2 mod4 implies a,b either 0/2 or2/0
mod4; u,v≡each other mod4. Then a*v + b*u ≡
u*(a+b) ≡2u ≡0 mod4 (u even). Hence Ehat≡−b≡b mod4.
The trivial character also has equal congruence. Thus d is
the difference of the two E points, nonzero.

Let c=XOR T'12 (same as XOR T12). Since full T' XOR zero,
centroids of the two projected T' halves agree. For each λ with
λ(d)=1, b is divisible4 and so is 0 or±4. The enumerated
conditions say |b|=4 iff λ(c)=1. If c≠0, at least64 of the
128 characters λ(d)=1 satisfy λ(c)=1. But orthogonality gives
    Σ_{λ(d)=1} b² =128*(6−2*m_B6(d))≤768,
whereas 64*16=1024. Contradiction. Hence c=0, so b vanishes
on the whole anti-d half-space. Inversion makes B6 invariant
under translation d.

B6 consists of three double pairs in three distinct cosets of
<d>. Three distinct points over F2 have affine rank2, so B6
has affine direction span V3. In each of 31 nonzero chars of
K/V3, |b|=6, and u≡0 mod4. Therefore |u|=4 in all such
characters. The projection of T'20 to K/V3=F2^5 has squared
mass norm, by Parseval,
    (20²+31*4²)/32 = 28.

On the other hand, project the small cross equation to K/V3.
B6 projects to 6 in one quotient position (its affine span
coset). E projects to 2 in one position (its pair difference
d is in V3). Right-hand side is the constant8 plus a single
increment2. All convolution terms on left nonnegative. Thus
each coefficient of projected T19 is at most floor(10/6)=1.
Adding the single δ0 to make T'20 gives at most one doubled
entry and all other entries at most1. Its squared norm is at
most22, contradicting the required28.

Hence no magnitude48 occurs in Fhat. This result does not
require q_T=0, and excludes all dimensions of the extreme
character set without first classifying that set.

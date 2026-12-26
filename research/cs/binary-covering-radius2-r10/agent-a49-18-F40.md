# Partial structure at magnitude40 in F=e+B (18/31 cut)

**Important: this is a structural reduction, not an exclusion.**
An earlier argument incorrectly reversed the mod4 classes for
the T'18/T'14 half masses. The corrected analysis follows.

Assume B18,T31 ⊂ H=F2^9, B*T=J+e, e≥0 mass46; normalize
XOR B=0 and XOR T=0 (independent translation of odd T).
Assume ambient cap13, and no magnitude48 in Fhat for F=e+B
(mass64), as established in agent-a49-18-F48.md. Write T'=T+δ0.

If |Fhat|40, necessarily |Bhat|10,T'hat=+4, since Bhat≡2 mod4,
T'hat divisible4 and |Bhat|+|T'hat−1|≤13. Translate B so
Bhat=+10. The associated hyperplane split has B sizes14/4,
T sizes17/14, T' sizes18/14. Its nonzero quotient shift
therefore gives exact small cross equation in K=F2^8:
    B14*T14 + B4*T17=J+E,
where E≥0 has mass8. On a nontrivial character of K, let
a,b = B14/B4 Walsh sums, u,v=T'18/T'14 Walsh sums.
Then Ehat=a*v+b*(u−1), absolute ≤8. Ambient extensions give
Bhat=a±b,T'hat=u±v with the same cap13 and no extreme48.
Enumerate bounded even integer tuples respecting these conditions:
202 possibilities (replay agent_a49_18_F40.py). Consequences:
    |b|=4 and u≡v≡0 mod4 implies |Ehat|=4;
    |b|=4 and u≡v≡2 mod4 implies |Ehat|∈{0,8}.

Translate B so B4 lies in its affine direction V⊂K, dimension2
or3. In quotient Q=K/V (size32 or64), B4 projects to 4δ0.
Write A,C,D for projected multiplicity functions of B14,T14,T17.
Then
    A*C + 4D = |V| J + Ebar.
A has even mass14 and centroid zero, C has even mass14. Thus
in F2[Q] the reductions of A,C belong to augmentation powers
I²,I respectively, so Ebar mod2 belongs I³. Here I is the
augmentation ideal (group algebra with basis group elements,
equivalently truncated polynomial ring on dimQ variables squared
zero, generators 1+g_i). I³ is the Reed–Muller code
RM(dimQ−3,dimQ), whose minimum nonzero weight is 8, attained
only by affine3-flat indicators.

Since Ebar is nonnegative of mass8, its parity support is either
empty (all multiplicities even) or exactly8 and itself the indicator
of an affine3-flat. Let c denote the projected centroid of T14
(and also that of T'18; T' total centroid zero). The half masses
18 and14 are both 2 mod4, so **on chars annihilating c, u and v
are 2 mod4; on the complementary half they are 0 mod4**.

If c=0, Ebarhat is 0 or ±8 on every nontrivial char, so Ebar
must be uniform on an affine subspace of size at most8:
a Fourier coefficient of magnitude8 means its character is
constant on the support, hence those characters' subspace is
the annihilator of its affine direction space, and Fourier
inversion yields uniformity.

If c≠0, any anti-c char has |Ebarhat|4 by exact enumeration,
incompatible with the binary affine3-flat possibility. Thus Ebar=2G
with nonnegative integer G of mass4. On ann(c), Ghat∈{0,±4};
on anti-c all |Ghat|=2. Project G to Q/<c>: its image is uniform
on an affine subspace of size1,2 or4 (same spectrum argument).
The differences of the two multiplicities within each c-coset
have total squared magnitude4 by Parseval on anti-c. This gives
just the following shapes for G:
- one c-coset of mass4, split3+1;
- two c-cosets of mass2, one split2+0, the other1+1;
- four c-cosets mass1 each, one point in each (their lift has
  XOR c and affine rank3, since the anti-c coefficient magnitudes
  all equal2, not zero or4).

In all cases Ebar is supported in one affine coset of dimension≤3,
with c in its direction span when c≠0. This may aid further
normalization, but no contradiction is claimed yet.

Additional structural consequences:
- If c≠0, A*C=0 in the binary group algebra. In the associated
  graded exterior algebra, A₂∧C₁=0 with C₁=c, so A₂ is divisible by
  c and has alternating rank≤2. Equivalently the polar rank of q_B
  restricted to the annihilator of V is at most2. In particular
  B4-plane case with global q_B rank8 cannot have c≠0.
- If c=0 then A,C both belong I², so parity support Ebar vanishes
  by the minimum weight16 of I⁴. The uniform affine Ebar direction
  W then has dimension≤2. Since D=T17 also projected centroid0,
  the projected convolution mod16 gives
      q_A+q_C = 1 + 1_{ann(W)}
  on Q*, where q_X=lambda(weight X)/2 mod2 for the indicated
  even-centroid multiset X. This follows by writing
  Ahat=14−4k_A, Chat=14−4k_C, Dhat≡17 mod4,
  so Ahat*Chat+4Dhat≡8(1+q_A+q_C) mod16.
  Here q_A=q_B|Q* and q_C is the quadratic of the projected
  T14 half, not the full q_T.

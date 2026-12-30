# Ternary covariance/Fourier charge rule (Dec30 01:08 UTC)
No global 100-word witness yet. The previous published-marginal global
E3 bound1147 is tightened to1144 by the following independently replayed
argument and endpoint enumeration.

For a character with residue counts n0,n1,n2 summing100, its Eisenstein
norm T = 10000 - 3(n0n1+n0n2+n1n2), Fchar=(T-1)/3 >=0 is integer.
Let x be projection value mod3, mu=sum x mod3 (100≡1),
q=sum x² - mu² mod3. With s=n1+n2,d=n1-n2,
q=s-d²≡n0n1+n0n2+n1n2 (mod3), so Fchar≡2q (mod3), and therefore
Fchar >= least nonnegative residue of 2q. For a code's actual
centered covariance Q over F3, q(a)=a^T Q a.
For k<=5 and each possible sum of diagonal entries, minimize the
charge over all 3^(k choose2) off-diagonal patterns, sum over 2^(k−1)
conjugate sign reps. Exact verified charge tables:
k1 [0,2,1]; k2 [0,1,2]; k3 [0,2,1]; k4 [0,4,2]; k5 [0,5,4].
For k6/7 use only minimum residue modulo3 of total charge, valid because
sum sign products=0 mod3. Independent vectorized replay and ordered
dynamic program verify 2940 (B1, diagonal variance-count) patterns
for 287 B1 values. Given published 26..38 coordinate frequencies and
identity 81E3=90090+10 F1−3F3−2F4−5F7, F1=B1−11319,
these charge minima alone give E3<=1145.
Additionally exact independent endpoint enumeration via F1,F3,F4,F7
and inverse rational system reconstructs E4..E7; uses axis+joint bounds,
B1/B2/B3 envelopes, Fourier gap, variance patterns. At 1147: two
histograms before, zero after (F3=0 inconsistent with diagonal type);
1146:31 before, zero after; 1145:113 before, zero after.
At 1144:287 before, five after. Thus GLOBAL E3<=1144.
Full integer histogram relaxation count 1,209,017,567 ->1,200,190,484,
8,827,083 removed by variance constraints; low 1,726,502 ->1,711,641.
All are histogram counts, not code counts.

Direct covariance SAT construction: read exact residue of existing
one/two-coordinate unary counters, one-hot in F3. Exact centered
Qii and Qij from actual counts. Walk canonical character prefixes
(first nonzero 1), sharing future L_j=Σ a_i Qij and
q(a±e_i)=q(a)+Qii∓L_i. 2284 shared one-hot mod3 gates for1093 conjugate
characters. Sum charge weights 2*(q=1)+1*(q=2) <=F_k via signed binary
weighted comparison. Four random 100-point literal sets confirm all
q/energy identities and each charge <= actual energy. Uses actual
marginals, stronger than relaxation by independent support patterns.
High model also includes core57 (restored exact core60), all prior
published marginal/radial, B3, local fiber and exact global orbit cuts.
No actual solution yet. 

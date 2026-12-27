# All rank-two phases zero on the radical are impossible under cap13

Shorter unified analytic proof superseding the separate elliptic rank2 argument. Let A49 be a normalized difference basis in F2^10 with |W_A|≤13 nontrivial. Suppose polar rank(q)=2 and q vanishes on its radical, where q=wt_A/2 mod2. Let K be the two-dimensional annihilator of that radical, Q=V/K. For any anisotropic character coset choose coordinates on K so that u=(1,1) represents it; such a coset exists since q is nonzero. The 256 Fourier frequencies of the unsigned occupancy p have q=0, and those of signed occupancy f_u q=1. This applies to both hyperbolic and elliptic types.

Use notation and fourth-moment identities of a49-rank2-elliptic-exclusion.md. Write b_h=1_A(h) for the four points h∈K, and x,y,z≥1 for multiplicities of differences 1,2,3 respectively in K. In this coordinate choice χ_u(1)=χ_u(2)=−1 and χ_u(3)=+1. Thus unsigned/signed norms are n0=49+2(x+y+z), nu=49+2(z−x−y); origin values are k0=b0+b1+b2+b3, ku=b0−b1−b2+b3. Put r_i=n_i−2k_i+1 and t_i=k_i−1.

The fourth moment formulas are H0=17920r0+66560t0+5591296 and Hu=12288a+15104·2(ru−16)+17408tu+90368, where a counts W=13 in the anisotropic coset. The count a is nonnegative and no additional spectrum theorem is needed.

For every nonzero quotient shift, all four lifts occur, so the signed pair representation count satisfies |r_u(v)|≤m(v)−4. Hence Parseval gives
 Hu−256 n_u² ≤ H0−256 n0²−32·256(1176−x−y−z)+64·256·255.
Substituting the preceding moment formulas, the left side minus right equals
  4096 [3a−18b0+3b1+3b2−18b3+(x+y)(z−1)+4z+33].
Since x,y,z≥1, each b_i∈{0,1}, and a≥0, this is at least
  4096[−36+0+4+33]=4096>0.
Contradiction.

Thus BOTH rank-two phases with q zero on radical are excluded, in all origin membership cases. In particular the hyperbolic case had 193,383 local numerical configurations (under the extra cap10) all rejected by the individual four-lift numerical inequalities in a49_rank2_hyperbolic_nokurz.py. The above symbolic proof supersedes the calculation, removes cap10 and does not need Kurz. Balanced rank2 (nonzero restriction of q to its radical) is not excluded by this argument because its zero-restriction subspace has codimension3 and the four-lift quotient no longer applies.

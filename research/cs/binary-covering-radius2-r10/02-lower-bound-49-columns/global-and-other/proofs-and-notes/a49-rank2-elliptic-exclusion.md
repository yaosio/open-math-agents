# Excluding elliptic rank-two quadratic phases under the global Walsh cap13

An entirely analytic contradiction, no search required. Let A be a hypothetical 49-point difference basis in V=F2^10, translated to centroid zero. Established max nontrivial Walsh magnitude is13. Then W_A≡1 mod4, and q(t)=wt_A(t)/2 mod2 is quadratic. Suppose q has polar rank2, is zero on its radical, and is elliptic. The radical has dimension8; let K be its annihilator in V, so |K|=4, and Q=V/K has size256. The three nontrivial character cosets of the radical have q=1, and the radical itself q=0.

Use a linear splitting V=Q⊕K. For u∈K*, let f_u(x)=Σ_{h∈K} 1_A(x,h)(−1)^{u(h)}. In particular p=f_0 is unsigned occupancy. Let z=1_A(0), k=|A∩K|, d_1,d_2,d_3 the unordered A-pair counts for the three nonzero differences in K. Set D=d_1+d_2+d_3, L=d_1²+d_2²+d_3². Coverage gives every d_i≥1. Let n_u=Σ_x f_u(x)². Then
  n_u=49+2Σ_{h∈K\{0}} χ_u(h)d_h,
  n_0=49+2D,
  Σ_u n_u²=4·49²+16L.
Write f'_u=f_u−δ0, r_u=Σ f'_u²=n_u−2f_u(0)+1, t_u=f'_u(0)=f_u(0)−1. Thus r_0=50+2D−2k, t_0=k−1, Σ_u r_u=4(50−2z), and Σ_u t_u=4(z−1).

For each u define H_u=Σ_{v∈Q*} f̂_u(v)^4. The Fourier coefficients of f'_u are W_A−1, hence on q=0 they are 0,±8 except the principal coefficient48, and on q=1 they are ±4,±12. The fourth moments can be written exactly in terms of the norms and origin values:
- On the radical (u=0), the number of nonprincipal magnitude8 coefficients is b0=(256 r_0−48²)/64. Their signed count difference is (256t_0−48)/8. Inserting these in the fourth powers of actual W=1,9,−7,49 gives
      H_0=17920 r_0+66560 t_0+5591296.
- On u≠0, put b_u=#{|W−1|=12}=2(r_u−16) and a_u=#{W=13}. The counts of W=13,−11,5,−3 are respectively a_u,b_u−a_u,128+32t_u+b_u−3a_u,128−32t_u−2b_u+3a_u. Substitution yields
      H_u=12288 a_u+15104 b_u+17408 t_u+90368.
Let a=Σ_{u≠0}a_u≥0. Consequently Σ_{u≠0}b_u=204−16z−4D+4k and Σ_{u≠0}t_u=4z−k−3.

Now for each nonzero quotient shift v, let m(v) be the total unordered pair count on its four lifts, and r_u(v) the signed count on those lifts using χ_u (here r_u(v) denotes a function, distinct from the preceding scalar norm r_u). Each lift has positive integer count. Parseval on K and concentration of excess at one lift give
  Σ_{u≠0} r_u(v)² ≤3(m(v)−4)².
Also f_u*f_u(v)=2r_u(v) for nonzero v, including m(v) at u=0. Hence summing over v≠0, and using Fourier Parseval on Q, gives
  Σ_{u≠0} (H_u−256 n_u²)
   ≤3[H_0−256 n_0²−32·256(1176−D)+64·256·255].
Indeed total m(v) over nonzero v is C(49,2)−D=1176−D, and there are255 shifts.

Subtract the right side from the left, inserting the exact formulas above and collecting terms. The result is
  4096 [D²−L+2D+3a−12k−42z+99].
But D²−L=2Σ_{i<j}d_i d_j≥6, D≥3, k≤4,z≤1,a≥0. Therefore this difference is at least 4096·(6+6−48−42+99)=4096·21>0. Contradiction.

Thus every normalized A49 under cap13 has a quadratic phase which is NOT elliptic rank2 with radical restriction zero. This closes that family for both centroid-membership cases and does not even require the separate multiplicity cap10.

Cross-check: prior exact enumeration including cap10 found 4,368 feasible local spectral count configurations and rejected all by the same signed-pair inequality; the independent direct histogram replay also returns 4,368 and minimum positive gap135168. They are archived in a49_rank2_quotient_energy.py and a49_rank2_pair_energy_independent.py. The analytic inequality supersedes the need for either enumeration. Hyperbolic rank2 (764 local spectra remained from 4,322) and balanced rank2 remain open, as do larger ranks.

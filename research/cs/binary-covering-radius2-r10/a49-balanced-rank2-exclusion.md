# Balanced polar-rank-two phase excluded under global cap13

Combining this finite exact certificate with the analytic rank0 and rank2-zero-radical arguments, all phase polar ranks 0 and 2 are excluded for a hypothetical A49. This does not yet exclude ranks 4,6,8,10.

Let A be a centroid-normalized 49-point difference basis in F2^10 satisfying the established nontrivial Walsh cap13 and pair multiplicity cap10. Suppose q=wt_A/2 mod2 has polar rank2 and the restriction to its radical is nonzero. Let R0 be the kernel of that restriction within the radical. It has dimension7; K=R0^⊥ has dimension3. On K* identify the eight character cosets with u=(u0,u1,u2), so q(u)=u0*u1+u2. This normal form follows by choosing a symplectic pair in the polar nondegenerate part, and a radical vector on which q=1; adding that radical vector to either symplectic basis element removes its linear q value.

## Finite local data
For h∈K nonzero let d_h be the number of unordered A-pairs of difference h. By coverage and earlier cap10, 1≤d_h≤10. Let origin mask O=1_{A∩K}, k=|O| and D=Σ_{h≠0}d_h. Since f'_0=p−δ0 has total48 and its 127 nonprincipal Fourier magnitudes≤8, its squared norm is ≤(48²+127·64)/128=81.5. But norm=50+2D−2k is even, hence D≤15+k. Each d_h is at least the number of physical pairs in O with that difference. These elementary restrictions are sufficient to exhaust all necessary local profiles: exactly 6,524,677 choices of O and d_h. They are not point sets in F2^10.

On Q=F2^7, let f_u be signed occupancy for K-character u, and χ_u(h)=(-1)^{u·h}. The value f_u(0)=Σ_{h∈O}χ_u(h) and norm n_u=49+2Σ_{h≠0}χ_u(h)d_h are fixed by the local data. Fourier values W_A are:
- principal coset: 49 at the trivial character, rest 1,−7,9;
- nonprincipal q=0 cosets: 1,−7,9;
- q=1 cosets: −11,−3,5,13.
For each coset, its first moment is 128 f_u(0) and second moment 128 n_u. All possible integer histogram counts for these tiny character alphabets yield the minimum and maximum possible fourth moment H_u. We reject the local data if any such histogram is absent. 6,183,469 profiles survive.

## Energy inequalities on all kernels J≤K
For each subgroup J of order b≥2 and character η of J, let f^J_η be signed occupancy on V/J, M=1024/b. Its squared norm is n^J_η=49+2Σ_{h∈J\{0}}η(h)d_h. Its Fourier fourth moment H^J_η is the sum of H_u over all extensions u of η to K. Write D_J=Σ_{h∈J\{0}}d_h.
For every nonzero quotient direction v, all b physical lifts occur; their unsigned count m and any signed count r_η satisfy |r_η|≤m−b, and the sum of nontrivial signed squared counts is ≤(b−1)(m−b)². Fourier Parseval then gives both
 H^J_η−M(n^J_η)² ≤ R_J    (each nontrivial η),
 Σ_{η≠1}(H^J_η−M(n^J_η)²) ≤ (b−1) R_J,
 where
 R_J=H^J_1−M(n^J_1)²−8bM(1176−D_J)+4b² M(M−1).
These are necessary since total m over nonzero quotient shifts is1176−D_J.
For a safe relaxation, use the independent upper bound H_u for every coset extending the trivial η and lower bounds for the others. This can only make inequalities easier to satisfy. Thus any violation disproves the local profile. No common feasibility of independently selected extremal histograms is assumed.

Exhaustion in a49_balanced_rank2_quotient.cpp: of 6,183,469 local profiles with all allowed spectral counts, 6,181,381 fail at full K, and all remaining 2,088 fail a smaller (four-lift) kernel. Exact replay took0.602s. No search node cap. Full candidate counting and Fourier bounds were independently reimplemented in a49_balanced_rank2_independent.cpp using direct enumeration of the little spectral histograms rather than closed formulas. It returns exactly 6,524,677 local distributions, 6,183,469 spectral candidates, all rejected, zero unresolved.

Reproduce:
  g++ -O3 -std=c++17 a49_balanced_rank2_quotient.cpp -o /tmp/r2b
  /tmp/r2b
  g++ -O3 -std=c++17 a49_balanced_rank2_independent.cpp -o /tmp/r2b2
  /tmp/r2b2
This is exact ordinary computation, not a Lean proof. It handles the balanced case for either origin membership.

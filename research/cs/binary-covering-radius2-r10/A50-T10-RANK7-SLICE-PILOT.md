# Multiplicity ten: affine double-fibre rank at least seven; rank-seven slice reduction

Assume previously proved global Walsh cap16 and multiplicity cap10. For a direction with ten unordered pairs, D (ten double fibres) in F2^9 has affine rank r. The corrected residual R has mass103 and nontrivial Fourier identity fhat^2-2 Dhat^2=46+2 Rhat, f=2D+S with thirty singleton fibres.

Translate so D lies in its linear span. If r<=6, the constant-on-D annihilator contains a 3D subspace. Its eight-cell projected f histogram has root cell at least20, but maximum possible root is (50+3*14+4*16)/8=19.5 (if centroid restriction nonzero), or (50+7*14)/8=18.5 otherwise. The bound uses W=2 mod4 on centroid-zero characters and W=0 mod4 otherwise, hence nontrivial absolute bounds14 and16. Contradiction. Thus affine rank >=7.

If r=7, the constant-on-D annihilator is 2D. Enumerate its three signed f Fourier coefficients in {-14,-10,...,14} or {-16,-12,...,16} according to centroid; take Rhat=(W²-246)/2 on these three chars. Inverse Walsh gives nonnegative integral f,R with f root>=20. Up to coordinate swap and nonzero centroid normalization, precisely four slice profiles (f,R):
 (23,9,9,9), (7,32,32,32) gamma0;
 (23,9,8,10), (8,31,18,46) gamma1;
 (23,7,10,10), (10,5,44,44) gamma1;
 (24,8,9,9), (22,17,32,32) gamma1.
The ten D points have two independent affine relations, even weights>=4. Grouping relation generator columns into zero and three positive-color populations gives seven sorted groups: (3,1,3,3),(1,1,3,5),(4,2,2,2),(2,2,2,4),(0,2,2,6),(0,2,4,4),(1,3,3,3).

New joint signed projection: for a character restriction on D with weight k, let X=10-2k. All four lifts have signed W values respecting the centroid and Walsh cap. Invert their length-four transform to get layer singleton Fourier values Shat, subtracting 2X in root. Invert their squared corrected residual values to get Rhat in all four layers. Each of eight coordinates must lie within its layer mass with its parity. Keep the full 8-dimensional tuple, not merely the four residual entries. Then every selected subgroup projection must reconstruct eight nonnegative integral histograms. This is a larger coupling than the old residual-only screen. Pilot code included; no complete rank-seven exclusion claimed yet.

The actual joint eight-layer screen normalizes all 120 group/centroid/slice cases (include odd normalized centroid counts when the three relation-color sizes are odd, since flipping a whole odd group preserves all tested even-subset evaluations). It refutes 109 using dimension at most3 and nine additional cases at dimension4; all 118 exclusion certificates independently confirmed by all-coordinate projection joins. Direct independent option generation from the eight-layer singleton Fourier values (instead of W) verifies every option of all five raw root profiles. Only two remaining cases, both in profile f=(24,8,9,9), R=(22,17,32,32), relation groups (0,2,4,4) and (1,3,3,3), need further work. These are partial structural results for multiplicity ten; the global cap10 proved earlier remains unchanged.

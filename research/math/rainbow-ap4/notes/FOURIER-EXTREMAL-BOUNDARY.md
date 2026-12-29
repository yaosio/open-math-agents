# A quantitative exclusion near the extremal linear Fourier boundary

Ordinary mathematical consequence of the stable two-interval theorem in NEAR-INTERVAL.md, not a proof for general colorings.

Let p>=100000 be prime and q=floor(p/4). For a subset A of size a∈{q,q+1}, the maximum possible unnormalized first Fourier magnitude at a nonzero frequency is

    M_a = sin(πa/p)/sin(π/p).

This is attained by an interval in that frequency direction (an affine image of consecutive residues). **Theorem:** if two of the four balanced color classes have Fourier magnitudes at the SAME nonzero frequency at least M_a−10^(−9)p and M_b−10^(−9)p respectively, then the coloring contains a rainbow 4AP. This provides a rigorously explicit gap from the linear spectral extremal boundary. The constants are deliberately conservative.

## Quantitative rearrangement

After scaling by the common nonzero frequency, let S=∑_{x∈A} exp(2πix/p), θ=arg S. Choosing the a residues I closest to phase θ maximizes the projection onto the phase (ties can be decided to make I a cyclic interval). Its total phase projection is <=M_a, the interval's Fourier magnitude by geometric summation. The deficit δ=M_a−|S| thus dominates the difference between the projection of I and that of A. It is always nonnegative (this also proves maximality of M_a).

Let r be distance in residue units of the ath closest residue to the phase center, so (a−1)/2<=r<=(a+1)/2 by elementary integer interval counting. Let m=|I\A|=|A\I|. Every inserted A point outside I has phase projection <=cos(2πr/p). If m>=16, set k=floor(m/4)−1>=m/8. At most 2k+2<=m/2 residues in I lie at distance between r−k and r (the two boundary arcs of length k). Thus at least m/2 removed residues are at distance <=r−k. Here r−k>=p/32 and r<p/4 since a∈{q,q+1}. Throughout that angular range sin>=1/8, from sin t>=2t/π on [0,π/2]. Each of those removed residues contributes at least

    cos(2π(r−k)/p)−cos(2πr/p) >= πk/(4p) >= k/(2p)

relative to any inserted point. All other removed-minus-inserted projection differences are nonnegative. So δ>=m²/(32p). If δ<=10^(−9)p, this gives m<=sqrt(32·10^(−9))p<p/5000, and m<=15 also implies m<=p/5000 at p>=100000. The same bound holds for the second color's best interval in the common affine direction.

## Make the templates disjoint

Trim each best interval to q points, retaining at most m missing correct-color points each. Because A and B are disjoint, any overlap between their q-point templates has size <=m_A+m_B. Two q-point cyclic intervals with q<p/2 either do not overlap or have one contiguous overlap (including possible coincidence); shifting one of them away from the overlap by its overlap size makes them disjoint. This can add at most the shift size to its miscolored points. Thus the disjoint quarter-interval templates have total defects at most 2(m_A+m_B)<=4p/5000=p/1250. Then q>=150(p/1250)+400 for p>=100000. Apply the exact robust scattered-defect interval theorem in NEAR-INTERVAL.md. This proves the Fourier-boundary exclusion without a finite search.

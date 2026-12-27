# Last zero-centroid 18/31 histograms: exceptional-set geometry and one more complete elimination

Use notation from a49-18-zero-centroid-final-eleven.md. T contains0, B and S size18, e(B)=0 or2, D mass14, C mass32; both C(B^c) and D(S^c) have equal mass r. Put j=14−r, and E_D,E_C for counts of rectangles joining two exceptional (outside S / outside B, respectively) sites in the T*B / T*S cross-collision graphs. Let D_S^2=Σ_{s∈S}D(s)^2. Counting labeled square wedges on B–S:
 - S-side defective wedges are sum_{d outside S} C(1+2D(d),2) minus 2E_D.
 - B-side defects are sum_{c outside B} C(1+2C(c),2) minus 2E_C.
Both identities count wedges at inside positions among the wedges at outside opposite square centers; rectangles between two outside sites subtract both outside wedges. Nondefective wedge totals agree between B and S, yielding exact equality
  Σ_{b∈B} C(b)^2 =18+2j+D_S^2 + (def_B−def_S)/2.
Using pair edge capacity floor(min representations/2) for E_D and E_C≥0 gives an exact upper bound on C^2 for each possible outside C integer partition (sum r, entries≤8). The exact Fourier constraints from previous eleven-hist proof certify incompatibility with sufficiently low upper bounds, 14 Farkas certificates (a49_18_final_defect_bound.py). This eliminates three histograms outright and many C partitions.

## Local Y obstruction
For exterior position c with C(c)=a>0, let Y=S∩(T+c), size m=2a+1. Every nonzero difference d in Y+Y yields repeated T*S representation at c+d, which must be in B or at another exterior site. Thus for set E of at most L=l−1 excluded directions from D(Y), where l=#outside-C sites, the required subset Z=D(Y)−E lies in B+c. Also T contains Y+c. Consequently
  Σ_d m_B(d)m_T(d) ≥ Σ_d m_Z(d)m_Y(d).
For any Y pair of difference d, at least m−2−2L third points y give two nonzero Y-differences both in Z; at most two such third points give the same pair of Z. Thus lower bound max(0,a−l+1)·C(m,2). This immediately excludes all a≥5 in the remaining r≤9 partitions. For a=4, only L=3,4,5 could survive that bound; normalized exact enumeration of 50,864 affine-coordinate configurations of nine Y points checks the simple weighted deleted-degree bound Σ_edges weight − sum_{top L} degree >50 (minimum 147,112,77 respectively), a49_smallC_shape_bounds.py. Hence max a≤3.

For each y∈Y, T*B(y)≥m−1−bad_y where bad_y counts Y neighbors whose pair difference was excluded, and r(y) is even because y∈S. Therefore
  D(y)≥max(0,a−1−floor(bad_y/2)).
The lower list of D(y) must fit in the known histogram D_S. For a=1,2,3, exact normalized affine shape enumeration of Y plus possible E deletion choices (at most L, safely enlarged when only checking feasibility) and exact weighted edge count on Z gives a49_smallC_Y_obstruction.py. 653 tests in0.027s exclude all but four hist/e(B) variants (hist indices 4,6,9 zero-based; 4 has e(B)=0 or2). Next for each c minimize Σ_{d∈E}m_Y(d), exactly the number of internal rectangles incident to that exterior site. Enumerate up to L deletions; unlike feasibility, now allow fewer. a49_smallC_internal_bound.py gives necessary min-incidence counts; each must be ≤Σ_{c'≠c}min(C(c),C(c')), and total lower bound E_C≥ceil(sum incidences/2). Updating exact C² upper and integer Farkas check (a49_18_final_incidence_cert.py) leaves only histograms 4 and6:
- hist4 e_B0: outside C [2,2,2].
- hist4 e_B2: outside C [2,2,2] or [2,2,1,1].
- hist6 e_B0: outside C [2,2,2,2,1], with E_C≥4.

## Hist6 excluded without further search
Hist6 has D_out=[2,2,2,3], D_S values 1 at three, 2 at one, zero elsewhere; j=5. The exact wedge equality gives C²=48+E_D−E_C. Fourier moments require C²≥56 (exact integer certificate a49-18-hist6-C2lower-cert.json excludes C²≤54; parity even). E_D≤12, E_C≥4, so E_C=4 and E_D=12. Moreover each of the four C=2 exterior centers requires ≥2 incident internal rectangles by the local Y test; all four have exactly2 and the C=1 site has0.

Each C=2 center c has Y_c of size5. At least one y must have bad_y≥2 (only four positive D_S sites). Its two bad pairs must therefore share a vertex and have distinct directions (a repeated single direction consists of disjoint pairs). The remaining four Y vertices necessarily all have positive D_S. Thus letting P be the fixed four positive D_S points, each Y_c contains P, with its two bad pairs involving the one other point. Every direction of a pair within P is not an exceptional difference from c, because then that would be a third bad pair or would make one of the two directions repeated, contradicting the shared-vertex description. Therefore each of the four distinct centers c has c+D(P)⊂B and c+P⊂T, where D(P) is the nonzero pair difference set.

If P is an affine plane, L=dir(P) dimension2 and D(P)=L\{0}. No two centers lie in same L-coset (their difference would belong to D(P), forcing one into B). Each B contains3 points in each of four distinct L-cosets, T contains four full L-cosets, so m_B(d)≥4,m_T(d)≥8 for each of three nonzero d∈L. Their shared rectangle product≥96, exceeding the actual49.
If P is an affine tetrahedron, L dimension3, D(P)=L\{0,g} for missing g≠0. At most two of the four centers can lie in same L-coset, and if two do, their difference must be g; their P translates are disjoint (as g absent from D(P)). Thus for all six d∈D(P), T contributes at least one pair per four centers (even within a common coset the P translates are disjoint): m_T(d)≥4. B contains six points of each of at least two distinct L-cosets, so m_B(d)≥4 by pigeonhole of pairs in each 8-cell. Again shared product≥96>49. Contradiction.

Consequently just the hist4 three variants remain, with the stated C² lower bound for hist6 certified by exact integer arithmetic. Hist4 has e positive distribution 13×1,2×3,3×4,3×5; D_out [2,2,2], D_S has two value1 and three value2, j=8. This is not yet the full branch proof.

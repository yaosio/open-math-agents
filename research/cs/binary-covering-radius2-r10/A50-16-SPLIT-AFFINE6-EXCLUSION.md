# Affine-span-six 16/34 split excluded
Ordinary exact proof, continuing A50-16-SPLIT-AFFINE5-EXCLUSION.md. No global A50 exclusion.
T is 16-point side, translated into V=its affine span of dimension6. B has34 points across eight V-cosets (external F2^3); each fibre size≥4 to cover all64 cross sums with T. Histograms are (4^6,5,5) or (4^7,6). Each size4 fibre tiles V exactly with T. For external nonzero d, four unordered fibre pairs must cover all64 internal differences. Base capacity64 plus extras gives at most73 pair occurrences (at most 9 surplus). Any same-direction affine 2-plane pair loses12, any two intersecting-plane pairs lose at least16.

## Aperiodic T
A size4 tiler is an affine plane or an affine-independent tetrahedron. In tetrahedron case its affine span is 3D, and each T-fibre in that span must be a 2-point tile complement; the difference is uniquely the sum of the four tetrahedron vertices, so T would have a nonzero period. Thus every tight B fibre is an affine plane.
Every pair of tight fibre plane directions must be distinct, and at most one intersecting pair for any external difference d≠0. At least six tight fibres exist. By affine action of F2^3, choose any six tight labels and normalize them to {0,1,2,3,4,5}. Their six plane directions P must have intersection graph whose intersecting edges have pairwise distinct XOR labels. (Any two such intersecting planes would waste ≥8+8 >9 for the same shift.) In particular ≤7 pairwise intersections.
Normalize a plane tiler as vertical 2-space; T is a graph f:F2^4→F2². Subtract an affine map of f to make f(0)=f(e1)=...=f(e4)=0. The remaining 11 values are arbitrary among four outputs. Full affine rank6 means these values span F2². Enumerate all 4^11 possibilities; exclude periods (translation difference has 8 unordered representations). For each graph, form its 63-bit missing nonzero-difference mask. Possible plane directions are exactly triples {a,b,a+b} in that mask, and only the mask matters. The main enumeration yields 4,188,162 full-rank normalized graphs, 4,185,012 aperiodic; 35,280 have at least six tilers, with 24,600 distinct missing masks. Minimum intersection-count test leaves 11,520 masks; exact six-label colouring rejects every one in 9,630,720 nodes. An independent implementation builds missing masks from derivative sets rather than point pairs, skips intersection-count prefilter entirely, and uses different order of external labels. It checks all 24,600 masks, 53,932,440 nodes, no leaves. Main 2.079+0.440s; independent 6.492s. No caps.

## Periodic T
If T period group has dimension≥2, quotient T has ≤4 points; affine rank of T then ≤5, contradiction. Therefore period H has size2. Quotient T/H is an eight-set of rank5, aperiodic. Tight four-point B fibres project injectively (period difference would collide cross sums) and tile quotient F2^5 with T/H. Again a tetrahedral tiler implies period via the preceding tetrahedron argument, so all projected tight fibres are affine planes.
Normalize T/H to zero, five independent unit vectors, two additional points. The complete 325 normalized roots are tiny; 225 permit no plane tile, 90 permit two (directions span order8), 10 permit six (span order16). Therefore all plane directions in each case lie in a common hyperplane U of F2^5, and every tight B fibre lies in one U-coset after projection. In original V this is a hyperplane with 32 points on each side. Let b_i be number of B_i on U-side0, n_i size of fibre. Tight n_i=4 has b_i∈{0,4}; others allow all counts. For each external d, same-side and opposite-side pair counts must both be≥32, since each of the 32 target internal x values is required. Enumerate all such b for the two size histograms; none passes. This excludes periodic case, completing the entire affine rank6 split.

Reproduce main exact computation:
```sh
g++ -O3 -march=native a50_t16_graph_tilers.cpp -o /tmp/a50t16tilers
g++ -O3 -march=native a50_t16_tiler_colouring.cpp -o /tmp/a50t16color
/tmp/a50t16tilers > masks.txt
/tmp/a50t16color < masks.txt
g++ -O3 -march=native a50_affine6_independent.cpp -o /tmp/a50affine6audit
/tmp/a50affine6audit
python a50_affine6_periodic.py
```
Together with no affine4-flat and affine5 theorem, a hypothetical A50 with 16/34 split has smaller fibre affine span at least7.

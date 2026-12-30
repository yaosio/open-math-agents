# Global fourth-order moment strengthening
No numerical code-size bound improvement or 100-word code yet. All cuts are necessary constraints; floating-point infeasibility would require an exact certificate.

Independent helper audited four_point_orbits.cpp, four_point_global_lp.py and replacement separator for the unconditional 111 endpoint; no invalid rows found. Exact orbit census: 2,283,228 valid unordered word pairs, 1,516,229,604 valid unordered triples, 720,061,264,440 valid unordered quadruples. These are compressed into 5,54,2188 valid orbits respectively. 2249 variables includes empty and singleton. The known99 seed is independently checked pairwise, and counted all 4,851 pairs, 156,849 triples and 3,764,376 quadruples. The rational moment vector passes all 33,762 atomic inequalities and 2,919 homogeneous universal PSD/Delsarte cuts exactly. This is a sanity test, not by itself a proof of general validity.

Additional exact separations:
- Pair-conditioned selected/unselected PSD: m(x,y), m(0,x,y), m(p,x,y), m(0,p,x,y) linearly combine for each membership of fixed anchors. Integer eigenvectors produce exact homogeneous rows. Mapping agrees with all 95 previous root orbit keys. First pass 2,920 rows (2,876 prior root PSD, 44 extra including Delsarte/occupancy), 2,163 violated at earlier candidate.
- Mixed-box replacement and balanced swaps: replace a selected independent target set by a same-size independent set with differing marginals; at endpoint balance this requires an additional blocker outside the original set. 197 unique violated cuts from 117,036 local target swaps, all independently valid. Replacement box capacities are published unconditional even in conditional mode.
- Products of nonnegative hole and blocker slacks, conditioned on anchor-pair membership. 765 distinct exact cuts from diverse violated values. Integer second moments of cell counts: (n-k)(n-k-1)>=0 and (n-l)(u-n)>=0; 64 exact cuts.
- Global histogram second moments: for each valid unordered 2/3/4-point orbit count ordered pairs of pairs whose union is that set, multiply by ambient orbit size and m(S). Every histogram of an actual isometric image is deterministic. The exact known99 moment matrix has rank one, direct distances [874,1375,1125,1223,254] for 3..7. A numerical candidate exhibited negative histogram covariance eigenvalue and 135 exact constraints were generated, 130 violated.
- Marked-axis histogram: distinguish same/different on a designated coordinate. Coefficients use average over seven representative columns, exactly integral. Exact moment census matches direct seven-axis histograms from the real99 code. Products of pure and mixed Delsarte forms, integer rounding, and balance at 111. First pass 54 cuts, 43 violated, negative eigenvalue.

Optimization: cold dual-simplex took 30-98 seconds per early LP, warm simplex 33-77 seconds. Interior point without crossover was 7-10 seconds on stronger model, fewer violated base rows. The final consolidated model uses all new rows, deduplicates, separates iteratively, and retains raw exact coefficients. At step 8 all 237,144 base linear inequalities held numerically, but selected-pair PSD still violated. No global contradiction yet.

Use earlier four-point directory for base generator. To produce ambient census and exact known-code tests:
  g++ -O3 -std=c++17 four_point_exact_code_moments.cpp -o /tmp/a373-four-point-code-moments
  /tmp/a373-four-point-code-moments <known99-seed.txt >/tmp/a373-four-point-known99-moments.txt
  g++ -O3 -std=c++17 four_point_orbit_ambient.cpp -o /tmp/a373-four-point-ambient
  /tmp/a373-four-point-ambient >/tmp/a373-four-point-ambient.txt
  g++ -O3 -std=c++17 four_point_orbit_ambient_axes.cpp -o /tmp/a373-four-point-ambient-axes
  /tmp/a373-four-point-ambient-axes >/tmp/a373-four-point-ambient-axes.txt
  g++ -O3 -std=c++17 four_point_pair_psd_maps.cpp -o /tmp/a373-four-point-pair-maps
  /tmp/a373-four-point-pair-maps scratch-cache/four-point-root3.bin 0 >/dev/null
  for d in 3 4 5 6 7; do /tmp/a373-four-point-pair-maps scratch-cache/four-point-pair-d$d.bin $d >/dev/null; done
Other scripts use the base generated NPZ and current candidate in scratch-cache; copy source files to source/ to run consolidated driver. No secrets or private data. The 105 mode relies on Lyons reported, unaccepted restricted-pair bound, unlike unconditional 111 mode. The original 100-word problem remains open.

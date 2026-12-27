# Complete exclusion of S30 in the nonzero-centroid 18/31 cut
All earlier branches r≥7, higher-entropy E≤110 size6 high span and shared planes were eliminated via preceding exact proof notes. The last three candidate histograms (sixfold overlap, energy102) are
 [6,4,4,4,4,4,4] +23 r2,
 [6,5,4,4,4,4] +25 r2,
 [6,5,5,4,4] +27 r2.
Every X6 is simplex rank5 and span excess≤23 by preceding general lemmas.

With E102, normalized spectral cost≤4. Exact product-first q16 quotient enumeration with root B0,T0≥6, e(W)≥20, weighted cost≤4 and pair coverage capacity≥46 in root W (31 nonzero physical directions plus15 common simplex differences), all other quotient directions capacity≥32, completed with 13,102 basis-normalized labels (no cap), source a49_X6_all_E102_profiles.cpp. Filter eW≤23, and allocate each permitted global cross-excess histogram to actual quotient bins with 15 distinct simplex difference sites plus the root heavy shift in origin. Necessary histogram allocation is exact recursive bin allocation, not a heuristic; 9,012 labels survive. Under exhaustive GL4 action, 36 canonical roots (source a49_S30_E102_parent_filter.py, archived JSON). For each root refine the six omitted-vertex forms; parent mass e determines root child excess between15 and e−5, integer product sum, and remaining polynomial budget≤4−parent cost. Exact child-min solver a49_X6_E102_all_child_min.cpp uses excess triangle constraints and partial inverse signed-sum intervals for valid integer T fibre counts. All 36 roots processed, no caps. Results log a49-S30-E102-all-child-min.log.

Nine roots have any local child:
- roots4,12,14,17,22: γ projection0 and only γ-minority forms feasible, but its odd subset cannot be all six vertices; contradiction.
- root34: γ projection0 and only γ-majority forms feasible, but its odd subset cannot be empty; contradiction.
- root32: γ projection0, sole B extra must be in minority in both γ-majority and minority forms, i.e. belongs to all six indices and is even; contradiction.
- root20: γ projection nonzero, can choose extension highbit0 for each omitted-vertex form. The only valid row forces sole T extra in minority, again all six indices and even; contradiction.
- root3: same unique E98 root in a49-18-E98-X6-closure.md, B0=T0=6, γ projection7, eW20. Internal pair capacity is46, and the B fibre at γ contains4 points. Six pairwise differences of that fibre must all be distinct uncovered weight4/6 directions of the simplex. Total pairwise Hamming distance at most24 (per-coordinate maximum4 times six coordinates), so equality forces each coordinate balanced and XOR of all four points zero, hence repeated pair differences. Impossible.

This excludes all three final S30 histograms. Combined with earlier branches, **S30 entirely excluded** for nonzero centroid 18/31 under established global Walsh cap13. Remaining support sizes S18,22,26 only. No unconditional improvement of whole problem bound48–50 yet.

## General E102 six-overlap exclusion (beyond S30)
Dropping the S30 histogram-specific bin allocation and retaining every q16 root with eW≤23 leaves 9,152 labeled candidates, exactly40 canonical. The 36 previously checked are a subset; the four additional canonical roots (indices25,26,28,36 in a49-all-E102-parent-canonical.json) were refined with the identical child-min solver and no caps. None has any valid child (a49-all-E102-new-child-min.log: margins exhausted cost5,5,2,5 with residual budgets4,4,1,4). Thus E102 cannot contain an X6 in ANY support size, not only S30.

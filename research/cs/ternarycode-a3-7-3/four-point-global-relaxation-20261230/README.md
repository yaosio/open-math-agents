# Global four-point moment relaxation
Exploratory exact-coefficient model, not a certified upper bound. This uses the whole code, not a low/high branch or enumerated triple-excess case.

For a fixed code C of size M, take the uniform random Hamming isometry of C. For each set S of at most 4 words, define m(S)=Pr(S⊆C')/(M/2187). This gives singleton 1, empty 2187/M, forbidden sets 0, and 0≤m(S)≤1 for nonempty S. It satisfies exact cardinality sums sum_y m(S∪{y})=M m(S) for |S|≤3. Atomic selected/unselected membership probabilities are nonnegative by inclusion-exclusion. Each coordinate column of k words is a partition of k row labels into at most three classes. There are 14 partitions for k=4; the multiset of seven partitions characterizes orbits under independent symbol permutations and coordinate permutations. Canonicalize under all k! row permutations. The program exhausts all multisets; distinct unordered orbit counts including forbidden are 1,7,87,3990 respectively for k=1,2,3,4. Number of variables including empty is 2249.

For 111 unconditional, the published mixed N(1,6,3)≤74 forces every single-color class 37. For 105 mode 'reported', cap70 is conditional on Lyons' unaccepted proof and must not be treated as established. Mixed cap table as published in https://aeb.win.tue.nl/codes/23codes.html. Conditional on arbitrary membership of up to three distinct mutually compatible anchors, encode all one-/two-coordinate mixed box capacities, coordinate balance or bounds, every radius-one ball, and at saturated endpoint every radius-two double-blocker constraint and signed port coverage. All coefficients are integer. Bounds and normalization are as above. For fixed selected pair, the matrix with entries m(pair∪{x,y}) is PSD. Entries for words conflicting with either anchor are identically zero, so delete their rows/columns. The separation uses integer vectors and records exact cut coefficients. Numeric solver results do not constitute proofs; any alleged infeasibility needs an exact rational certificate and independent validity checks.

Build:
    g++ -O3 -std=c++17 four_point_orbits.cpp -o /tmp/a373-four-point-orbits
    /tmp/a373-four-point-orbits /tmp/a373-four-point-maps.bin >/tmp/a373-four-point-atomic.txt
    g++ -O3 -std=c++17 four_point_pair_psd_maps.cpp -o /tmp/a373-four-point-pair-maps
    mkdir -p scratch-cache
    for d in 3 4 5 6 7; do /tmp/a373-four-point-pair-maps scratch-cache/four-point-pair-d$d.bin $d >/dev/null; done
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python four_point_global_lp.py 111 pub

The first monolithic LP exhausted memory; revised sparse row generation builds the full 237144 inequalities and 2788 exact equalities but works with subsets and separates violated rows. At first solve, 35859 rows feasible, 9357 other inequalities violated, 2500 separated. No conclusion yet.

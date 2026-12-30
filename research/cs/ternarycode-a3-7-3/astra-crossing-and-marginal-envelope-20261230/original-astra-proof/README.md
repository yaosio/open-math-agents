# Crossing large shortenings in the ternary seven-code problem

## Results and scope

I found no 100-word code and no general impossibility proof. The main result is a computer-assisted **obstruction to two intersecting 34-word sections**. It applies even if there are no heavy fibers. The second result excludes every nine-word triple fiber. Neither argument assumes a completion of low-order marginals to an array, linearity, a particular distance histogram, or the presence of three heavy fibers.

Let C have length seven, alphabet {0,1,2} and minimum distance at least three. Write n(i,a) for a symbol count and t(T,y) for the occupancy of the cell with pattern y on the three positions T. Define

    q(i,a) = sum over T containing i and y_i=a of max(0,t(T,y)-4).

**Theorem 1.** For all but at most one coordinate i, simultaneously for all three a,

    n(i,a) <= 33 + q(i,a).

This holds for any size. At size 100 the following are immediate.

* At least six coordinate positions occur in triples with a cell of size at least five. For each nonexceptional position, every symbol of frequency at least 34 must participate, with the quantitative excess above.
* At least two different triple projections contain a cell of size at least five. Thus one may normalize a five-word fiber and require a second such projection. This discards every case where all 35 projections are balanced, and even all cases with no cell above four regardless of lower occupancies.
* Let E_d count unordered distance-d pairs, B3 = 4 E_3 + E_4, and R = B3 - 4830. Then **R >= 2**. In fact, for an exceptional position e,

      R >= sum_(T,y) (t(T,y)-4)_+
        >= ceil( sum_{i != e,a} (n(i,a)-33)_+ / 3 ).

  Each projection has pair count 138 plus the sum of (t-3)(t-4)/2 over its cells, which proves the first inequality. Each positive excess counts three times across all q. At R=2 the two size-five cells have disjoint triples of coordinates, every other cell is 3 or 4, and the six involved coordinates have frequencies (34,33,33) with the 34-symbol in the five-cell. This follows from equality throughout and the need to cover six positions. This case remains open.

**Theorem 2.** At size 100, every section with at least 36 words has every two-coordinate cell nonempty. In the original code, n(i,a) >= 36 implies t(T,y) >= 1 whenever i belongs to T and y_i=a.

**Theorem 3.** At size 100, every t(T,y) is at most eight.

The first theorem has a self-contained finite check. The second and third use published small mixed-code classifications. No result here needs the newer reported 105 bound or any assumed 30-symbol lower bound. The computations are exact integer enumerations, not proof-assistant formalizations.

## 1. The crossing argument

A section is obtained by fixing one coordinate and deleting it. Call a six-coordinate code capped if all its two-coordinate cells have size at most four.

### Finite lemma

Two capped sections of size 34 on different coordinate axes cannot be the two complete sections of one distance-three code. The other five coordinates are common to the two sections. In each section distinguish the coordinate fixed by the other, and partition its five-letter projections as follows.

* The core consists of words with the other fixed symbol.
* The outside set consists of the words with either of the other two symbols, forgetting which of the two.

The projection is injective by distance. Both cores must coincide. The outside sets must be disjoint, since an equal tail in both gives distance two. These conditions also suffice for the union of the two sections, since every pair not already tested in one section is such a cross pair. Each core has size 10 through 12 by summing the pair caps and using 34-2·12 = 10.

There are 26 isometry types of capped 34-word codes of length six. For each ordered pair of types and choices of distinguished coordinate and symbol, enumerate all five-coordinate isometries mapping one core onto the other. The following counts include multiplicities, with no division by stabilizers.

| Core size | Alignments | Minimum outside intersection | Disjoint |
|---|---:|---:|---:|
| 10 | 62 | 24 | 0 |
| 11 | 6,454 | 20 | 0 |
| 12 | 76,056 | 1 | 0 |

Thus the obstruction can be quite tight. A core of size ten actually forces the whole outside set. At twelve a single repeated tail can be the only conflict.

### Why the lemma gives the weighted inequality

Suppose n(i,a)-q(i,a) and n(j,b)-q(j,b) are both at least 34 for i different from j. Work inside the union of these two sections. First reduce each overfull triple cell that fixes both (i,a) and (j,b) to four. Delete its excess words from the common core in both sections. The cost to each section is charged to the corresponding summands of its q.

Next, in each section separately, reduce every remaining overfull pair cell of that section to four, deleting only outside the common core. This is always possible. A pair cell using the distinguished coordinate either lies outside the core or was already treated. Any other pair cell meets the core in a four-coordinate fiber of the original code. Such a fiber has at most three words because its three remaining coordinates must differ pairwise in every position. Deletions can only reduce future costs. Each section retains at least 34 words, and both still have the very same core. The core has at most 12 words by the pair cap, so trim any surplus to 34 entirely outside it. The finite lemma is contradicted. This proves Theorem 1.

This simultaneous deletion is important. Independently trimming the two sections without controlling their common core would leave a gap.

### Reproducing the capped classification

1. Fix any coordinate in a capped 34-code. Its three counts are at most 12, so one is 12. In that layer every symbol in each of the other five coordinates occurs exactly four times. Normalize it to layer zero.
2. In such a uniform five-coordinate layer, split again into three four-word codes of length four. `uniform.py` enumerates all 44,064 possible four-word sets by the distance-three clique recursion and normalizes the first under all 31,104 Hamming isometries. Five representatives suffice. Enumerate the second set at cross-distance at least two from the first. Look up every third set by its required symbol histogram and check both cross distances. Base-16 digits for each histogram entry are carry-free. Order the last two sets to remove the swap. This gives 318, 440, 821, 1734 and 1531 rows, respectively. `reduce.cpp` translates every possible root to zero and tries all signed coordinate permutations. The 4,844 rows reduce to exactly 122 classes.
3. For each normalized 12-set A, the remaining two five-coordinate layers use the 111 tails outside its radius-one balls. Split both layers by the same further coordinate. Their six cell sizes t_j are at most four and sum to 22, hence are 2 through 4. Enumerate all such vectors with the first remaining layer at least as large as the second. In `paired.cpp` the two cells in a common column are filled consecutively, densest column first. Within one cell the four-letter tails must have distance at least three, between cells in a row or column at least two, and otherwise at least one. The counters singles enforce pairs involving the initial coordinate. The 90 counters mp enforce all ten pairs among the other five coordinates. No bounds from the seven-coordinate problem are needed. The search returns 492 rows before quotienting, including multiple descriptions of the same code.
4. `canonical.py` checks every row literally and canonicalizes by rooting at every word with least distance signature, ordering symbols and coordinates by invariant signatures and trying every tie. The minimum sorted word list is a complete isometry invariant. Even retaining duplicates would be safe for the zero-disjointness test.
5. `collisions.cpp` indexes each target core after translation by each of its points, storing the translated outside mask. For each source choose just its first core point and try 5!·32 signed permutations after translating that point to zero. Every alphabet permutation on three letters is affine, so every core alignment appears exactly once for each labeled split pair. Nonempty mask intersection settles the test.

### A counterexample to strengthening the local lemma

Allowing even one size-five pair cell per section can give disjoint outside sets. Files `cross0.txt` and `cross1.txt` are 57- and 56-word distance-three examples. The first two zero-symbol sections both have size 34 and their intersections have sizes 11 and 12, respectively. In the second example the two exceptional triple supports are disjoint. They were found in a partial classification allowing one excess, using the very same core search. The partial classification is not used for a bound.

`controls.py` checks the examples directly, then holds the two sections fixed and considers the remaining four prefixes 11,12,21,22. Domain sizes are (42,45,45,32) and (47,46,46,44). A greedy cover of each domain by sets of diameter at most two gives an upper bound of one per set. Branch on inclusion or exclusion of a tail, filtering by the literal required distance. Both searches refute 100, in 6,053 and 142,657 nodes. They do not rule out changing the fixed sections.

## 2. Empty cells in large sections

This part uses the classification of small binary/ternary distance-three codes by Östergård. Write N(b,t) for the maximum size with b binary and t ternary positions at distance three. We use N(1,4)=12, N(0,5)=18, N(1,5)=33, N(2,4)=22 and the representative lists described below.

Suppose a length-six 36-code has a missing two-coordinate pattern. Fix one of those two coordinates to the corresponding symbol. Its layer L omits at least one symbol in the other coordinate, so s=|L| is at most 12. The split is exhaustive in the following two cases.

* For s=10,11,12, use L itself as the first five-letter layer. There are 74, 2, 1 representatives of the corresponding mixed types. If the larger other layer has k words then ceil((36-s)/2) <= k <= 18. Enumerate it among the tails at distance at least two from L. Search the remaining compatible pool for every layer of size 36-s-k. This gives 3,026,596 choices before the last layer and 47 completed rows.
* For s<=9, put the larger of the other two layers first, with size h>=14 because their sum is at least 27. Use the 78, 10, 3, 1, 1 representatives for h=14 through 18. The second layer size k satisfies 27-h <= k <= min(h,33-h), since two symbols form a mixed code of size at most 33. The last layer must omit some symbol in some position. Try all 15 omissions. This gives 3,582,433 choices before the last layer and 26 completed rows. The first two layers here have the same size cut as in Lyons's mixed-square calculation, but the completion being tested is a different one.

The lists in `empty.cpp` reduce to 17 types. A missing pair does occur in size 36, disproving a tempting shortcut. Direct checking shows no one of these types admits an additional sixth-coordinate-space word at distance three from every member. Hence any larger section with a missing pair is impossible by taking a 36-subset.

For each type A, the available tails for the remaining two sections of the length-seven code are its 729-13·36=261 uncovered six-letter words. Both remaining sections must have internal distance at least three and cross-distance at least two. Choose the larger one B. It must have size at least 32. No B of size 35 exists, which also excludes larger B. The exact counts of B of sizes 34, 33 and 32, summed over the 17 fixed representatives, are 0, 8 and 1,247. No possible B admits a last section of size 64-|B|. This proves Theorem 2.

Both clique routines remove r-1 greedy independent sets of the distance-at-least-three graph from a temporary copy when r further vertices are needed. Every r-clique must meet the remaining vertices. Branch on its first such vertex, retaining eligible vertices from the earlier color classes. In `extend.cpp` also split the 261 tails into three layers by a coordinate. Visit layers in decreasing chosen occupancy, breaking ties by increasing index. With m layers left and u words needed the next size t must satisfy mt>=u, t<=18, and t cannot exceed the previous size. Choosing zero need never be tried while u is positive. The opposite pool is updated after each selection. The four count columns of `extensions.log` are for 35,34,33,32 in that order, followed by the class index, size, available same-side additions, splitting radix, recursion nodes, success bit and CPU seconds.

## 3. No perfect nine in any triple projection

Fix a putative nine-word fiber at prefix 000. Its four-letter tails form a perfect code P since nine disjoint balls of size nine cover all 81 tails. It is unique up to isometry, as also follows by writing the last two coordinates as orthogonal Latin squares on the first two. Normalize to P={(a,b,a+b,a-b)} over F3.

All six adjacent fibers are empty. Each zero-symbol section therefore consists of P and one square of four fibers indexed by the two nonzero symbols on each remaining prefix coordinate. All its square tails avoid P since its prefixes are at distance two from 000. For either nonzero symbol in any prefix coordinate the corresponding section has a missing pair 00, so Theorem 2 caps it at 35. Each zero-symbol section thus has at least 30 words. The three squares each have size 21 or 22 by N(2,4). The other eight prefixes form a binary cube.

Here is the test on two squares that avoids a search for eight simultaneous cube fibers. Denote the squares by A(x,y), B(x,z), D(y,z), each index taking two values. Normalize A to be largest, using the least published class index as tie-breaker. Write a,b,d for their masses. The cube needs at least 91-2a-b words since d<=a. A and B must have disjoint tail unions at each common x.

For any square A define

    H_A(x,y) = {w : dist(w,A(x,y)) >= 2}
                 minus (A(other x,y) union A(x,other y)).

A cube tail at (x,y,z) must belong to H_A(x,y) intersect H_B(x,z), by prefix distances one and two. Call these eight sets V_u. Let c(V) be the largest size of a distance-three subset. Let f(V,W) be the largest sum for two such subsets with mutual cross-distance at least two. With R_j(w) the tails at distance at least j from w, the exact recursion for v in V is

    f(V,W) = max(f(V minus {v},W), 1+f(V intersect R_3(v),W intersect R_2(v))).
    f(empty,W) = c(W).

Compute c by the same recursion without W. For each of the three directions of the binary cube, its four parallel edges partition the vertices. Hence

    cube mass <= min over directions r of sum over r-edges uv of f(V_u,V_v).

This bound is valid independently for the two possible ways a second square meets A. It suffices to rule out every first square in at least one direction of attachment.

`squares.py` takes the two published size-22 and 23 size-21 representatives. Expand by 31,104 tail isometries and eight square symmetries, require disjointness from P and remove duplicate placements within each type. There are 20,736 placements of size 22 and 656,640 of size 21. Quotient only the first square by the 432 tail isometries preserving P and eight square symmetries, leaving 197 representatives. A swap of x,y is safe because both directions of attachment are tested.

For the first direction, 3,602,952 pairs pass the equal-x disjointness test, 117,106 pass the sum of separate c bounds, and 334 pass all three edge bounds. For the transposed direction 950 pass the edge bounds. **No first representative has survivors in both directions.** This proves Theorem 3. In `square-results.log` the columns are representative number, placement index, size, published class index, and the four counts just described.

## Integration

In the repository's `append_hierarchical_moments_projection_fourier_lattice.py`, insert the following after the loop constructing occ for k=3,2,1, before final variable or clause counts are written.

```python
from cuts import add_cuts
exception_flags = add_cuts(C, occ, weighted=True, published=True)
```

This uses the script's existing 1-based thresholds stored at zero-based indices. Setting published=False omits Theorems 2 and 3. Setting weighted=False keeps only the frequency-34 and coordinate coverage implications of Theorem 1. In the latter mode seven new exception literals with a pairwise at-most-one constraint, seven coverage clauses and 21 guarded symbol clauses suffice for the crossing rule. The other theorems use 945 occupancy-9 units and 2,835 binary implications. For the weighted version sum each relevant unary suffix t>=5,...,t>=9, truncating at five since n<=38. As a separate direct histogram bound set B3>=4832. If symmetry breaking permits, choose the exceptional coordinate as the last one. Do not do that independently of an existing coordinate normalization.

The adapter was checked on 128 synthetic threshold-table tests with a mock implementing exact unary merge semantics. I inspected the public master's interface but did not run its entire SAT pipeline. Auxiliary IDs can change. Append after earlier variable allocations if reusing proof traces, and verify the base mapping before importing any learned clause.

## Replay and sources

Use Bash, GCC with libstdc++ and unsigned 128-bit integers, and Python 3.10 or newer. No solver or package installation is needed. Keep assertions enabled. Run in the extracted directory.

```sh
bash replay.sh quick    # supplied 26-row table, crossing test and a positive control
bash replay.sh clean    # regenerate the 26 rows and repeat the crossing test
bash replay.sh nine     # regenerate the missing-pair and perfect-nine proofs
bash replay.sh all      # clean and nine
python3 controls.py     # explicit counterexamples and completion tests
python3 test_cuts.py    # mock integration checks
```

A fresh run directory contains intermediate outputs. Each row of a representative table is one code, with each word encoded as a nonnegative base-three integer, least significant digit first for the C++ coordinate loops. Reversing all coordinates in the Python canonicalizer is harmless. The two cross examples are plain length-seven strings. `uniform12.txt`, `clean34.txt`, and `empty36.txt` are the small reference catalogs. The positive control takes a 16-word subset and finds six disjoint alignments out of 47. 

* [Problem and checker description](https://lefttosolve.com/cs/p/ternarycode-a3-7-3) and [Brouwer's table](https://aeb.win.tue.nl/codes/ternary-1.html) give 99 to 111. The original table reference is Brouwer, Hämäläinen, Östergård and Sloane, IEEE Transactions on Information Theory 44 (1998), 140–161.
* [Research branch consulted](https://github.com/yaosio/open-math-agents/tree/a8372aab84c671a58d074d5e9aa9320dd6dd450c/research/cs/ternarycode-a3-7-3). In particular see the all-balanced deficit, global moment, and forced balance notes. The first theorem eliminates the premise of the R=0 endpoint work. It gives no new numerical E3 endpoint here.
* [Östergård's classification and file specification](https://users.aalto.fi/~pat/23.html), Discrete Mathematics 223 (2000), 253–262, [DOI](https://doi.org/10.1016/S0012-365X(00)00017-0), and [mixed table](https://aeb.win.tue.nl/codes/23codes.html). The included small numerical data are from the author's public opt23 directory. Files axisM, seedM, sqM correspond to 1_4_M, 0_5_M, 2_4_M. Hashes are in seeds.sha256. Theorem 1 uses none of these data. Completeness of the published inputs for the other two theorems is cited, not re-proved.
* [Cameron Lyons's computational report](https://gist.github.com/Cameron-Lyons/0be6962ada666d3ce679377fbc139214/50442eb4d4e359eced2f04950124e68533cd5eaa) reports an upper bound of 105 and related mixed-code results. I read the argument and did not replay that global claim. The restricted empty-cell search here uses a different first split and reuses the general idea of testing compatible sections.

## Next experiment and its proof obligation

For R=2, first select the six 34-symbols forced above. Each corresponding 34-code has exactly one pair cell of size five, and its overfull pair of axes is prescribed by the disjoint triples. The other cells are all 3 or 4. Any coordinate outside that pair has a uniform 12-layer. Thus the same 122 starting types suffice. Run `./paired 1 <Utypes` from a clean replay directory for a larger, slower enumeration allowing one excess among the five tail coordinates. Filter literally for minimum pair entry three and exact excess one. Canonicalize with `python3 ../canonical.py 34 1`. The partial run here stopped after counterexamples appeared.

For two sections in different triples, retain only alignments with disjoint outside masks and with the two marked pairs on disjoint supports avoiding the other fixed axis. For two in the same triple, the other fixed symbol must occur in the unique size-five cell. Align all six sections, requiring identical intersections and full distance checks. A missing alignment or empty simultaneous join would refute R=2. For survivors, the uncovered prefixes avoid six prescribed symbols, so they lie in a mixed space with six binary coordinates and one ternary coordinate, only 192 possible words before filtering. An exact clique extension there is sufficient. The examples show why discarding the entire one-excess family on a two-section heuristic alone would be unsafe.

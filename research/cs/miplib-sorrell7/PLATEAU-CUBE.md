# Independent neutral switches and exact simultaneous local improvement

The model is maximum independent set in a conflict graph. Here vertices are binary words, with an edge when both directional differences have size at most one. The incumbent has 198 words, target 199. All claims below are ordinary exact finite computations, not global upper bounds.

## General reduction

Let an incumbent consist of an independent fixed core F and one side A_i from each pair (A_i,B_i) of disjoint equally sized independent sets. Assume there is no edge between distinct blocks or between a block and F. The conflict graph inside each block is bipartite and has a perfect matching. Consequently each block contributes exactly r_i=|A_i|=|B_i| to the maximum independent set in its unmodified union. In particular all 2^t choices of sides are valid codes, but partial choices can also be used.

For any independent set X outside the entire union, retain all core vertices not adjacent to X. From each block delete the neighbors of X and compute a maximum matching in the induced bipartite graph. By Konig's theorem, the exact best extension of X inside the union has size

    |X| + |F| - |N(X) intersect F|
    + sum_i (|A_i'| + |B_i'| - matching(A_i',B_i')).

This tests all orientations and even mixed partial choices simultaneously; it does not assume a solution must be a pure orientation plus a trade. Very small blocks can instead store exact loss tables for each deletion bitmask. A largest block here has six vertices per side, so at most 4096 masks.

Define loss L(X) to be the deficit of the extension inside the union compared with the incumbent size. L is nondecreasing as X grows. An inclusion-minimal positive improvement satisfies |X|=L(X)+1 and removing any one x does not reduce L. In particular every blocked core vertex is adjacent to at least two selected outsiders; otherwise deleting its unique blocker recovers a core vertex and leaves a positive improvement. The union of the core blocker masks of X is therefore a union of masks formed by compatible pairs sharing a core blocker. These unions may be disconnected in the core because block losses can link them. This gives a complete enumeration for a bounded number of outsiders, including empty core union. Once the final core union U is fixed, candidate outsiders must have core blockers contained in U. A clique search with monotone block-loss pruning checks the exact formula; selected outsiders must attain U before a witness is accepted.

## Instance results

The independently checked 198-word MIPLIB incumbent decomposes into 180 fixed words and six independent switches of sizes 1,1,2,3,5,6. All 64 orientations occur in the exact neutral-exchange BFS using primitive trades of at most six removals. See plateau-switches-k6.json and plateau_cube.py. This is only the discovered cube, not a claim that there are no other equal-size codes.

Exact support-mask BFS for primitive neutral trades, 64 states:
3,413,968 masks, 4,195,680 clique nodes, 19.296 seconds (local measured search). No positive gain within that trade scope.

Simultaneous cube search, using the formula above:
- K=3 outsiders: 24 core masks, 693 nodes, 0.000125 s
- K=4: 446 masks, 13,069 nodes, 0.00287 s
- K=5: 3,861 masks, 136,545 nodes, 0.0335 s
- K=6: 32,809 masks, 1,311,611 nodes, 0.360 s
All completed, no positive gain. Times are search-loop wall times, exclude construction of conflict and loss tables. The 19.296 s plateau BFS and 0.360 s cube test are distinct tasks, not a direct apples-to-apples speed ratio.

## Reproduction

Run from this directory:
    g++ -O3 -std=c++17 -mpopcnt cube_core_search.cpp -o cube_core_search
    ./cube_core_search 6 500000 20000000

The last two arguments cap mask and clique-node exploration. UNKNOWN means a cap, not a negative result. Any answer-cube-core.txt must pass a separate scalar full pair check and the unmodified official checker.

## Direct connected trade search (second reduction)

Generating all support-mask unions is unnecessary. In a smallest improving outside set X, the graph on outsiders with an edge for sharing a core blocker or touching the same switch block is connected. Otherwise loss is additive over its connected components and some proper component improves. Moreover the removal of any x in X preserves the loss in each block separately. For a partially selected Y:
- If a core blocker has exactly one selected neighbor, a compatible future outsider must hit it.
- If omitting a selected x decreases the current loss of a block, some future outsider must delete an endpoint of that block not already deleted by Y minus x.
- If these obligations are all satisfied but the current set has no gain, a minimal larger gain must have a future outsider connected to the selected set.

Branch on the shortest list of eligible witnesses to an outstanding obligation. For each branch choose the first member of the eventual solution in that list, excluding earlier list members (other candidates stay). Start once per possible smallest outsider. Monotone loss and the outsider budget prune infeasible branches without constructing any global candidate-mask table. This is complete for minimal gains of size <= K, not an enumeration of all equal-size trades.

Measured same K=8 exact test, entire 64-orientation union:
- core-mask baseline: 110,810,295 nodes, 70.1053 s;
- twice-covered pivot: 2,461,288 nodes, 44.4387 s;
- indexed mask generation: same nodes, 23.1561 s;
- direct connected: 43,320 nodes, 0.475781 s;
- direct with block-loss obligations and descending single-loss root order: 21,186 nodes, 0.0884043 s.

All give no gain. These are search-loop wall times on the same machine; preprocessing excluded, runs not isolated from other experiments. Node definitions differ (clique recursion under fixed core mask vs direct recursion); the scope and answer match. Independent Python audit on 1,000 small random abstract graphs agrees exactly with brute force, including 588 positive and 412 negative cases.

Direct block-loss variant also completes K=9 in 0.215892 s, K=10 in 0.584712 s, K=11 in 1.40406 s, K=12 in 4.20508 s, K=13 in 12.7987 s. All no gain. The prior LLM4MIP result differs: their solver reported no gain removing at most 12 words from the original 198 code, which is not identical to bounded outsiders from the entire 216-word cube.

Run:
    g++ -O3 -std=c++17 -mpopcnt cube_direct_block.cpp -o cube_direct_block
    ./cube_direct_block 13 1 200000000
    python validate_minimal_trade.py

## Grow the union, not the brute-force neighborhood

For an inclusion-minimal **neutral or positive** outsider set, the same individual loss-preservation and connectivity rules hold: each proper nonempty subset has strictly negative gain, so every single removal preserves loss. A single outsider is handled directly. The neutral search instead allows |X| >= L(X) and cost <= K. Union its checked code with the existing gadget union and split into graph connected components. A component need not be bipartite; compute its exact alpha and define loss(D)=alpha(G)-alpha(G-D). Every graph independent set extends to a maximal independent set, so alpha(G-D)=max_M |M-D| over the maximal independent sets M of G. Alternatively evaluate it by memoized induced-subgraph MIS: isolated or leaf vertices can always be included in some optimum, disconnected components add, and general branching chooses include/exclude of a maximum degree vertex. Save a witness at each calculation.

The initial 216-word union grows to 225 (72 maximum codes), 227, 228, 234, 243, 244, 245, 246 through neutral moves, maintaining exact union alpha 198. At 246, two disjoint 43-vertex gadgets each have alpha 19; 160 isolated words are fixed. This is not a global bound. The 43-vertex gadget maximal-set enumeration had 63,951 sets, but the degree-one/decomposition MIS algorithm proved its alpha with just 195 memo entries. This supports larger gadgets without enumerating their maximal sets.

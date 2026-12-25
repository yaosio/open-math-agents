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

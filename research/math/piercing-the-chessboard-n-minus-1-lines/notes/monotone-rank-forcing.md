# Maximum-chain color exchange: a new global route

Ordinary theorem and exact finite diagnostics, not a complete lower bound.

Fix k ascending line traces; let U be the uncovered grid centers and p=n−2−k. The remaining p descending traces must cover U. Assign each uncovered cell any one of its descending owners. A strict increasing chain (strict increase in x and y) is rainbow, since a descending line cannot pierce two such cells. Thus if U has chain length p+1, this choice of the k ascending family cannot occur in a counterexample.

However, hoping that every k same-sign strips leave a chain of length n−k−1 is false. Example n=7, k=2, exact maximal trace masks 17415209857 and 285330798297088 (row-major bits 7*y+x) leave chain capacity only 3, not 4. The helper independently found n=8 k2 even same-type steep, raw normals (64,−36),c176 and (67,−33),c29 (half norm50), max chain4 not5. For one shallow line, a strict chain of n−2 unpierced centers follows by scanning x=0..n−3 with y=x then jumping to y=x+2 after projection crosses the lower strip threshold; this gives alternative proof that smallest counterexample has both slope signs ≥2. For k same shallow lines, nondecreasing integer offsets jump ≤2 per line (never re-enter that strip), so chain length n−2k. Not enough to settle full conjecture.

## Forced colors from longest chains

Suppose longest chain length exactly p. Define prefix rank r(u) and suffix height h(u) at each unpierced cell, by longest chains ending/starting there. Critical points satisfy r+h−1=p, i.e. belong to some p-chain. At same rank r, two critical vertices a,b must have equal colors whenever they share a prefix chain length r−1 strictly below both and a suffix chain length p−r strictly above both. Both full chains then use every one of p colors and share p−1 entries, so exchanged colors coincide. The prefix and suffix exist iff the rectangular DP prefix at coordinatewise min(a,b) reaches r−1 and DP suffix at coordinatewise max(a,b)+1 reaches p−r. Transitive closure gives forced color components. A determinant triple or thin rectangle within one component proves no p-color straight-line cover. This is global constraint propagation, not a mere chain-capacity lower bound. It is valid even if the underlying majority lines cross.

A stronger extension: any two p-chains sharing p−t vertices must use the same unordered t-color set on their differing vertices. Build bipartite possible matching edges between differing vertices (comparable pair forbidden; existing forced equalities and geometric obstructions may eliminate more). No perfect matching excludes; an edge in every perfect matching forces equality. The one-vertex exchange is t=1.

## Exact tests

source/monotone_chain_obstruction.py generates all exact ascending traces (from affine_traces.py), removes only inclusion-dominated traces (replacing each by a superset can only shrink U), and tests every unordered distinct pair (equal pair reduces to k≤1). Exact bit-parallel LCS calculates chain capacity. For surviving pairs uses independent prefix/suffix integer DP and exact integer obstruction oracle on forced components.

n | maximal ascending traces | excluded by p+1 chain | excluded by forced component | remaining
7 | 242 | 29159 | 2 | 0
8 | 410 | 83819 | 26 | 0
9 | 692 | 238948 | 138 | 0
10 | 1082 | 584107 | 714 | 0
12 | 2334 | 2716633 | 5978 | 0

n12 first bad rank counts: rank1 4548, rank2 762, rank3 490, rank4 154, rank5 24. None of the surviving pairs at n7,8,9,10,12 yielded a bad determinant triple by merely taking one common suffix (or reflected prefix) at the first rank: transitive swap components genuinely strengthen the inference. Example n12 forced rank1 component ((4,0),(0,1),(2,1),(4,1),(0,2),(0,3),(0,4)), determinant obstruction ((0,4),(0,1),(4,1)). This is not a novel finite-board lower bound (published n≤15 already); the value is a new general color interaction lemma and prospective all-n finite-state method.

## All-n symbolic direction for k=2

With p=n−4, every p-chain vertex at rank r=0..p−1 has coordinates (r+α,r+β) with both offsets α,β∈{0,...,4} nondecreasing. A p+1 chain uses 4×4 offset states α,β∈0..3 and ranks0..p. A same-sign strip forbids a single interval of rank indices per state; for two strips and 25 states there are ≤100 endpoint events, independent n. For shallow slope s<1 let K=s/(1−s), T=b/(1−s): forbidden iff |r+β+K(β−α)−T|<1/2+K. All event inequalities linear in r,K,T; steep transpose, diagonal constant-state. Thus a symbolic small-state approach is possible rather than extending finite n tests. For constant allowed-state blocks, forward upward closure and backward downward closure stabilize after one step; critical states at interior ranks constant. Sharing offset coordinate implies weak comparability of same-rank states and exchange forced equality via min/max states. Need prove valid endpoint ordering profiles imply obstruction, not merely fixed n tests. Helper exploring finite-state symbolic characterization. No complete global k=2 proof yet.

## Other new compression insight (ordinary)

For a deleted line L with normalized normal (a,b), choose extreme corners s0,s1∈{0,1}² of a unit grid block with projection difference 1, and for each smaller-board center p choose lower corner p+s0 if below strip, otherwise p+s1 (above strip). Injects n−1 board into unpierced centers of L: collision would require predecessor selecting upper and successor lower although lower projection increased1. Other traces in a single branch translate without change; if their normal annihilates s1−s0, either branch offset has same projection. A line genuinely blocking this deletion must cross L inside board: cells allocated on either side are entirely on opposite sides of actual L and M crosses their connecting chord inside board. Therefore minimal counterexample cannot have a line for which all others are unblocked. This is a necessary interaction, not proof. Fixed deletion can fail mutually even for two same-sign lines on n7: normals (3,−1), c=5/4 and (1,−4), c=−65/4, exact image determinant triples ((1,3),(2,5),(5,5)) and ((0,0),(0,3),(3,5)). source/deletion_compression_probe.py checks.

A more flexible choice: after deleting L choose ONE fixed unit-square translation s_M∈{0,1}² for each other line. For each smaller-grid center p, at least one of four block corners is outside L so some M could cover p by appropriate translation. Existence of globally consistent choices contradicts minimality; minimal counterexamples give an UNSAT four-choice CSP with interval allowed-shift subsets in each M's projection order. No general satisfiability claim.

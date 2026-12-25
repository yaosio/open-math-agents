# Weak conditional components, bridge rearrangement and low cycle rank
(Dec25, 10:56 UTC, exact ordinary proof for several broad classes.)

## Complement incidence multigraph
Partition the 14 literals into weakly connected components of the conditional guard->effect graph (ignore unconditional own-complement arcs). More generally any partition keeping every conditional edge internal suffices. Regard each Boolean variable as one undirected edge between the bins containing its two literals; loops and parallel edges retained. The variable's state points that edge toward its true literal. Disconnected incidence components are independent planning systems; distances add. For seven variables, any disconnected partition has maximum sum of M(component variable counts)<=40 using verified M6=39 and smaller bounds.

## General bridge rearrangement theorem (any number of variables)
A bridge variable e separates all other variables into two sides A and B. Its A literal is the only crossing guard on side A; its B literal is the only crossing guard on side B. Orienting e toward a side can only enable (never disable) that side's internal actions. An action orienting e toward A is guarded either unconditionally or by an A-side literal, similarly B. The chronological sequence of other moves in each side is independent of the other side, except e's orientation.

If e starts inward A and ends B, take the original first A->B flip. Execute the entire projected A-side sequence while e=A (all moves remain enabled), and the B prefix before that first flip with e=A, preserving each side's relative order. Perform that flip, enabled by the same B state as before. Execute the rest of B's sequence with e=B (all remain enabled). This deletes all extra e flips. If e starts/ends A and ever flips, use the original first A->B and last B->A. Execute A's prefix up to last return while e=A, and B's prefix up to first outward while e=A. Perform outward (original B state); execute all B moves from first outward to last return with e=B. Return (original A state at last return), execute remaining A and B suffix with e=A. All side-local move sequences and endpoints unchanged. Symmetric for B. If path ever had more crossings than 1 (different endpoints) or2 (same endpoints), this constructs a strictly shorter path. Therefore every geodesic flips a bridge at most **2 - Hamming difference of that coordinate**.

For a forest every variable is a bridge, so all distances <=2n (stronger than separate causal count n^2 bound). Alternate local causal proof: every chain remains in one bin. For bridge literal p, c_p<=sum other c in its bin + t_p (each p occurrence either has a distinct next non-p action or is its chain terminal); recurse through tree side to bound c_p<=#internal variable edges on that side+t_p. Feedback-limb caps useful even in cyclic remainder. Exact forest family count via connected bin assignments and Prüfer weighted labeled trees gives 82,623,737,612,009,472 labeled graphs at n7; independent brute n<=3 matches.

## Bridge-block diameter bound
Remove all bridges of incidence graph; remaining connected blocks contain integers r_B internal variable edges and deg_B bridges incident to them. For any selected block, orient each incident bridge toward block as favorable. If initial orientation points away, its inward flip happens at most once and final outward (if any) can be delayed with opposite subtree suffix until after all block-side actions (which only gain enabled moves). If initially toward block and an outward excursion is necessary, delay outward plus opposite-side moves between outward and return until immediately before original inward return; block-side actions in between stay enabled with favorable orientation. If initially toward block and ends away, delay final outward and opposite-side suffix. These rearrangements preserve all side move sequences and total path length, valid independently for each incident bridge. Thus during the block's projected internal actions each incident bridge creates at most one inward-event waypoint; outward flips happen just before it with no intervening block moves or after all block moves. Between consecutive inward events the crossing literals relevant to block are fixed; any other-side internal actions can be reordered with block actions, as they don't inspect internal block variables. Replace the block segment by shorter path in its frozen slice if possible while retaining endpoints; hence segment itself is shortest there. For a shortest global path, number of block internal moves <=(deg_B+1) times a bound on frozen block diameter. Different rearrangements per block are fine because they preserve move counts. Add bridge flips <=2b (or exact 2-delta):
  L <= 2b + sum_B (deg_B+1) D_B.
Any subset of allowed conditional arcs within the bins remains covered by the same partition. This is reusable separator/bridge theorem, not just a seven-bit finite enumeration.
If block is a ring (loop=one variable, parallel pair=two), every core bin has two internal literals; freezing incident bridges gives each internal effect empty, unconditional, or one guard from other core literal. Exact ring maxima r=1..6 =1,3,5,7,9,11, all 3^(2r) configurations; r7 covered by prior partial-functional theorem. Direct bridge controls: 3000 random forest/unicyclic/bicyclic tasks, 241684 reachable endpoint BFS, 988622 maximum-bridge-flip checks even across all shortest routes, all pass, plus384000 all-start forest tests. All connected unicyclic incidence topologies excluded: with r-cycle core and k=7-r limbs, <=2k+(k+1)(2r-1)<=34 for r<=6; r7 functional. 
Exact connected incidence multigraph topology generation by incremental edge addition/canonical vertex isomorphism, loops and parallel edges included: 1211 types with7 edges. Exact graph counts via connected per-bin inclusion-exclusion and labeled edge/end assignments divided by vertex+parallel+loop automorphism factors. Brute n<=3 matches, independent variable-component recurrence matches total connected graph count n<=7. Initial bridge block bound cuts634 of1211 types.

## Complete rank-two incidence theorem
Cycle rank = edges - vertices +1 for connected incidence multigraph; all rank0/1 covered above. Rank2 with no bridges, r7: exactly7 unlabelled topology types. Count all configurations with internally weak-connected bins (each actual graph has its actual weak partition); 56,381,875 graph representatives; exact all-start threshold centers, DAG/functional/independent-bit cuts, all no51. 
For a rank2 bridge-free block of r<=6 internal variables, frozen incident bridges can split bins, so use full raw graph enumeration inside its original bins (including disconnected conditional subgraphs). All types covered, exact max table r2..6 =3,7,13,17,22. Raw r6 all6 types128,302,542 graphs checked via adaptive threshold centers, max22; r4 771291 raw, r5 8207244 raw verified. For category maxima also grouped by number of unconditional core rows and strong state connectivity (logs). Use max table in bridge-block bound. This handles all rank2 incidence graphs except cases with a single rank2 core r4 or r5 and k=7-r direct leaf bridges (3 or2 respectively); exact enumeration of the 1211 graphs confirms 43 residual types of these two profiles. Cases with two ring blocks already handled by bridge bound. Remaining raw graph count huge (~1e15), so don't enumerate raw original graph subsets.

## Exact monotone leaf phase reduction (solves all 43 residual rank2 types)
Leaf's literal in singleton weak bin has no conditional guards or outgoing conditional influence. Its outward activation can be delayed to end with no effect on core; if start and end inward, any outward excursion is removable, since it cannot support any other move. All leaf variables each activate inward at most once. In r4/k3 or r5/k2, if a leaf starts inward or never activates inward, or if an inward activation is enabled unconditionally/by an already inward leaf, it can occur without a separate core-move phase. Then at most k core phases, length <= k*M_core+2k <51. Therefore candidate requires every leaf initially outward, k separate inward activations using individual core-literal triggers (choose one guard actually true along witness; remove others, preserves witness and cannot shorten). Outward resets can be delayed to end. Core rows under fixed inward activation order are their base core conditional row until the first activated flag whose guard they include, becoming unconditional forever thereafter. Hence candidate induces sequence of core graph masks, each event changing an arbitrary subset of rows in one attachment bin to unconditional; triggering literal in that bin. Empty row update may trigger anywhere. Allow any bin at each event, subsuming all attachment patterns; no brute enumeration of original huge graph families.
A 51-prefix must after removing final outward moves still have >=51-k shortest path in this fixed-order phase graph, from some core start phase0 to some final core state phase k. Any shorter phase route lifts to original graph and appends <=k outward resets, contradiction. Use exact per-configuration core diameters as prefilter (sum D+k must reach threshold), and strong suffix bound: once core graph strongly connected it remains so after unconditional additions; each remaining literal activation costs <=r plus activation, final core route <=M_core. Then exact packed BFS in (k+1)*2^r states across all core initial states. Every core graph (including split bins), every uncond update subset per bin, every surviving literal trigger combo covered. Independent direct adjacency BFS vs packed phase BFS 2000 random graph sequences/48000 starts passes.
r4 all771291 base core graphs, only316 phase graph sequences survive diameter/strong bound; 46464 trigger tests, zero abstract paths >=48. r5 all8207244 bases, only168 sequences and5888 trigger tests, zero abstract paths >=49. Hence all residual rank2 types excluded. Complete connected complement incidence cycle rank<=2 no51. A candidate must have incidence rank>=3, not just conditional dependency cycle. This is mathematical reduction + reproducible small exact maxima/BFS, not a universal unrestricted answer.

## Exact disjoint graph-family count
Count weighted weak-connected canonical local guard graphs inside bins via inclusion-exclusion. Sum over incidence topology with edge-label and sign orientation factor 7!2^7 / (vertex automorphisms * parallel-edge factorials * loop flip factors). Actual conditional weak partition unique so all different incidence topology classes disjoint as labeled graph sets. Count overlap with conditional DAG via source-set recurrence for bin with p full complementary pairs and q remaining singles. Full independent variable-component connected graph recurrence agrees with incidence sum and connected-DAG incidence sum for all n<=7. Exact broader bridge-block+rank<=2 count with D table excludes751/1211 connected incidence types. Connected rank<=2 mass123,605,801,700,865,211,762,176. Include proven conditional DAG class and disconnected graphs, subtract overlaps exactly: **4,185,248,749,516,717,248,645,567,618,032** distinct labeled graphs excluded (3.429266473887824e-10 of unrestricted uniform canonical graphs). This absolute graph count is distinct from earlier graph-goal orbit exclusion estimates. Do not add overlapping other bounds.

## General earliest-trigger bridge theorem (11:27 UTC)

In the bridge-block rearrangement above, consider a core segment before
the next inward activation of an incident bridge. Choose a guard
literal that permits that inward activation (or an unconditional
rule). Move the activation, including its own delayed external
excursion if initially inward, to the earliest moment after the
previous inward event when this chosen guard is true. The external
subtree action sequence is independent of internal block variables,
and can move with this event; the favorable inward orientation only
enables additional block moves, so all original subsequent block
actions remain legal. Earlier activating a bridge does not disable
any other core guard. This reorders, not shortens, the original
geodesic; every segment is still shortest within its frozen slice.

If the selected guard is a boundary literal or unconditional, it is
constant in the core segment, so the activation can occur immediately.
If the selected guard is an internal variable's literal, it is false
until the final core move before activation. All prior moves in the
segment therefore freeze that internal variable, yielding a planning
system on the remaining internal variable edges. Its conditional
edges are still internal to the partition obtained by deleting that
variable's edge; frozen true-literal guards become unconditional.
The phase length is at most 1 plus the diameter bound on the smaller
partition. This can be applied recursively (strictly fewer variables).

For a bridgeless core B of r edges and k incident bridges, let D(B)
bound its raw frozen diameter (conditional edges may be any subset
within its bins). Define
  P(B)=min(D(B),1+max over internal variable edges e of D(B-e)),
with P(empty)=0. Then total internal moves in the selected block
are at most D(B)+k P(B), rather than (k+1)D(B).
The global bound is 2b+sum_B[D(B)+deg_B P(B)]. This also applies to
disconnected projected partitions by summing their component bounds.
The proof uses exact geodesic rearrangement, not a heuristic. In
particular no assumption that a short arbitrary literal-activation
route can reach the final goal is needed.

Using the previous rank-two frozen diameter table and known smaller
general bounds, plus exact rank3 four-core raw max 10,15,14 in the
three completed templates, this refutes 103 additional connected
seven-variable incidence topology shapes (45 rank3,45 rank4,12 rank5,
1 rank6), beyond the previous 751. Exact disjoint labeled count of
these new shapes minus their conditional-DAG overlap:
384,926,423,071,635,735,774,393,070,448. Separately the 38 rank3
bridgeless topology proof adds 52,546,545,150,489,600 non-DAG labeled
graphs. There are now 892 of 1211 shapes excluded by these particular
structural theorems, 319 still not covered. (These are topology classes,
not percentages of uniformly sampled graphs or global goal pairs.)
The residual bridged rank3 shapes number 100, with core r5/k2 or
r6/k1. Independent 3000 random raw subgraph/slice topology tests,
158705 exact BFS endpoint distances, all passed.

The threshold for a raw bridgeless core of r5 to settle its r5/k2
bridge templates is to show D<=18; early trigger projects to rank2
r4 cap13. For r6 cores, projected phase caps are 18,20,24; respective
D targets <=30,28,24. A target above the maximum projected diameter
forces use of all internal variables, even if below the generic
L(r-1). This motivates core-restricted exact search, with raw
configurations (not just weak-connected bins) and goal-conditioned
minimal rule bounds. A high-diameter raw core witness is not itself
a seven-variable 51 example.

### Attachment-local triggers and exact core projections

The preceding max over deleted core edges can be limited to the edges
incident to the specific attachment bin of each bridge: its inward
rule's guard is an internal literal in that bin. If the bin contains
no internal literals, an activation can occur without internal moves.
This gives a bridge-specific phase cap P(B,j). Independent general
early-trigger controls and the exact projection bound permit searching
raw core graph families at thresholds below the generic L(r-1):
if threshold exceeds every edge-deleted projected bound, every core
variable must change. We can therefore use reach-minimality,
signed-symmetry and terminal occurrence-cap pruning on raw graph
configurations including disconnected conditional subgraphs within
bins. With a fixed topology, test every subset of low-count variables
against the recursive bound on the edge-deleted projected topology,
rather than just the globally sorted window counts.

All 9 rank3 core templates on five variables and all 21 on six were
investigated at the specific sufficient thresholds. Six of the nine
r5 and seventeen of the twenty-one r6 templates have now been
**exhaustively** refuted at those thresholds, raw configurations
including split bins; the remaining seven yielded smaller-core
counterexamples to their requested upper bound, not 51 witnesses.
Small templates use incidence_core_small_solver.cpp and the larger
ones use incidence_core_large_boxes.py and incidence_core_large_solver.cpp
with exact orbit, row-domain and macro proofs. The proof counts and
thresholds are in the actual logs; no cap results included as exact.
Recount (incidence_core_bound_recount.py): 176 additional topology
types beyond the initial 751, including 118 rank3 (rather than45
from earliest-trigger alone), 45 rank4,12 rank5,1 rank6. Together
with the 38 bridgeless rank3 result, 965 of the 1211 topology types
are now excluded through this structural partition. ONLY 27 of
the 145 initially residual bridged rank3 remain; their conservative
upper bounds are 59,61,65. New non-DAG labeled graph count from
these 176 types is 384926430753780862542689153648; do not double
count the earlier 103. This is a restricted classification, not
a near-complete global proof weighted by graph count.

Constructive test: 25 exact/heuristic high core guides from these
specific templates, all 35,026 possible one/two-leaf update
choices with trigger in the same actual conditional bin and resets
unconditional, all-start BFS center search, best29, no51. This
only rules out the sampled guides and prescribed lifts. Do not
repeat blindly. See incidence_core_lift.cpp and logs.

Next potential phase shortcut: every effective inward activation
must convert at least one previously conditional core row to
unconditional; an activation with no new update cannot separate
two core phases. For r5/k2 both updates are necessary (one-phase
break bound D5+P5+4<=47); for r6/k1 at least one update necessary
(D6+2<=41). Thus the final core graph has at least k distinct
unconditional rows, in the actual attachment bins. One can seek
lower raw maxima under this condition, but must preserve those
unconditional rows when minimizing graphs. Only conditional
rules are then required to have exclusive uses / be essential.
The unrestricted minimality cap cannot be used blindly for
protected unconditionals. This has not yet been checked.

Correction to the proposed final-phase shortcut: a leaf activation
with no effective row update can still require a core waypoint if the
leaf is inward in the final goal. It is not sound to require k
new unconditional rows for all k activations. The valid version is
conditional on reset leaves. A leaf that starts outward and ends
outward but activates inward must enable some subsequent core action
(otherwise its two flips can be deleted). In a reach-minimal graph,
after postponing all outward resets to the end, each such leaf's
guard must be exclusively used in some core row. An earlier inward
leaf with a guard in that row would already enable it, so reset
leaves require distinct newly-unconditional rows. With r reset
leaves among k activations, the final frozen core therefore has at
least r distinct unconditional rows, and the bridge moves total
k+r, not 2k. In any proposed conditional maximum calculation preserve
unconditional rows while minimizing; only conditional rules are
necessarily essential under that constraint. This refined conditional
bound remains a proposed next test, not a completed exclusion.

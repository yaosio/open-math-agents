# K6 all-zero-tail exception: disjoint q-dependent two-orbit pair

Ordinary exact local construction for x=(1,0^(N−1)), N≥5. This resolves the remaining all-zero-tail case in the canonical K6 binary source chart without conflicting with ordinary marker orbits, the widest insertion-square families, or the actual residual hypercube direct-star policy. It is not a global connectivity theorem: the local uniform free exits still require compatible assembly into one connected subsystem.

## 1. Local construction

Write X=(1,0^(N−1)), Y=(3,0^(N−1)), W=(2,0^(N−1)). Use the standard full-period pair swaps between X and Y's marked phases qN, q=0,...,5. Their even/odd components both attach via the compatible uniform W contacts at q=0 and q=1. Assign the ordinary pair's translated segment stars and uniform W as usual.

At phase j=2 of W, its equal tail is 0^(N−3),3,1. Instead of the previous overlapping secondary pair use

    P=(2,0^(N−3),3,1),
    Q=(4,0^(N−3),3,1).

Initialize their successors as the default incrementing register, and exchange the outgoing successors at the equal-tail marked phases **only for q=0,2,4**. The resulting pair cycle is connected: the induced map on segment tags advances translation q by one each segment and flips the orbit tag at precisely the three selected q, so after traversing all six q values the tag is reversed, and after two rounds it returns. The essential new freedom is that the reservoir is not a translated constant segment prescription derived from a single q; it follows the exact permutations and token recurrence with three q-specific switches.

Join this pair to the already connected X/Y/W component by exchanging successors of Q at phase4N and W at phase4N+2. At N=5 the exact certificate from uniform W phase zero computes Q's incoming buffer here as (1,1,1,0,1,2). W's head at this contact is4 and Q's is2, so the buffer transfer from uniform W is +e5−e3, precisely that Q buffer. The remaining buffers on the entire combined cycle are determined by the exact recurrence, without any search; the finite checker verifies they are safe and return to the initial uniform value.

At phase1 of Q the state is `(0^(N−3),3,1,5)`, with head0. Edit that head to2, reaching

    U=(2,0^(N−4),3,1,5).

The finite recurrence gives the interval-safe buffer at Q phase1 as ones−e1+e3, which transfers to uniform via +e1−e3. The U word is free: only symbol4 is missing, and 3 precedes5. Give its default orbit the constant uniform reservoir and exchange the compatible equal-tail successors, yielding a connected safe subsystem on all six F-orbits.

The standalone `k6-unique-one-qpair.py` checks this entire finite construction, starting at W with uniform buffer, calculating every next reservoir from the actual successor, and verifying all singleton and cyclic interval inequalities, the desired uniform U color and single-cycle closure. At N=5 there are only180 states. Replays N=5,6,7,8,10,30,100 all pass (up to3,600 states). The fixed switch mask is 21, found by an exact small search over the 64 possible subsets of six marked pair swaps and possible compatible W entry points, not an N-dependent search.

## 2. All-order pumping and exact stage disjointness

All six orbit templates use only one adjustable zero-run. Retain the finite N=5 skeleton and insert extra zeros in the designated final zero coordinate of each relevant long run: X/Y/W last0; P/Q the last0 before 3; and U the last0 before3. The W phase2 tail and P/Q tails align under this expansion, as do the Q phase1 tail and U (the edited head is the first zero of the run, not the pumped coordinate). All marked pair swaps and X/Y/W contacts are outside the selected pumped position. Thus all N>5 cycles are edge subdivisions of the finite N=5 cycle, inserting only ordinary register edges with unchanged reservoir. Each expanded actual histogram contains a finite base histogram plus the inserted symbols (zeros or their shifted versions, translated appropriately), preserving all lower interval bounds, and all upper bounds/singleton caps since their allowed totals increase by the inserted length. The recurrence on each ordinary edge is unchanged. This proves all-order safety from the finite base certificate.

The necessary full F-period and orbit separation facts are established by `k6-unique-one-qpair-overlap.py`, using the exact bounded-stage NFA product of the previous insertion/residual analyses. Its six marker templates are literal X,Y,W above with a variable positive zero-run (minimum N5), P/Q with at least two zeros before3, and U with at least one zero before3. It tests all translations and nontrivial twisted cuts, including same-language nontrivial cuts, so absence of collisions gives both full periods and disjointness, not just disjoint representative words. Against the ordinary canonical binary chart it excludes only the intended X/Y/W matches. It also checks against all widened insertion-square stage languages and the actual revised residual hypercube **direct-star** languages, not the superseded old direct-star policy.

Results:

    internal six-orbit tests: 426 comparisons, zero unintended collisions
    external ordinary/insertion/residual-star tests: 2916 comparisons, zero unintended collisions

Consequently this gadget can replace the earlier overlapping all-zero-tail candidates. It is consistent with the already proved broad local insertion chart and root's residual direct-star prescriptions. Its U exit is a new uniform free orbit; connecting this and the other uniform exits globally still needs an additional theorem.

## 3. Restricted architectures rejected before this repair

A six-orbit three-mark cube path with tags 000,100,110,111,011,010 and tail edits 0→3,0→5,0→1 was exhaustively rejected at N=5 in240 path nodes, with W phase0 and an odd-q marked phase required uniform. Including every cube tag except the ordinary-only001 variant was rejected in200,475 path nodes. The all-exotic 3/4/5 three-mark variants with six, seven, or eight tags also failed their finite single-cycle checks. These are limited negative results for the specified synchronized cube architectures, not a general obstruction.

The overlapping earlier two-pair candidate was also tested for coordinated absorption: for each cut j=2,3,4 at N5, take its two ordinary-overlap orbit representatives, then attempt to append their missing ordinary companions via standalone two-orbit q-dependent marked swaps, enumerating each 64-mask and all nonnegative integer initial mass-six buffers. No complete compatible pairs were found. This did not exclude a general simultaneous larger gadget, but made it preferable to avoid overlaps entirely. Finally, fixing the new P/Q pair to the same swap schedule at every translate produced no safe disjoint entry variant in the small head-choice scan. Allowing different q decisions produced the simple odd-mask construction above.

## 3. Join its uniform exit to an actual widened insertion-square H exit

The uniform free exit U does not need its own global rich tags. It can be attached in three free-star edits to an already prescribed uniform exit H of the widest insertion-square construction. This route is entirely separate from the new global H routing; it merely redirects one extra uniform seed into an existing H seed without changing any H buffer.

For N≥7 write r=N−4≥3. Starting U=(2,0^r,3,1,5), use

    R1=(1,0^r,3,1,5),
    R2=(1,0^(r−2),3,0,3,1,5),
    R3=(1,0^(r−2),3,0,1,1,5).

The three edits are first2→1 (delta−1), penultimate zero→3 (delta+3), and the old3 after the final zero→1 (delta−2). With common anchor1 their star gaps are5,2,0, respectively. All R1,R2,R3 are free: their support is {0,1,3,5}; missing2 has the initial1 before3 and missing4 has a3 before5. The exact equal-tail contacts are realized by rotating the corresponding edited positions to the head and translating both representatives by +4,+5,+5, respectively: these translations cancel the current reservoir deficit (or match the chosen anchor at the initial uniform word). The final reservoir is uniform.

Rotate R3 at its first3 (position N−5) and translate −1. The resulting word is

    H=(2,5,0,0,4,1,0^(N−6)).

This is exactly the existing widest insertion-square uniform exit for m=n=0 and T=(0,0,1,1)·0^(N−7). Every word in this T family contains the two required ones, so H is already a node of that local construction. We may join the two uniform components via the three new ordinary free-star contacts without changing any existing buffers.

N=6 has a similarly small exceptional route:

    U=(2,0,0,3,1,5) → R1small=(1,0,0,3,1,5)
      → R2small=(1,0,2,3,1,5) → R3small=(1,0,2,3,0,5).

Edit differences −1,+2,−1 give star gaps5,1,0. All words are free; the latter two lack only4 with witness3 before5. The compatible contact translations are +4,+5,0 after rotating edited positions0,2,4 to head. Cut the final R3small at index3 and translate−1 to obtain H=(2,5,4,1,0,2), the existing widest insertion exit m=1,n=0,T=(1,1).

### Exact route separation

`k6_unique_one_exit_route_overlap.py` uses bounded-stage NFA products to compare R1/R2 and the two N6 fixed intermediates against each other, ordinary chart, every widest insertion stage, residual hypercube direct-star languages, and all unique-one local orbits. It reports **2492/0** all-length overlap tests. The eventual R3/H match is intended (both uniform) and is not an extra intermediate to be allocated another color.

`k6_unique_one_exit_tag_overlap.py` independently imports the actual H routing NFA overapproximations of `agent_k6_trailing_routes.py`, `agent_k6_prefix_routes.py`, `agent_k6_internal_zero_routes.py`, `agent_k6_internal_second_zero_routes.py`, `agent_k6_binary_tail_routes.py`, `agent_k6_binary_tail_move.py`, together with the guarded P-chart/backbone languages. Its generic epsilon-NFA twisted-cut product checks all four R1/R2 stage languages against those global route families: **6912/0**, with no length cutoff. Thus these auxiliary stars do not interfere with any of those H-to-rich-tag constructions. Subsequent scratch-route intermediate words for the independent residual direct-star sources exclude giant twisted zero-runs ≥N−13 by the midpoint-split rule and subsequent marker edits/conversions (see `agent-special-cube-scratch-route.md`): R1 and R2 have zero-runs at least N−7, so are disjoint for N≥250 where those scratch routes apply. Their original direct-star seeds are already covered by the exact residual hypercube language test.

### Combined exact replays

`k6-unique-one-exit-route-verify.py` constructs the actual unique-one local core, the actual target insertion-square gadget, adds both star orbits, swaps each compatible equal-tail contact and verifies a single cycle of 18KN states, with unchanged prescribed buffers, exact recurrence and full safety. It passed N=6,7,8,9,10,30,100 (up to10,800 states). The three-edit path was discovered by a bounded small-N BFS that excluded already occupied local orbits except uniform target H exits; N6,7,8 found a path after20,27,37 dequeued vertices respectively. The all-order route above is explicit and does not depend on that search.

This removes unique-one U from the list of separate global free-exit routing problems. Once the chosen insertion H exit is connected to the global rich chart by the existing H machinery, the unique-one source joins it without any additional uniform-seed connectivity requirement.

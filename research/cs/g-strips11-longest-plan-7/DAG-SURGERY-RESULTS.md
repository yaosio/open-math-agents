# Layered shortest-path DAG surgery

All shortest paths of a near-record graph share a layered distance DAG. Retain the layers outside a modified window as domains, not a fixed word. This relaxes whole classes of paths together, without assuming the old graph remains a subset. A true candidate must survive all exact OR-guard constraints, all-different layer matching and shortcut propagation. The solver has no symmetry quotient on the prescribed layers. A negative result for a window does not rule out arbitrary instances.

For the 50-move paper witness, select one of seven bits, XOR that bit on all suffix layers (including the goal), and replace a window of w steps by w+1. Test every position for w=2,4,8,12,16. All 1,491 restricted families exhausted in a sum of internal elapsed 0.816 seconds and 12,502 search visits, without a qualifying candidate. This is not a general search runtime or an upper bound of 50.

| Source | Windows | Nodes | Capped | Internal seconds |
|--|--:|--:|--:|--:|
| dag-surgery-lift-all.log | 46 | 1088 | 0 | 0.103679 |
| dag-surgery-lift-w10.log | 40 | 4346 | 0 | 0.361452 |
| dag-surgery-lift-w12.log | 38 | 6981 | 0 | 0.537571 |
| dag-surgery-lift-w16.log | 34 | 21253 | 0 | 1.00692 |
| dag-surgery-lift-w20.log | 30 | 50613 | 0 | 3.20769 |
| dag-surgery-lift-w24.log | 26 | 162967 | 0 | 10.169 |
| dag-surgery-lift-w6.log | 44 | 1686 | 0 | 0.142496 |
| dag-surgery-lift-w8.log | 42 | 2698 | 0 | 0.22008 |
| dag-shift-paper-w12-b1.log | 39 | 931 | 0 | 0.0650498 |
| dag-shift-paper-w12-b16.log | 39 | 45 | 0 | 0.00226386 |
| dag-shift-paper-w12-b2.log | 39 | 898 | 0 | 0.0611169 |
| dag-shift-paper-w12-b32.log | 39 | 853 | 0 | 0.0604439 |
| dag-shift-paper-w12-b4.log | 39 | 44 | 0 | 0.000681403 |
| dag-shift-paper-w12-b64.log | 39 | 600 | 0 | 0.0416216 |
| dag-shift-paper-w12-b8.log | 39 | 42 | 0 | 0.00065244 |
| dag-shift-paper-w16-b1.log | 35 | 2299 | 0 | 0.156233 |
| dag-shift-paper-w16-b16.log | 35 | 44 | 0 | 0.00215549 |
| dag-shift-paper-w16-b2.log | 35 | 1494 | 0 | 0.0966486 |
| dag-shift-paper-w16-b32.log | 35 | 1303 | 0 | 0.0899912 |
| dag-shift-paper-w16-b4.log | 35 | 89 | 0 | 0.00435403 |
| dag-shift-paper-w16-b64.log | 35 | 793 | 0 | 0.0535885 |
| dag-shift-paper-w16-b8.log | 35 | 38 | 0 | 0.000614833 |
| dag-shift-paper-w2-b1.log | 49 | 134 | 0 | 0.0071426 |
| dag-shift-paper-w2-b16.log | 49 | 51 | 0 | 0.00215436 |
| dag-shift-paper-w2-b2.log | 49 | 164 | 0 | 0.00979511 |
| dag-shift-paper-w2-b32.log | 49 | 63 | 0 | 0.00268072 |
| dag-shift-paper-w2-b4.log | 49 | 54 | 0 | 0.00072654 |
| dag-shift-paper-w2-b64.log | 49 | 64 | 0 | 0.00252418 |
| dag-shift-paper-w2-b8.log | 49 | 52 | 0 | 0.000641753 |
| dag-shift-paper-w4-b1.log | 47 | 209 | 0 | 0.0137986 |
| dag-shift-paper-w4-b16.log | 47 | 51 | 0 | 0.00170957 |
| dag-shift-paper-w4-b2.log | 47 | 280 | 0 | 0.018246 |
| dag-shift-paper-w4-b32.log | 47 | 118 | 0 | 0.0074326 |
| dag-shift-paper-w4-b4.log | 47 | 52 | 0 | 0.000623466 |
| dag-shift-paper-w4-b64.log | 47 | 84 | 0 | 0.00490723 |
| dag-shift-paper-w4-b8.log | 47 | 50 | 0 | 0.00192892 |
| dag-shift-paper-w8-b1.log | 43 | 445 | 0 | 0.032261 |
| dag-shift-paper-w8-b16.log | 43 | 48 | 0 | 0.00235978 |
| dag-shift-paper-w8-b2.log | 43 | 504 | 0 | 0.0352111 |
| dag-shift-paper-w8-b32.log | 43 | 216 | 0 | 0.0159822 |
| dag-shift-paper-w8-b4.log | 43 | 48 | 0 | 0.000713261 |
| dag-shift-paper-w8-b64.log | 43 | 296 | 0 | 0.0186258 |
| dag-shift-paper-w8-b8.log | 43 | 46 | 0 | 0.000647442 |

Reproduce: compile dag_window_shift.cpp with g++ -O3 -std=c++17; run ./dag_window_shift paper-base.rules WIDTH 0 51 100000 BIT where BIT runs over 1,2,4,8,16,32,64. For lift-edge39-49.rules, use BIT=0 and insert two steps instead.

## Generalized anchor branching
The same idea extends beyond near-record seeds. Any geodesic of length L has a vertex at time t; its prefix and suffix are shortest paths of lengths t and L-t. For fixed start 0 and goal g, coordinate permutations preserving g classify a midpoint u by the pair (popcount(u & g), popcount(u & ~g)). Thus only orbit representatives of the correct parity are needed for an unrestricted search. Fixing u adds necessary distance constraints dist(0,u)=t and dist(u,g)=L-t to dist(0,g)=L. For each of these three pairs, a guaranteed shortcut refutes the branch, and a potential shortcut must lose an edge. The edge deletion algorithm can choose the short path having the fewest optional edges across all three pairs. Symmetry is restricted to permutations preserving u and g. The two-optional-edge variant additionally looks for shortcuts with just two optional edges between any anchor pair.

This is a genuinely exhaustive partition of the exact-length problem when all midpoint orbits are processed; a restricted case alone is not a global result. The first anchored solver passed 48 independent exhaustive-subset controls (n=2,3,4; all goals and anchor states). Pilot 7-variable searches are in progress; no speed claim yet. Checkpoints must be tied to the exact anchor and time; use a different file for each.

## Endpoint-pair partition (at most five cases per rank/goal weight)
The first and last flipped coordinates of any geodesic can be normalized under permutations preserving the goal. Reversing every non-noop transition is also a legal unary-guard task: when a guard uses the effect coordinate, it must be the old value and is flipped together with the effect; all other guards remain unchanged. XOR with the old goal then returns the start to zero and the goal to its old value. This reverses shortest paths and swaps the first/last flip. Consequently, the pair has at most five types: same coordinate inside goal, same outside, distinct inside, distinct outside, or one of each. The exact search can force the first/last transitions as OR clauses and add the six directed anchor-length constraints among start, first state, penultimate state and goal. Restrict symmetries to permutations preserving both endpoint flips. The solver passed 48 exhaustive small-template controls and reverse/XOR equivalence passed 720 random-task controls. This is a complete partition of exact-length witnesses (some types absent for small goal weights), not yet a speed result. See edge_delete_endpairs.cpp and endpoint_pair_orbits.py.

Calibration: for six variables, target distance40 and goal all-ones, there are only two endpair classes (same/distinct). Both exhausted: 8,880 and 28,986 visits, internal 0.227 and 0.818 seconds. The earlier unpartitioned solver finished that goal much faster (~0.193s in a prior run), so this extra structure does not yet deliver net speed savings on that control.

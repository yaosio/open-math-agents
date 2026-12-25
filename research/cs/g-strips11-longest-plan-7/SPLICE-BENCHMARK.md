# Global relative relabeling of shortest-path DAGs

A candidate geodesic has a prefix from one near-record shortest-path layered DAG, a relabeled/XOR-translated suffix from another, and an unrestricted replacement window. Prefix and suffix domains are relaxed, not assumed to be paths of the old action graph. Offset is target length minus suffix seed length. The XOR translation has the parity needed to make the final goal parity equal target length. A necessary Hamming bridge test, repeated-singleton rejection, and forbidden direct chords between fixed states prefilter each family. Required adjacent fixed-state edges become OR clauses, then exact edge deletion solves the remaining restricted family. There is no arbitrary symmetry quotient on prescribed masks. Positive output is a real BFS witness; no global negative result follows from local splice exclusions. Families can overlap. Unresolved caps are never counted as proven exclusions.

Double splices retain three pieces: an original prefix, a middle piece transformed by a coordinate transposition, and an independently translated/relabelled suffix. Two arbitrary windows connect the pieces; the first has unchanged length and the second adds one move. Fixed states and chord tests apply across all three pieces.

| Run | Families | Fixed-state cuts | Hamming cuts | Search nodes | Capped | Internal seconds |
|---|---:|---:|---:|---:|---:|---:|
| dag-splice-control-w12.log | 273 | 124 | 0 | 3202 | 0 | 0.281149 |
| dag-splice-control-w16.log | 245 | 96 | 0 | 5877 | 0 | 0.457898 |
| dag-splice-control-w2.log | 343 | 211 | 0 | 313 | 0 | 0.0365495 |
| dag-splice-control-w4.log | 329 | 192 | 0 | 593 | 0 | 0.041515 |
| dag-splice-control-w8.log | 301 | 158 | 0 | 1373 | 0 | 0.112883 |
| dag-splice-paper-swaps-w12.log | 5733 | 3111 | 0 | 42103 | 0 | 3.01489 |
| dag-splice-paper-swaps-w16.log | 5145 | 2460 | 0 | 75055 | 0 | 6.02665 |
| dag-splice-paper-swaps-w2.log | 7203 | 4778 | 356 | 3243 | 0 | 0.204053 |
| dag-splice-paper-swaps-w4.log | 6909 | 4569 | 4 | 6276 | 0 | 0.467766 |
| dag-splice-paper-swaps-w8.log | 6321 | 3795 | 0 | 15375 | 0 | 1.341 |
| dag-splice-cross-lift-paper-w12.log | 36036 | 18420 | 0 | 52741 | 0 | 3.71178 |
| dag-splice-cross-lift-paper-w2.log | 45276 | 25648 | 8296 | 13159 | 0 | 0.584744 |
| dag-splice-cross-lift-paper-w4.log | 43428 | 28548 | 137 | 20334 | 0 | 1.11691 |
| dag-splice-cross-lift-paper-w8.log | 39732 | 23393 | 0 | 28453 | 0 | 1.84104 |
| dag-splice-cross-paper-lift-allperm-w0.log | 252000 | 99708 | 97320 | 74426 | 0 | 4.29968 |
| dag-splice-cross-paper-lift-allperm-w2.log | 241920 | 139125 | 7584 | 322881 | 0 | 26.0354 |
| dag-splice-cross-paper-lift-allperm-w4.log | 231840 | 130745 | 0 | 521304 | 0 | 41.4575 |
| dag-splice-cross-paper-lift-w12.log | 18392 | 10533 | 0 | 100703 | 0 | 7.90669 |
| dag-splice-cross-paper-lift-w2.log | 23232 | 15415 | 1291 | 12421 | 0 | 0.69634 |
| dag-splice-cross-paper-lift-w4.log | 22264 | 15235 | 0 | 25352 | 0 | 1.91352 |
| dag-splice-cross-paper-lift-w8.log | 20328 | 12893 | 0 | 39508 | 0 | 2.96145 |
| dag-splice-paper-allperm-w2.log | 1728720 | 1082955 | 273592 | 537778 | 0 | 28.613 |
| dag-splice-paper-allperm-w4.log | 1658160 | 1160458 | 6624 | 1288243 | 0 | 93.9248 |
| dag-double-paper-w1.log | 172872 | 90468 | 54095 | 37319 | 0 | 2.01456 |
| dag-double-paper-w2.log | 158907 | 96357 | 27397 | 53100 | 0 | 2.9746 |
| dag-double-paper-w4.log | 132741 | 85767 | 945 | 141712 | 0 | 10.0909 |

Reproduce with `g++ -O3 -std=c++17 dag_splice.cpp -o dag_splice`. Arguments: prefix rules, suffix rules, width, permutation mode (0 identity,1 identity+transpositions,2 all permutations), XOR mode (0 least-weight parity mask,1 up to 2+parity bits), per-family node cap, optional begin/end permutation indices. For paper all-permutation width2: `./dag_splice paper-base.rules paper-base.rules 2 2 0 2000`. Double: `./dag_double_splice paper-base.rules WIDTH1 WIDTH2 SUFFIX_MODE CAP` (suffix mode0 identity,1 identity+transpositions). Large logs contain per-permutation cumulative counts; all completed runs summarized here.

## Larger completed runs
Across the three all-permutation paper windows (widths2,4,8), three double-splice suffix-swap runs (widths1,2,4), and three cross-source all-permutation runs (widths0,2,4), **15,849,120 overlapping restricted families**, **8,962,260 search visits**, and **zero unresolved** were recorded in 570.261 aggregate internal seconds. The double-splice count includes 3,803,184 + 3,495,954 + 2,920,302; paper single splices 1,728,720 + 1,658,160 + 1,517,040; cross-source 252,000 + 241,920 + 231,840. No distance51 candidate. These are not distinct tasks or global coverage.

General chunk splicing: choose independent relative transposition/XOR transformations for 3–5 fixed-length pieces, with short gaps and one extra step. Recursively combine pieces using Hamming bridges and mandatory singleton direct-chord guard masks. Three-piece run tested 743,425 partial combinations, 66,477 full families, 66,777 visits, all full families excluded in 1.065s. Four and five pieces reached a 20M partial-combination cap, UNKNOWN globally (1,346,557 and 6,068,965 full families exhausted, respectively, no per-family caps). No qualifying answer. See dag_chunk_splice.cpp.

Partial anchor propagation: for each fixed anchor state a at time t, compute guaranteed distances from/to it. Take H(u)=min_a(t_a+d(a,u)) and J(v)=min_b(d(v,b)-t_b), excluding unreachable terms. Whenever H(u)+1+J(v)<0, the arc u→v would shortcut two anchors, so all its enablers are forbidden. A fixed anchor with H(a)<t_a or J(a)<−t_a is inconsistent. Iterate required clauses/deletions; check adjacent-anchor available distances for feasibility. This works for partial prefixes with no goal specified. Three-chunk run: 732,161 partial attempts, 54,177 complete families, zero unresolved, 0.844s vs prior743,425 attempts/66,477 families/1.065s; 2,450 guard deletions, 8 partial contradictions. Four-chunk capped20M attempts, 930,923 full families exact, no51, 11.752s; still UNKNOWN globally. The broad-order variant prioritizes low XOR weight across distinct transpositions to avoid spending the entire cap on similar first-chunk translations.

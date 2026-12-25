# Reproduction of the six-variable optimum 39 (ordinary exact computation)
Date 2026-12-25 UTC. This is a calibration of the search designed for the
seven-variable LTS problem, not a new mathematical value (39 was published
by Edelkamp et al., arXiv:2602.08708, SAT Encodings section). Not a
Lean proof or LTS accepted result.

## Positive half
Independent Python BFS on an 18-rule six-variable graph with goal7
(`edge39.rules`) returns distance39. The original edge-deletion solver's
19-rule graph was likewise verified. Finding a witness from full rule
space, window variant, ~0.061 s CPU.

## Negative half
If any plan on six variables has distance >=40, its length-40 prefix is
a shortest path of exactly40, with even Hamming distance from its start.
Complement coordinates to normalize start0 and permute variables to
canonical goal weights2,4,6 (goals3,15,63). Goal weight0 is start itself:
distance0. Thus exhaustive exclusion of exact40 for these three goals
establishes no >=40 anywhere. Known n5 optimum29 ensures all six
coordinates are used by any length40 path; this is the only previous
nontrivial result needed by the allused option. All other cuts follow
from the documented mathematical lemmas and exact integer operations.

| Goal | Method | Candidate recursion nodes | Elapsed algorithm seconds |
|---|---|---:|---:|
| 3 | checkpoint batch1, then combined variant resumed all59 saved disjoint states | 100,000,000 + 6,550,524 | 969.268 + 202.537 |
| 15 | waypoint full exact | 21,207,858 | 197.318 |
| 63 | waypoint full exact | 16,749 | 0.193 |
| total | no unresolved frontier | 127,775,131 | 1369.316 |

Guarded wall sum 970.0267 +203.1564 +198.1219 +1.0026=1372.3076s
(22m52s). Earlier window attempt at goal3 ran600.36s and was capped
unknown, not part of successful proof (including it ~32m53s).
Published paper reports about two weeks single core for finding and
proving six-variable optimum; our successful summed elapsed ~23min,
with CPU differences and shared workload, approximate 880x elapsed
difference (about 613x including abandoned 10min attempt). Not a
standardized hardware-controlled speed record, nor a claim that only
the positive half matches the published computation.

## Replay
Sources are ordinary C++17 and Python, no external solver needed for
the negative benchmark. For an exact fresh recreation:

```sh
g++ -O3 -std=c++17 edge_delete_checkpoint.cpp -o edge_delete_checkpoint
g++ -O3 -std=c++17 edge_delete_combined.cpp -o edge_delete_combined
g++ -O3 -std=c++17 edge_delete_waypoint.cpp -o edge_delete_waypoint
./edge_delete_checkpoint 6 40 full 3 100000000 1 reproduced-g3.ckpt
./edge_delete_combined 6 40 full 3 100000000 1 reproduced-g3.ckpt
./edge_delete_waypoint 6 40 full 15 100000000 1
./edge_delete_waypoint 6 40 full 63 100000000 1
```

All final runs must report EXHAUSTED, not UNKNOWN. Frontier left by
first run contains59 states; if an intermediate batch reaches cap,
resume until empty. The completed original checkpoint is the one-line
header `6 40 3 1 0`. Checkpoint branching does not discard unexplored
partitions: for each pending subtree, retain its representative; sibling
partitions require prior path edges/orbits, with omitted orbit siblings
mapped to retained representative via automorphism. Combined pruning
restricts to inclusion-minimal path support, which still covers any
existence of exact40. Details EDGE-DELETION.md, DELETION-EXTENSIONS.md.

Logs:
- `edge-delete-n6-upper40-g3-checkpoint.log` batch1, UNKNOWN + saved59.
- `edge-n6-40-g3-batch1.ckpt` exact saved frontier.
- `edge-delete-n6-upper40-g3-batch2.log` resumes59, EXHAUSTED.
- `edge-n6-40-g3.ckpt` empty final frontier.
- `edge-delete-n6-upper40-g15.log` EXHAUSTED.
- `edge-delete-n6-upper40-g63.log` EXHAUSTED.
- `edge-delete-windows-n6.log` independently verified positive.
See 120 small exhaustive control tests and 30 checkpoint controls in
repository. Hardware model AMD EPYC 9V74 80-Core Processor, 9 available
logical CPUs; each search single-threaded, shared concurrent tasks.

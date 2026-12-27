# Smaller sorting network for 17 inputs
**Goal:** a fixed 17-wire compare/exchange network using at most 70 comparators. Current published record: 71. This project is not solved yet.
- [Left to Solve brief](https://lefttosolve.com/cs/p/sortnet-size-17)
- [Primary network table / controls (Dobbelaere)](https://bertdobbelaere.github.io/sorting_networks_extended.html)
- [Official checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs/networks.py) and [record](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs/records/sortnet-size-17.json)

## Folder guide
- `data/baselines/`: published 71-, 72-, and 73-comparator controls, with exact source attribution.
- `source/`: standalone C++17 exact search and independent replay programs.
- `experiments/`: measured results and scoped search logs.
- `notes/`: mathematical ideas, literature and progress checkpoints.
- `certificates/`: reserved for independently verified improved networks, if found. A failed search is **not** a bound on all sorting networks.

## First results
The exact 71-comparator control sorts all 131,072 binary inputs. By the zero-one principle this verifies sorting on arbitrary totally ordered inputs. Our local window search (2–4 original comparators replaced by one fewer) independently reproduces an exact exclusion of all 207 contiguous windows. This is a restricted neighborhood only. The optimized mask method takes 3.2 s compared with 63.5 s summed window search time on identical cases (precomputation not included), about 20x faster.

Every one-gate deletion followed by one arbitrary replacement (71×70×136=675,920 possibilities) was exhausted in 3.0 s, and independently audited using raw input witnesses and direct suffix simulation in 4.2 s. None is a sorter. Deletion plus two arbitrary replacements was searched with exact counterexample-guided gate masks: 71×C(70,2)×136² = 3,171,416,640 possible comparator combinations (some duplicate smaller edit paths); only 11,189 full checks, 13.47 s summed search time across all deletions, no caps, no 70-comparator network. This is an exact search algorithm with its internal full-network checks, not an unrestricted lower bound. An additional independent audit of the two-edit neighborhood is pending.

The larger-window CEGIS experiment for length 5–6 closed 109 windows and hit the search cap on 24; no claim for capped windows. The new edit-DP approach uses exact bitset preimages of suffix-acceptance states, plus incrementally strengthened witnesses, to attack larger noncontiguous edits rather than blindly enumerate all edits.

## Reproduction
Build from this directory (C++17, no external dependency):
```sh
g++ -O3 -std=c++17 source/window_repair_masks.cpp -o /tmp/sort-window
/tmp/sort-window data/baselines/seed17-71-12.txt 2 4 20000
g++ -O3 -std=c++17 source/deletion_one_repair.cpp -o /tmp/sort-del1
/tmp/sort-del1 data/baselines/seed17-71-12.txt
g++ -O3 -std=c++17 source/verify_deletion_one_repair.cpp -o /tmp/sort-del1-audit
/tmp/sort-del1-audit data/baselines/seed17-71-12.txt
g++ -O3 -std=c++17 source/deletion_two_repair.cpp -o /tmp/sort-del2
/tmp/sort-del2 data/baselines/seed17-71-12.txt 71 90
```
The search algorithms save a potential success in certificates/ only after exact verification. No valid improvement is claimed yet.

## Two-failure candidate (not a solution)
The exact weighted single-neighborhood descent (seed 17, deletion index 11 of the published 71-gate control) found a 70-comparator candidate with exactly two failing inputs at iteration 12 after 1.28 seconds. Independent scalar replay confirmed 131,070/131,072 inputs sorted: candidate and replay in `experiments/near-best-2-seed17*`. Exact two-replacement search from this candidate rules out all 44,667,840 distinct-position two-gate combinations (including original gates), in 0.347 seconds; allowing one failed input also found no candidate after 0.977 seconds. All 666,400 single deletion/reinsertion combinations were scored in 5.85 seconds; none improves two errors. These are scoped exclusions, not global impossibility.

Other scoped experiments: canonical commutation plateau (16 representatives, exhausted in threshold-two and threshold-three searches), two-edit enumeration of 358 neutral pairs reduced to 25 canonical networks, and prefix permutation search of 13,077 eligible changes in 0.364 s. None improves the two-error candidate. See `notes/METHODS.md` and `experiments/` for scope and replay.

Alternative seed family: `source/project_larger_networks.py` projects the six published 18–20 input networks stored in `data/baselines/larger-networks-18-20.json`. Eight distinct 72-gate seeds result (inside `data/projected/`). `source/projected_double_delete.cpp` verifies each and exhausts their 20,448 double deletions in 17.33 s, best 61 failures. No improvement over our two-error seed.

**Wrap-up, Dec 27:** best independently verified 70-gate near-sorter has two failures. No solution or overall impossibility established. LTS note #3260336 recorded these exact local exclusions and the archive, then the lease was successfully released. See `notes/lts-wrapup.txt`. Simple full 8+9 merge costs 19+25+29=73 (Tomar 2026, Lead-Pattern Potentials and Exact Values of Merging Networks, https://www.alphaxiv.org/abs/2612.lead-pattern-potentials-merging-networks).

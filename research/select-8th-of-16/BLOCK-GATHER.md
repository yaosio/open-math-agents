# Locality-aware Lean certificate gathering (24 Dec 2026)
A new kernel-verified gather refactors the representation of the *same* chronological claim table and the same 32,761 actual grouped checks. In each batch the parent and target run records are already sorted by global claim ID, so a group with IDs in one 256-record table block can bind that block once rather than repeatedly walk the immutable global binary tree. This is a definitional optimization, not a new mathematical assumption. The fallback exact accessor ensures the gather-equivalence theorem is valid even for an incorrect proposed block label.

`BlockLocalGather.lean`: `RunTable.packFromBlock_eq`, `BlockRunTree.packFast_eq`, and `GlobalAutoBatch.proofBlock` all check using the existing soundness chain. `emit_block_gather_pilot.py` preserves the lane sequence and changes only run-tree bracketing; the real batch proof is rechecked by the kernel. Representative measurements, not a full proof:

| actual 8192-lane pair | previous shared rectangles CPU | block local gather CPU |
|---|---:|---:|
| direct coverage, 16,377 groups | 27.058 s | 20.927 s |
| twin-needed, 16,384 groups | 37.427 s | 27.804 s |

The corresponding 137 direct and 83 twin batch main-check estimate is 2,587 s (43.1 min) versus 3,407 s (56.8 min), excluding other phases. Peak memory 2.83 / 4.36 GiB in the two new pilots. No full Lean check; under-30-minute requirement not met. Candidate v6 is unchanged and still not fully checked. Additional explicit span grouping, literal run trees, strict delta and fused run summaries did not improve these real pilots; do not adopt them without new evidence. Individual gather-only benchmark durations are not additive to full checker time because reduction and overhead differ.

Reproduce from the already backed-up shared rectangle pilots: `python emit_block_gather_pilot.py`; compile `BlockLocalGather.lean`; `python measure_lean.py BlockGatherPilot0 ./runlean-6000.sh` and same for 1.

## Larger sample (20:42 UTC)
A deliberately stratified 12-direct and 8-twin sample initially hit the local 6 GB memory cap under default asynchronous elaboration. Setting Elab.async false is ordinary synchronous processing (no change to theorem or checking rules). Twelve stratified direct batches then completed 151.571 CPU seconds / 151.733 wall, peak 3,773,376 KiB, demonstrating a way to avoid accumulating interpreter memory. The earlier 43-minute estimate is provisional; this wider sample's direct rate is slower. Combining all twelve checks into one Boolean theorem was killed with peak 7,540,544 KiB; reject. Twin synchronous sample in progress. Actual full candidate remains unverified and no full check was attempted. Compact twin-only lane arithmetic (unproved algorithmic optimization tested on real twin samples) was slower 29.589 CPU vs 27.804; reject. Likewise size-cached gather and parallel async separation did not improve the two representative pilots.

20:44 UTC: synchronous eight-twin stratified sample completed 113.863 CPU /114.248 wall, peak4,178,052 KiB. Combined wider estimate 137*151.571/12 + 83*113.863/8 = 2912 s (~48.5 min) before other checks. This replaces the provisional 43 min estimate. Both larger samples passed the actual local proof batches, under the 6 GB cap. No full check; still above 1800 seconds.

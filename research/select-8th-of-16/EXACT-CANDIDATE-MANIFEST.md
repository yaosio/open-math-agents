# Complete candidate source (not yet kernel-verified)

2026-12-24 17:42 UTC. The exact, independently replayed ordinary graph
has 145,270 inference nodes, 2,706 used analytic bases, and the target
lower bound of 29 comparisons. The candidate Lean source now covers
all 147,976 actual claim IDs: 127,488 zero-charge grouped parents
(1,797,527 comparison groups) in 1,769 checked-batch *definitions*, and
20,488 other claims in 2,138 fallback/base/projection/opening batch
definitions. Native manifest checks verify the ID sets are disjoint
and cover exactly 0 through 147,975. This is not a substitute for
checking the Lean claims or global coverage theorem.

The flattened single-file research candidate is **97,684,862 bytes**
(93.16 MiB), under the 100 MiB GitHub single-file limit. It uses the
internal exact copy of the pending formal statement; the official
reviewed statement must be used before submission. The Lean proof
candidate is NOT certified end-to-end, and is not currently submission
ready. Two actual first batches against the exact global table have
passed with only permitted axioms; full validation is in progress.

## Reconstruct without relying on cloud workspace

From the repository's preserved ordinary weighted graph archive,
reconstruct and independently replay the exact-cover graph (see
REPRODUCE.md and compress_exact_group_cover.py). Then:

1. python topological_relabel_graph.py root-exact-cover.json.gz root-topological-exact-cover.json.gz
2. python verify_grouped_graph.py root-topological-exact-cover.json.gz
3. python emit_global_claim_table.py root-topological-exact-cover.json.gz GlobalExactClaims global-exact-index.json
4. python emit_full_zero_batches.py 10 0 root-topological-exact-cover.json.gz global-exact-index.json Exact
5. python emit_full_other_batches.py
6. python assemble_global_exact.py
7. python flatten_checked_modules.py ExactCompleteCandidate.lean ExactGlobalRoot

The precise file hashes are in exact-candidate.sha256. Generated source
is intentionally not described as a checked result. Use the pinned Lean
4.33.1 environment; verify the exact official statement, axioms and
complete runtime. For restartable local checking, compile GlobalExactClaims
once, then use split_full_batches.py and run_exact_batch_chunks.py, with
disjoint ranges and reasonable memory limits. The final GlobalProofTree
soundness theorem discharges earlier dependencies by one global induction
only after every batch and the cover are checked.

## Slim candidate v2 (2026-12-24 17:54 UTC)

68173286 bytes; SHA256 b80db2f49a67d7615beb26bdb326e7db80329ede77598a4d9a1760bf4a24178c. LTS code lint passed in 105.297 seconds, zero errors. The kernel proof is not yet fully checked. After reconstructing v1 source above:
- python slim_zero_batches.py ExactZeroBatches.lean ExactSlimZeroBatches.lean
- python emit_full_other_batches.py --compact-mixed
- python assemble_global_exact.py --slim
- python flatten_checked_modules.py ExactSlimCompleteCandidate.lean ExactSlimGlobalRoot
- python lts-lint-current.py --code ExactSlimCompleteCandidate.lean

## V4 charged-bulk candidate
64645372 bytes; SHA256 c16a9892231f0662f3cad152d0a55882107f833288e33b93d7fb57be9c6a50da. Actual pilot verified, whole proof not yet checked. Starting from exact graph and global claims:
- python probe_direct_auto_coverage.py; python probe_charged_natural.py
- python emit_partitioned_zero_batches.py 10 0 root-topological-exact-cover.json.gz global-exact-index.json DirectOnly direct
- Set N to number of DirectOnlyZeroBatches.json batches (1103); python emit_partitioned_zero_batches.py 10 0 root-topological-exact-cover.json.gz global-exact-index.json TwinNeeded twin 1103
- Concatenate direct and twin sources (omit second header), concatenate manifests (preserve counts/IDs), call result PartitionedZeroBatches.lean/json; python slim_zero_batches.py PartitionedZeroBatches.lean PartitionedSlimZeroBatches.lean; change import to DirectAutoCoverage and check/proof to checkDirect/proofDirect.
- python emit_partitioned_zero_batches.py 10 0 root-topological-exact-cover.json.gz global-exact-index.json ChargedFull charged 1770
- python slim_zero_batches.py ChargedFullZeroBatches.lean ChargedFullSlimBatches.lean; change import to GlobalChargedFast and check/proof to checkChargedFast/proofChargedFast.
- python emit_full_other_batches.py --compact-mixed --charged-bulk
- python assemble_global_exact.py --charged
- python flatten_checked_modules.py ExactChargedCompleteCandidate.lean ExactChargedGlobalRoot
- python lts-lint-current.py --code ExactChargedCompleteCandidate.lean

## V5 direct-projection bulk
62047406 bytes; SHA256 768bc6ad555e9ded19dcaadd9b2d63207f64931029010004b5195af396dd990d. LTS code lint passed 105.548 s. Starting from v4 files:
- python emit_projection_batches.py 10 0 root-topological-exact-cover.json.gz global-exact-index.json ProjectFull unused 1841
- python slim_zero_batches.py ProjectFullZeroBatches.lean ProjectFullSlimBatches.lean --projection
- python emit_full_other_batches.py --compact-mixed --charged-bulk --project-bulk
- python assemble_global_exact.py --project
- python flatten_checked_modules.py ExactProjectCompleteCandidate.lean ExactProjectGlobalRoot
- python lts-lint-current.py --code ExactProjectCompleteCandidate.lean

## V6 clustered wide candidate
54,733,211 bytes; SHA256 fff3db029126520969f60bf772d9e1b9a92f3bb95258248d123b75860d1b6db8; whole-file LTS code lint passed84.292s. Reconstruct the v5 candidate and then:
- python greedy_target_clustering_width.py 8192
- python emit_clustered_batches.py 13 0 root-topological-exact-cover.json.gz global-exact-index.json ClusterWideDirect target-greedy-filled-8192-batches-0.json 0
- python emit_clustered_batches.py 13 0 root-topological-exact-cover.json.gz global-exact-index.json ClusterWideTwin target-greedy-filled-8192-batches-1.json 137
- Combine source files and manifests in order as ClusterWideZeroBatches.lean/json, omitting the repeated second imports; preserve group names.
- python slim_zero_batches.py ClusterWideZeroBatches.lean ClusterWideSlimBatches.lean; change import to DirectAutoCoverage and check/proof to checkDirect/proofDirect.
- python assemble_global_exact.py --wide
- python flatten_checked_modules.py ExactWideCompleteCandidate.lean ExactWideGlobalRoot
- python lts-lint-current.py --code ExactWideCompleteCandidate.lean

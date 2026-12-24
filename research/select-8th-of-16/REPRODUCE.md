# Reproduction
1. Use the pinned upstream Cremer repository recorded in SOURCES.md, under upstream-cremer. It supplies the CC BY 4.0 published exact groundtruth data and independently checked 29-comparison certificate (not our newly proved results).
2. Build SQLite oracle: `python disk_oracle.py upstream-cremer/data/groundtruth_table.tsv.xz corpus.sqlite` and run `python test_disk_oracle.py`.
3. `python symmetric_openings.py N 15` for N=8,...,16 (each opening sequence re-audited by exact isomorphism). `python make_sym_binary.py`, `python make_oracle_binary.py` create compact native lookup files from these sources. Generated databases are deliberately not committed; source and reproduction scripts are kept.
4. `g++ -O3 -std=c++20 -Wall -Wextra fast_search.cpp -o fast_search`; `./fast_search verify`, `./fast_search runner 0 1 4 1`, `./fast_search chain 2 1 4 1`, `./fast_search root 9 1 4 1`. Args are mode, horizon, use projection, max removed keys, use symmetry. Outputs "rejected 0" or "survive" mean only unknown, not a 28-comparison algorithm. C++ uses externally sourced exact values, and exact graph isomorphism resolves all hash collisions. No large raw search or external proof claimed.
5. `python rank2.py`, `python fast_projection.py`, `python weighted_benchmark.py`, `python weighted_guard.py 2`; weighted lines "survive" are unknown. 
6. `python certificate_audit.py upstream-cremer/certificates/V8_16_le29/select_8th_of_16_29cmp.rs certificate-audit.json`; documented contracts obtained from verifier's checked preconditions, not assumed comments.
7. Lean 4.33.1, Mathlib pinned setup: compile ProjectionWitness.lean to local .olean, then ProjectionExtension.lean to .olean, then WeightedProjection.lean. `runlean.sh` shows the local Lean wrapper; adjust paths on other systems. No native_decide, sorry or custom axioms. Verification logs included.
8. `python runnerup_short_certificate.py`; verify only the ten comparison sequence, permutations and one cut. `python gen_runnerup_lean.py`; compile SymmetricOpening.lean to .olean then RunnerupShort.lean. The latter's single external hypothesis is the published V6(14)≥24.
9. `python sym_completion.py`, `python tight_cuts.py`, `python weighted_rank2.py`, `python weighted_rank2_test.py` for negative-scope tests and theorem benchmarks.
10. `python upper_oracle.py` generates certified upper-contract index from the four existing Rust certificates (no abstract oracle substitutions).
11. python backward_contracts.py, python verify_backward.py, python forward_lower.py, python verify_forward.py: reproducible verified upper/lower indexes. Large generated JSON/bin files deliberately omitted; recreate in ~3 minutes. python target_backward.py tests necessary degree filter, generated data not yet verified. g++ -O3 -std=c++20 constructive.cpp -o constructive: tri-state mode, args mode/horizon/node limit/use embeddings/use backward/use forward. Modes root, quarter, pairs, chain. All YES depend on existing upper/corpus or a join; reconstruct new certificate for submission.
12. Compile WeightedRankTwo.lean to .olean then WeightedRankTwoPoset.lean for full weighted selection lower bound.
13. Clone public MIT SEA repo (pin in SOURCES.md; sparse checkout logs/backward/algorithms). python sea_upper.py extracts actual checked contracts. python constructive_spine.py root [upperfile] searches only single unresolved branch spine; failure means class exhausted/unknown, not global failure. Compile dfpn_native.cpp; mode runner/quarter/root/chain, args max entries, seconds, tight cut flag, predictor flag; audit mode requires small-test.bin from corpus. Exact oracle and proof indexes must first be built and independently verified. 
14. python max_deletion_constraints.py [--baseline]; python multi_cut_constraints.py 2/3; python symmetric_prefix_certificate.py (generates and independently verifies 52-state restricted certificate); python unbeaten_slack.py; python first_deviation.py.
15. python locked_pool.py, python locked_group_game.py [horizon] [--closure], python locked_capacity_game.py [horizon] --dom --project (conditional finite-depth adversary abstraction). Optional --global --dips; targeted refinement via python refine_lock_facts.py LOG. Generate lock case inputs by the documented masks in MAXIMUM_POOL/NEXT or failure logs. Native case mode reads SELECTION_CASE=... file n,k,b,masks; SELECTION_PROOF=... writes affirmative proof DAG; python verify_constructive.py JSON independently verifies conditional upper. 
16. MatchingOpening.lean imports SymmetricOpening and AdditionalProjection; LockedPair.lean and LockedGeneral.lean formalize lock capacity and incoming gateway lemmas. Compile imported .olean files first.

### Symmetric prefix refutations (04:40 UTC)
After rebuilding the checked small/forward/SEA indexes and running the 52-state prefix verifier, decompress each prefix-case-46-witness.json.gz and prefix-case-47..51-no.json.gz. Run `python verify_no.py <decompressed JSON> 3` on every file, then `python verify_prefix_refutations.py 15`. Every internal node exhausts all incomparable pairs and verifies either a tight-cut exclusion or a refuted child with one less comparison; terminal cases verify a known/static/projection lower bound. Explicit cut witnesses use [D,U,c,v,kind,dir,h] appended to tight move rows. Complete proof conditional on cited source lower values, independently checked forward index, and Lean cut lemmas.

Depth-14 improvement: decompress prefix-case-43..45-witness.json.gz, run verify_no.py on each, then verify_prefix_refutations.py 14. No dependency on the depth-15 claims; all three run against the original published/checked base lower index.

Depth-13 improvement: after independently verifying all depth14/15 certificates, derive forward-verified-prefix.json from the nine verified roots (same P,k,lower=b+1). Run `SELECTION_PREFIX_LOWER_JSON=forward-verified-prefix.json python verify_no.py prefix-case-41-augmented.json 3` and `python verify_no.py prefix-case-42-witness.json 3`, then `python verify_prefix_refutations.py 13`. RefutationStep.lean formalizes exhaustive incomparable comparison branch refutation and redundant/self-comparison removal, as well as monotonicity with more known comparisons.

General verifier foundations: compile RefutationStep.lean, RankReduction.lean (to .olean), then RankDual.lean. Standard axioms only. `python prefix_lower_index.py --depth13 --weaken` reconstructs the full prior lower facts and monotone weakened posets from verified certificates. For the depth-13 augmented proof, `forward-verified-prefix.json` contains only nine verified depth14/15 root facts; do not include the proof itself or later facts in its checker. 

Incremental checkpointing: `dfpn_native.cpp` environment variables SELECTION_CHECKPOINT_NO and SELECTION_CHECKPOINT_YES emit multi-root certificates even when root UNKNOWN. `checkpoint_merge.py` independently checks all roots against precisely prior-generation lower/upper facts, exports extra JSON plus compatible combined binary indices. Rebuild prefix indices first using `python prefix_lower_index.py --depth13`. Run:
- `python checkpoint_merge.py --prior-lower forward-all-prefix.json --no case39-checkpoint1.json --output checkpoint-round1`
- `python checkpoint_merge.py --prior-lower checkpoint-round1-lower.json --no case38-checkpoint1-no.json --yes case38-checkpoint1-yes.json --output checkpoint-round1-both`
- `python checkpoint_merge.py --prior-lower checkpoint-round1-both-lower.json --prior-upper checkpoint-round1-both-upper.json --no case39-checkpoint2-no.json --yes case39-checkpoint2-yes.json --output checkpoint-round2`
Files may be gzip-compressed: pass the exact .gz path; the checker decompresses locally. New lower and upper facts include only individually verified proof nodes (never unproved root). Resume using SELECTION_FORWARD and SELECTION_UPPER with resulting .bin paths. SELECTION_FORWARD_EXTRA can load separate newer lower records and counts checkpoint hits. 

Round3 uses prior round2 indices with both case38-checkpoint3 and case39-checkpoint3 NO/YES batches. Re-run checkpoint_merge with all four, then merge median15-seven-matching-optimal.json as YES to obtain round4. The latter joins seven symmetric pair comparisons to independently verified tail; root budget27. Python upper checker and backward U.get take min of direct and order-dual verified upper contracts. 
Fit heuristic: compile selection_features.cpp and run against oracle.bin, then fit_selection_heuristic.py; optional SELECTION_LEARNED_HEURISTIC changes positive priorities only, not proof checks. 

Round5: merge median16-eight-pairs-checkpoint-no/yes.json against round4 lower/upper. Round6: merge median15-singleton-0-yes.json and median15-singleton-1-yes.json against round5. Both independently verified. Fixed-cardinality mask iteration: compile audit_masks.cpp and dfpn_native.cpp. For identical case median16-eight-pairs.txt with prior round6 indices, cap100k states, set SELECTION_SCAN_ALL_MASKS=1 for baseline; omit both flags for fixed-cardinality; SELECTION_IDEAL_MASKS=1 for closure-based ideal enumeration. IdealBranch.lean verifies exhaustive disjoint branch characterization. Benchmark logs and audit included. 

Round7: merge median16-matching-fast-checkpoint-no/yes against round6. Round8: merge projected-target 41/43/48 NO, 49 YES, plus their checkpoint files against round7. Round9: merge 67/282 NO,40/42 YES,67 checkpoint YES against round8. case39 fast NO verified independently against round6 lower; `index_verified_dag.py` exports its already checked DAG facts onto round8 (with-case39); then merge case38-fast checkpoint NO/YES and case39-fast checkpoint YES (with-case39-partials). Batch38 diversified NO and YES are combined by combine_dags.py, checked against round8, outputs projection-batch38-merged. `merge_verified_indices.py --output checkpoint-round10 with-case39-partials checkpoint-round9 projection-batch38-merged` unions previously verified facts. Root and projection-target mapping checks must accompany proofs; `verify_projection_cover.py` confirms exact cut references. 
Adaptive mask benchmark: set SELECTION_ADAPTIVE_IDEALS=1 for fixed cardinality on sparse states and closure enumeration on >=12 known relations. Python checker cached exact color refinement for speed, remains exact isomorphism (no hash-only acceptance). 

Depth12 proof: case39 fast NO independently verified against round6 lower index; case40 full-index proof uses earlier depth13 facts as above; case38 projected NO independently verified against checkpoint-round10. Exact roots match all frontier depth12 states via verify_prefix_refutations.py 12. Round11 from projection-last38 combined NO/YES against round10; round12 imports already verified case38 proof via index_verified_dag.py. 

Hardware context (measured Dec24 05:31 UTC): /proc/cpuinfo reports AMD EPYC 9V74 80-Core Processor, family25 model17 stepping1, instantaneous MHz ~2596. nproc reports 9 available logical CPUs; virtual host sharing and sustained clocks are unknown. Approx. 10GB usable RAM, 20GB disk (11GB initially free). All quoted timings are wall-clock on this cloud allocation, with possible concurrency/noise; identical-state A/B benchmarks are stronger evidence than extrapolated runtime comparisons. SEA2025 Table4 reports 768GB and dual 12-core Xeon CPUs, without specific model; historical 15.7b forward and2.2b backward state counts are for n15 i8, not a known bound on n16 i8.

No GPU exposed to the cloud process. Depth11 sequence: case37 verified against round12 and indexed round13. projection11-batch-no/yes against round13 gives round14; case36 verified against round14 indexed round15. depth11-partial-no/yes against round15 gives round16. projection11-priority-no/yes against round16 gives round17. projection11-case34-no/yes against round17 gives round18. case34-priority-no verified against round18 indexed round19. depth11-priority-partial-no/yes against round19 gives round20. Projection11 case33/35 batch and missing-max batch are checked against round19/20 respectively and unioned after verification. 

Large compressed proofs may be stored as .gz.part-00, .gz.part-01, ... plus SHA256 manifest; concatenate in numeric order, validate hash, then decompress. This is only storage sharding, not proof splitting. For round21: `merge_verified_indices.py --output checkpoint-round21 checkpoint-round20 projection11-case33-35-merged missing-max-merged`, where each latter branch was independently verified using the earlier indices described above. 

Round22 indexes independently checked case35 locked NO onto round21; round23 merges case33 locked checkpoint NO/YES and case35 locked checkpoint YES. Round24 merges projection11R batch against round23; split-choice0/10 verified against round24 and indexed sequentially (split0-index, round25). Split-choice4 independently verified against round24 and indexed onto round25; union split4-index, split16-batch-merged, split-full-partial-merged gives round26. Round27 merges split16-second NO/YES against round26; split-choice9-projected NO verified against round26 and indexed onto round27 (round28). Exact parent-branch correspondences: verify_split_choices.py.

Round29 merges split-projected-partial NO/YES after independent verification against round28; round30 merges split-missing-max NO/YES against round29. Split-choice-3-maxlocks and split-choice-7-maxlocks NO proofs checked against round30, indexed sequentially as round31/32. `verify_split_choices.py split-choice-0-no.json split-choice-10-no.json split-choice-4-no.json split-choice-9-projected-no.json split-choice-3-maxlocks-no.json split-choice-7-maxlocks-no.json` checks ten exact raw move mappings. Parent33 final proof checked against round32 and indexed as round33. `python verify_prefix_refutations.py 11` verifies exact correspondence of all five frontier roots to separate checked NO DAGs. Depth11 conditional cutoff now established.

Round34 indexes case32 full NO checked on round33. `split-final-batch-no.json` verified against round31 and imported onto round34 (`split-final-batch-index`). First depth10 direct partial DAGs verified against round34 (superset of their actual earlier inputs), merged as `depth10-initial-partial-merged`; depth10-max NO/YES verified against round34 -> `depth10-max-merged`. Multi-cut target YES DAG checked against split-final-batch-index and imported as depth10-cut-yes-index. Round35 union: split-final-batch-index depth10-cut-yes-index depth10-max-merged depth10-initial-partial-merged. Projection10 NO/YES checked against split-final-batch-index -> projection10-merged; round36 union of round35 and projection10-merged. Multi-cut generator proposes hypotheses, not proofs; all reused lower/upper contracts independently checked.

Projection10-priority NO independently checked against split-final-batch-index (prior lower), indexed onto round35 -> projection10-priority-index; union round36 yields round37. Depth10 split29/30 individual child proofs checked against round37; combined DAG `depth10-split29-30-no.json` independently verified against round37 and imported round38. `SPLIT_PREFIX=depth10-case29-choice SPLIT_PARENT=prefix-case-29.txt python verify_split_choices.py depth10-case29-choice-{0,3,5,7,9,10}-no.json` and analogous case30 with ids0,3,5,7,9,11 checks exact mappings, proof DAG roots recoverable from combined manifest. Parent final proofs29/30 independently checked against round38 and combined/merged round39.

Depth10 split31 five roots checked against round38, imported onto round39 as round40; parent31 checked against round40 indexed round41. Combined manifest root mapping is now directly reproducible without individual DAG extraction: `SPLIT_PREFIX=depth10-case31-choice SPLIT_PARENT=prefix-case-31.txt SPLIT_ID_BASE=3100 python verify_split_choices.py depth10-split31-no.json.gz` (sets exact mappings, independent verifier still required). For other split families use corresponding prefix, parent and numerical base (2700/2800). 

Other split27/28 initial 16 NO roots checked on round38 -> round42 by indexing onto round41. Direct child27-17 was checked on round41, indexed onto round42 as depth10-hard17-index. Hard priority projected NO/YES on round39 -> depth10-split-hard-priority-merged. Union with depth10-hard17-index gives round43. 

Hard2 projected batch NO/YES independently checked against round41 -> depth10-split-hard2-priority-merged; depth10-hard-long-partial NO/YES likewise -> depth10-hard-long-partial-merged. Round44 union round43 and these two branches. Direct 27-5 lock proof verified on round44 and indexed round45; parent27 checked on round45; child28-11 checked on round44; combined parent27+hard11 proof checked on round45 -> round46. Child28-5 lock refutation checked on round44, indexed onto round46 as depth10-hard2805-index. Nine second-level child2816 roots independently checked on round44 and indexed as depth10-hard2816-split-index; round47 union of last two indices. `SPLIT_PREFIX=depth10-hard2816-choice SPLIT_PARENT=depth10-case28-choice-16.txt SPLIT_ID_BASE=281600 python verify_split_choices.py depth10-hard2816-split-no.json` verifies17 move mappings, subchild18 remaining.

Round48 indexes final subchild281618 NO checked against round47. All10 nested exact mappings checked as above with depth10-hard2816-choice-18-no.json in addition. Round49 indexes child2816 final NO checked against round48. `SPLIT_PREFIX=depth10-case28-choice SPLIT_PARENT=prefix-case-28.txt SPLIT_ID_BASE=2800 python verify_split_choices.py depth10-split27-28-no.json depth10-case28-choice-5-locks-no.json depth10-case28-choice-11-locks-no.json depth10-case28-choice-16-final-no.json` checks all24 raw move mappings. Parent28 final NO checked on round49 -> round50. `python verify_prefix_refutations.py 10` confirms all six depth10 root correspondences; every individual DAG independently checked. 

Depth9 roots26 and24 independently checked against round50, indexed sequentially round51 and52. Depth9 initial direct partial NO/YES verified against round51 -> depth9-initial-merged. 

Round53 = merge round52 and depth9-initial-merged. Depth9 cut-priority NO/YES checked on round51 -> depth9-cut-priority-merged; depth9-max NO/YES checked on round53 -> depth9-max-merged. Union these two with round53 yields round54. 

Depth9 case25 seven full child roots independently checked against round53; combined depth9-split25-no indexed onto round54 -> round55. Mapping `SPLIT_PREFIX=depth9-case25-choice SPLIT_PARENT=prefix-case-25.txt SPLIT_ID_BASE=2500 python verify_split_choices.py depth9-split25-no.json` verifies30 raw moves. Parent25 final NO independently checked on round55 indexed round56. 

Depth9 split22/23 partA NO verified against round53 -> round57 by indexing onto56. Additional2201 NO independently checked against round53 -> depth9-split2201-index on56. Child2307 NO verified against56 -> depth9-split2307-index on57. Union both -> round58; parent23 final NO independently checked on58 -> round59. Direct child22-5 and22-11 separately verified against56; one-pass `index_verified_many.py` imported both onto59 as depth9-split22-hard-5-11-index. 

Depth9 hard-priority batch (32 NO, 2 YES) independently verified against round56 -> depth9-hard-priority-merged; direct child2216 partial NO/YES also on56 -> depth9-hard2216-partial-merged. Max targeted NO checked on round59 -> depth9-hard2216-max-merged. Round60 union these three with depth9-split22-hard-5-11-index. Last child2216-locks NO and six supplemental nested choices verified against round60. 

Index last direct child2216-locks verified on60 -> round61. Mapping `SPLIT_PREFIX=depth9-case22-choice SPLIT_PARENT=prefix-case-22.txt SPLIT_ID_BASE=2200 python verify_split_choices.py depth9-split22-23-partA-no.json depth9-case22-choice-1-no.json depth9-case22-choice-5-no.json depth9-case22-choice-11-no.json depth9-case22-choice-16-locks-no.json` covers29 raw moves. Parent22 verified on61 -> round62, `python verify_prefix_refutations.py 9` checks all five frontier root correspondences. Six supplemental nested independently checked child proofs all on round60 -> depth9-hard2216-nested-index; union round62 yields round63. 

Depth8 roots21 and20 independently checked against round63, indexed sequential rounds64,65. Depth8 initial partials and max targets independently verified against round64 -> corresponding merged indexes. Round66 union round65 and these two. 

Depth8 cut-priority NO/YES checked against round65 -> depth8-cut-priority-merged. New split_cases.cpp generates exact child hypotheses via the native validated index; compare Python selected outcomes up to iso, and always verify the actual proof mappings independently. Bench three depth8 states at round66, Python parallel29.653s, C++4.504s wall, all87 chosen outcome maps identical up to iso. 

Depth8 round67 union66 and depth8-cut-priority-merged. Six case18 split NO roots verified against66, indexed onto67 ->68; parent18 checked on68 ->69. Fifteen split17/19 NO roots checked on66 and indexed on69 ->70. Child1908 NO checked on66 indexed70 ->71; parent19 checked on71 ->72. 24 targeted hard projected NO checked on66 -> depth8-hard-priority-index on69. Four max NO checked on69 -> depth8-hard1717-max-index; selected-side partial NO/YES checked on66 -> depth8-hard1717-partial-merged. Round73 union72 and these three, alternate child1717 verified against70 (opposite outcome) then import onto73 ->74. Mapping checker verifies complemented orientations when the proof filename ends -alternate-no.json; no reliance on heuristic. 

Alternate child1717 independently checked on round70 and indexed onto73 ->74; `SPLIT_PREFIX=depth8-case17-choice SPLIT_PARENT=prefix-case-17.txt SPLIT_ID_BASE=1700 python verify_split_choices.py depth8-split17-19-no.json depth8-case17-choice-17-alternate-no.json` validates all30 raw moves including opposite orientations. Parent17 final NO checked on74 ->75; `python verify_prefix_refutations.py 8` confirms all five exact frontier root matches. 

Depth7 roots13,16 separately checked on75, indexed together as round76 via index_verified_many.py; roots12,15 checked on75 and indexed together onto76 ->77. Case14 initial partial NO verified on75 ->78. C++ split generator on77 produces seven explicit child targets; proof verification and mapping follow. 

Depth7 five initial exact child split roots verified against round77; indexed onto round78 as depth7-split14-index. Root projected priority NO/YES verified on75 -> depth7-cut-priority-merged. Max candidate YES on76. 

Final depth7 child8,12 NO independently checked on78, index_verified_many import on depth7-split14-index ->79. `SPLIT_PREFIX=depth7-fast-case14-choice SPLIT_PARENT=prefix-case-14.txt SPLIT_ID_BASE=0 python verify_split_choices.py depth7-split14-no.json depth7-fast-case14-choice-8-no.json depth7-fast-case14-choice-12-no.json` validates38 raw first-move mappings. Parent14 checked on79 ->80; `python verify_prefix_refutations.py 7` checks all roots. Hard priority NO/YES checked on78 -> depth7-hard-priority-merged; root cut-priority NO/YES on75 -> depth7-cut-priority-merged; missing max YES checked on76 then indexed onto80. Round81 union of these three. 

Round81 union final80 (max-yes added) and two checked depth7 priority branches. Depth6 root11 independently checked on81 ->82; 9 and10 independently check on81 and indexed sequential83/84. 

Round84 indexes verified depth6 state10 onto83; `python verify_prefix_refutations.py 6` matches all three. Depth5 state8 checked on84 ->85; ten optional exact depth6 split NO DAG roots independently checked on81 and indexed onto85 ->86. State7 checked on84, index onto86 ->87. `python verify_prefix_refutations.py 5` matches both. 

Depth4 state6,5 independent NO proofs both checked against87, indexed sequential88/89. `python verify_prefix_refutations.py 4` validates both. Six supplemental split roots independently checked on87, not yet included in round89. 

Depth3 states3,4 both independently checked on89. Optional depth4 split six roots checked on87. One-pass index_verified_many adds all three DAGs onto89 ->90. `python verify_prefix_refutations.py 3` verifies exact root correspondence. 

Depth2 exact unrestricted two-pair state checked against90 -> round91. Unrestricted one-comparison state independently checked against91 ->92. Root antichain n16 k8 b28 checked on92; exact root correspondence via `python verify_prefix_refutations.py 0`. This is a full conditional refutation, not merely the symmetric frontier. See RESULT.md for external assumptions and current audit status. 

Audit stage: `dependency_audit.py --build` constructs a candidate proof-node SQLite lookup from final92 sources; `dependency_audit.py` (v1/v2/v3) recursively verifies concrete source nodes, rejects active circular dependencies, records actual external requirements on success. `replay_verified_chain.py` independently verifies source DAGs before importing, starts with baseline forward and reference bounds only; generated ledger provides an acyclic ordering. `audit_oracle.cpp` exhaustively tests local recurrence consistency of published <=12 exact rows (missing children explicitly unresolved); `audit_oracle_inductive.cpp` verifies a subset without using unconfirmed oracle values, induction by n then decreasing number of known edges. RootConditional.lean and StatementBridge.lean are kernel-checked conditional theorems, matching the proposed PR Fin16 tree statement; not the full lower proof. 

Lean proof-checker work (not full certificate acceptance): the original Cremer CC BY 4.0 analytical lower-bound formalization is upstream commit 8a27e56ed0ce438cc9c77e7f44220c9a44f6e54d, directory code/lean_lb. To reproduce in LTS's Lean/Mathlib 4.33.1, copy the eight LB modules and license into lb-compat and apply the recorded import/if_pos/if_neg compatibility changes (lb-compat.patch; changes only to API names). Rebuild via build_lb_compat.sh, then use runlean-lb.sh (adjust workspace paths). Compile CertificateBranch, StaticBoundBridge, KeyWitness, PhiWitness and FastBool before FastPhi, plus ProjectionCheck; all source theorem axiom reports use only standard Lean axioms. CertificateLedger establishes chronological checking soundness. The efficient KEY/Phi witnesses give small local Boolean checks without enumerating all orders; the generic rules have been proved, but no complete concrete root proof has been kernel checked. The published prior work retains its CC BY license and attribution; we do not claim authorship of the original Phi/KEY bound.

## Current complete *ordinary* lower-bound certificate (24 December 2026)

The final weighted graph in `root-regrouped-weighted-xz/` is a
numerical-input-free ordinary computational certificate of the lower bound
29, not a complete Lean proof. Its exact independent replay passed 145,298
chronological inference nodes and 2,788 analytic terminal claims (86.458s).
Reassemble the 51 ordered, individually SHA256-checked parts:

```sh
cd root-regrouped-weighted-xz
grep 'part-' MANIFEST.txt | sha256sum -c -
cat part-* > ../root-regrouped-weighted.json.xz
cd ..
sha256sum root-regrouped-weighted.json.xz
# expected:
# 4e55622dcd21428679a5bade10c95b87779dc5732e1ad813c515f0fe92b24795
xz -dc root-regrouped-weighted.json.xz | tee >(sha256sum >&2) | gzip -n > root-regrouped-weighted.json.gz
# uncompressed JSON expected:
# 3d1c9f78c3f1f944484ce6da3f58d06220aea889b045a4ffabe3201b971518bc
python verify_grouped_graph.py root-regrouped-weighted.json.gz
```

The independent verifier validates each explicit embedding and only accepts
analytic terminal claims, not numerical tables. Its native helper libraries
can be rebuilt from the corresponding C++ source in this folder (see earlier
build instructions and source includes). Actual replay output is
`verify-regrouped-weighted.log`.

## Modular Lean reconstruction (partial tests, NOT full proof)

`WordAdjacentMedian.lean` verifies the one special adjacent-rank transfer;
`WordRoot.lean` bridges the exact antichain lower claim to the proposed LTS
Fin16 statement. Both have only standard axioms. The pure chunk generator
streams the ordinary certificate, selects chronological windows, lists all
explicit earlier claim dependencies and emits checked local rules. The final
assembly generator refuses overlaps, missing inputs or non-earlier inputs.

For example, after building the imported verified Lean modules in the
pinned environment:

```sh
python emit_packed_chunk.py root-regrouped-weighted.json.gz 10 PackedChunk0.lean 0
python emit_packed_chunk.py root-regrouped-weighted.json.gz 10 PackedChunk10.lean 10
./runlean-2500.sh -o "$PWD/PackedChunk0.olean" "$PWD/PackedChunk0.lean"
./runlean-2500.sh -o "$PWD/PackedChunk10.olean" "$PWD/PackedChunk10.lean"
python assemble_packed_chunks.py PackedAssembly20.lean PackedChunk0.lean PackedChunk10.lean
./runlean-2500.sh "$PWD/PackedAssembly20.lean"
```

This exact 20-node end-to-end sample passed, with inputs to chunk 10
discharged by the compiled earlier chunk, not by axioms. It does NOT
cover the whole proof. A generator can target arbitrary start indices and
the full root; the last node is exactly `⟨16,7,28,0⟩`.
The more efficient `emit_fast_block_chunk.py`,
`emit_packed_block_chunk.py`, and `emit_shared_topo_chunk.py` use the same
chunk and assembly interface. Measured results appear in NEXT.md. A
complete checker run within 30 minutes remains unestablished, and the
upstream statement is still a draft. No upstream proof submission is
claimed.

### Incremental formal checkpoint through node 3720
After recovering the exact weighted graph and the original checked prefix1200, recover all `lean-increment1200-3720-xz/part-*` from the research branch, in numeric order. Their manifest lists the exact archive SHA-256 and individual part hashes. Concatenate to `lean-increment1200-3720.tar.xz`, verify SHA-256 `278b3612d1b1cdf8cde0d380b9a26211018103618035930434a1697a2c386cbb`, extract over the same research folder, and verify `sha256sum -c lean-increment1200-3720.sha256`. The archive includes the checked chunk outputs and assembly3720, not a complete proof. Rebuild imported base modules with the exact pinned Lean 4.33.1/Mathlib before using the compiled outputs. Kernel-check the generated sources again if toolchain or source hashes differ.

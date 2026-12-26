# Official route for quaternary de Bruijn theorem

Read-only inspection, 2026-12-26. No lease was claimed and no external writes were made.

## Verified archive

Repository: https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/cs/de-bruijn-minimum-discrepancy (branch head `5379d484ceebc65325a22c981a8c0a5f6e1c7329` when inspected). Directory listing retrieved through GitHub read connector.

- `QuaternaryAllOrders.lean` proves `QuaternaryAllOrders.all_orders (n:Nat) (hn:3≤n)` with exactly the de Bruijn and discrepancy predicates, all n≥3. Its archived log reports the standard axioms only, real 8.262 seconds (final linking step, NOT end-to-end).
- `QuaternaryAllOrders.modules` explicitly lists the 81 local modules in dependency order. All orders package totals 1,114,940 raw source bytes and exceeds normal 512 KiB cap; module imports are not accepted from the author's fork.
- `QuaternaryAllReach.result_large` proves n≥9, standard axioms. First 49 entries of module list BinaryJoin through QuaternaryAllReach total 424,028 bytes before flattening (414 KiB).
- ChunkedDB3..7 independently certify exact finite witnesses. N2Block + FiniteBalance + ChunkedFinite + ChunkedDB3..7 total 312,886 bytes (306 KiB); n=6 archived 2m46.193s, n=7 13m36.943s, n≤5 cheaper. Rechecking flattened bundle may differ; no claim of official runtime.
- FastDB8Finish.certified certifies n=8, standard axioms. N2Block + FiniteBalance + ChunkedFinite + all modules from ChunkedFast through FastDB8Finish total approximately 402,785 bytes (394 KiB), under cap. Its 8 inverse shards and 8 balance shards took ~1m42 and ~1m12 per shard individually, about 23–26 minutes total sequential work. This one is especially vulnerable to CI timeout/memory; check combined file on pinned toolchain before submitting.
- Packed gzip verification is supplementary, not Lean proof (n=4..10 recorded). The 81-module all-order theorem/log is stronger evidence; do not confuse final 8-second linking time with cumulative proof checking.

## Preferred official split

Official merged `reductions/de-bruijn-minimum-discrepancy.R2.lean` H2:

```
∀ n k : ℕ, 3 ≤ n → 4 ≤ k → ∃ w : ℕ → Fin k, IsDeBruijn n k w ∧
  ∀ s L (a b : Fin k), L ≤ k ^ n → occ w a s L ≤ occ w b s L + n
```

Submit one reduction of R2.H2, assuming available slot/lease and no overlapping existing submission, into four meaningful hypotheses:
1. k=4, 3≤n≤7.
2. k=4, n=8.
3. k=4, 9≤n.
4. k≥5, n≥3.

The first three are completely proved by archived Lean sources. Their separate self-contained source totals are each below 512 KiB. H4 explicitly retains the harder ≥5 family. No separate duplicate statement, unnecessary claim, or false assurance of solved status. If ≥5 becomes fully proved later, split H4 further into k5 and ≥6 instead of duplicating the original reduction. Alternatively, if finite 3–7 combined is too slow, reduce that step into n≤6 and n=7. If n8 package exceeds verification time, do not submit its known oversized/slow bundle blindly: consider official large-proof exception only for source cap, actual 30-minute limit unchanged; proof acceleration or a mathematically meaningful split is needed.

## Official constraints inspected

Current upstream tools/lint.py (read-only) gives 512 KiB ordinary source cap (explicit large-proof exceptions up to 4 MiB for particular proof IDs), checks reduction namespace, 2–4 H definitions only, each ≤2000 characters, distinct nontrivial hypotheses that mention neither target nor each other. Other defs/structures forbidden in reductions; lemmas allowed. Official check.sh: timeout 1800 seconds and documented memory ~7 GB. Proof starts exact supplied import then optionally Mathlib imports; no local unmerged imports, no #print/#eval, no native_decide/sorry/axiom/debugging commands; set_option numeric approved options only scoped by in. Flatten archived local modules in dependency order; remove local imports, debug directives and forbidden global options (replace needed scoped options declaration-by-declaration); retain valid Mathlib imports and proof namespaces, set final OMA.solution to exact official step. Standard predicates N2Block.IsDeBruijn and occ definitionally match the official ones; confirm via exact wrapper and actual Lean compile before submission.

Protocol: check upstream main, canonical brief and pending queue before requesting target; at most three reductions per target. Need an authorized lease (or official explicitly permitted degraded workflow) for reduction. Externally write nothing before owner authorization. Wait for reduction merge before filing its child solutions. No points/accepted status until official checker acceptance; a reduction remains incomplete until every hypothesis solved. No unnecessary repeat submissions if someone else already has equivalent proof/reduction.

See local untested `agent-quaternary-R2-H2-reduction.draft.lean`. Use the canonical reduction ID/namespace from the live desk response rather than assuming R1 number. An explicit existing PR search for R2.H2 returned no matches at this check; recheck status before claiming. 

## Deterministic packaging completed, no Lean runtime

`python helper-network/package_quaternary_archive.py` verifies 106 archived files against exact Git blob SHA-1 + byte size, builds the local module DAG, flattens its three dependency closures, removes local imports and diagnostic #print commands, scopes approved numeric options declaration-by-declaration, checks duplicate declaration names and scans for commonly forbidden source forms. It emits exact-target unverified drafts in `quaternary-drafts/`; use `--mirror` for stand-alone Mathlib direct verification before child reduction merges. `--reduction-no <N>` changes only wrapper/import namespaces to match the eventual canonical reduction ID. `--download-missing` retrieves a pinned blob through ordinary public raw GitHub GET if absent; files already retrieved via read-only connector are kept under `quaternary-archive/` (manifest included).

Actual transformed source sizes (including official import and wrappers):

| Draft | Modules | Bytes | SHA256 |
|---|---:|---:|---|
| H1 n3–7 | 8 | 357552 | 0131156c254095ed1c34e3b0f1d5e12ce98bb2f6351da4cf6341d6d11f6a2b81 |
| H2 n8 | 27 | 417238 | 8045c312caa93bf53824a90fd7c21ac89788f8b5c9c761b6a51bd7a1f570cd10 |
| H3 n≥9 | 49 | 449133 | 23b2ff3c5ce6aba2d4a5094df13a779c74d1342b871ef5692fd28858e61be410 |

All transformed sources under 524288 bytes. Mathlib-only mirror files are each ~1.1 KB larger and also fit. Archived 3–7 proof timings total 17m04.659s. n8 inverse shards 13m43.888s, balance shards 10m11.473s (total 23m55.361s, before shared modules/linking). Relative timing under monolithic compilation remains unmeasured. N8 sources included 17 global `exponentiation.threshold` options, removed because current upstream lint restricts options. This may affect its performance. Exact archived modules and all proof logs remain intact. Static checks are not official lint or Lean verification: all drafts need the actual pinned Lean run before they are eligible for submission.

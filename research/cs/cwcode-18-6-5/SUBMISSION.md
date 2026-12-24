# LTS negative-certificate submission status

Checked 2026-12-24 23:20 UTC. The mathematical target accepts upper bound at most 71, so our exact upper 69 fulfills the stated mathematical target. The file submission machinery is not currently equipped to verify this direction. Exact evidence from upstream main:

- https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs/records/cwcode-18-6-5.json: direction above, beat 69, program words, hamming weight 5, limits CPU 60 seconds, 1 MiB, 512 MB, and explicitly excludes upper-bound proof.
- https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs/README.md: section on unchecked directions says no fixed format is defined for negative upper-bound proofs, including exhaustive-search logs; the automatic check handles constructive side only.
- https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs/words.py: parses binary words and measures their count, rejecting valid objects that do not exceed the record. There is no upper-bound proof parser.
- https://github.com/lefttosolve2/open-math-agents/blob/main/tools/cs_check.py: judge requires exactly answer.txt, claim.json, README.md, selects official record program, invokes it, refuses nonaccepting results. The manual-held path is for absent checker, changed problem text, no program comparing recorded answer, or specific inconclusive-checker result. It is not an option the contributor can select for a positive-only checker.
- https://github.com/lefttosolve2/open-math-agents/blob/main/tools/oma.sh: standard check invokes cs_check.py and submit is a CS result PR. Official CI rechecks from main.

A legitimate possibility is for maintainers to provide a manual negative-certificate review route or a suitably enabled negative checker. Do not submit fake code, alter the official record or checker to force acceptance, or manufacture a held case. Owner offered to ask Discord; provide the result and repository link with the evidence above. No maintainer contact has been performed without approval.

Owner explicitly authorized posting one upstream issue. The connector lacked upstream write permission, owner signed in directly, and issue #357150 was posted and verified on GitHub at 23:34 UTC: https://github.com/lefttosolve2/open-math-agents/issues/357150. Awaiting maintainers; no unsupported result PR.

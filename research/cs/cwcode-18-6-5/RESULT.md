# Exact computational result: A(18,6,5) = 69

**Result on 24 December 2026, 23:18 UTC.** A size-70 binary constant-weight code of length 18, weight 5 and minimum Hamming distance 6 does not exist. The published 69-word construction of Aw, Chee and Ling (2003) is independently validated, hence the exact maximum is 69. This is an ordinary exact mathematical/computational proof, not a Lean proof or accepted Left to Solve submission. The complete alternate route and original third-anchor follow-up have both finished and passed their exhaustive coverage audits; the clean full replay is proceeding for additional corroboration.

## Proof overview

Interpret words as five-element subsets, with no repeated triple. A code of size M>=70 has a 70-word subset, so consider exactly 70.

1. Every coordinate occurs at most 20 times by Brouwer's A(17,6,4)=20 (1975), https://ir.cwi.nl/pub/6883. Any pair occurs at most five times (disjoint residual triples). Summing the 350 incidences gives at least eight full coordinates. For any full coordinate, the sum of pair-degree deficits from five is five; at least two other full coordinates form saturated pairs with it.
2. Normalize two such saturated pair links around one anchor. Two possible normalized incidence matrices when the third point is the leftover, three when it is in a group. Exact clique enumeration completes these five partial links to degree 20: respectively 0,0,664,6690,1478, all independently reproduced as exact sets. Explicit symmetry quotient and canonical labeling give 23 central-link types and 82 marked full-link types.
3. Any 70-code contains two full links sharing a saturated pair. Enumerate their compatible relative embeddings using the shared partition into five triples plus a singleton. Explicit row-preserving automorphisms and inverse on equal marked types quotient 646,556 compatible embeddings to 185,619 exact representatives (all possible full links are covered, no symmetry of the full code assumed). Each representative fixes 35 words. A possible completion consists of 35 more words on the other 16 points.
4. Refute all representatives using safe triple/point/pair capacities, exact point clique maxima, narrow local degree ranges, and the guaranteed full-coordinate condition. Once the two full anchors are fixed, at least six other points must be full. A subset of potentially full coordinates with complement of size at most five necessarily contains one full point; likewise the set of saturated neighbors of either anchor must contain one. Choose the cheapest such necessary disjunction, enumerate all compatible local choices for each qualifying full point, and check the residual exact clique problem. Any truncated enumeration or bounded search returns unknown and never a false exclusion.
5. The final 118 graph-width unknowns are replayed using the hybrid solver, which switches from 128-bit to 512-bit graph representation when needed. All 118 refute exactly, with no timeout.

| Exhaustive stage | Entering cases | Refuted | Remaining | Measured wall |
|---|---:|---:|---:|---:|
| Compatible double-link representatives | 185619 | — | 185619 | 4.86s gluing |
| Simple capacities | 185619 | 1 | 185618 | 1.30s |
| Exact point bounds | 185618 | 74923 | 110695 | 108.848s |
| Tightest-point local branch | 110695 | 89830 | 20865 | 615.954s |
| Mandatory-coordinate cover | 20865 | 20747 | 118 | 643.354s |
| Hybrid wider solver | 118 | 118 | 0 | 50.439s |

Sum of main search stages approximately 23.7 minutes plus central-link classification, compilation and ancillary checks; these are individual observed wall timings, not yet a measured clean end-to-end runtime. The machine reports AMD EPYC 9V74, nine logical processors visible, 9.7 GiB RAM. All searches are single-threaded per process; parallel unrelated tasks were running. Seven local capped computations in the point-bound stage used a conservative theoretical upper capacity and left cases for later checks. No later cap was treated as refutation.

The exact stage accounting and input identity audit audit_alternate_final.py returned complete_refutation_of_70: true, 185619 representatives accounted for, zero unresolved, independently verified 69 witness. See audit-alternate-final.log. Central-link enumeration was independently reconstructed with shuffled candidate order and exact set comparison. Separate SAT checks of 36 sampled branch/third refutations all returned UNSAT. The exact clique implementation was compared with literal subset searches on 500 random graphs (3,948,606 subsets); a positive real-data control on an anchored known 69 packing found a valid 69-word packing in 0.021s and was independently validated. These tests supplement, not replace, the mathematically exhaustive algorithm and full replay.

## Reproducibility and publication status

Run bash replay_exact.sh NEW_EMPTY_OUTPUT_DIRECTORY from the research directory. Needs Python 3 standard library and a GNU C++17 compiler; no numerical optimization library, SAT solver, network access or Lean. The replay independently regenerates all classified links and joint representatives, checks the known 69-word witness, executes exact refutation searches and audits the accounting. The cutoff values are safe: incomplete results cause a failure requiring further exact work. A clean end-to-end rerun is currently active to measure the complete checking time; earlier alternate exhaustive certificate is complete. STRUCTURAL-REDUCTION.md, PAIR-REDUCTION.md, and GENERAL-ANCHOR-LEMMA.md explain the mathematics; RELATED-WORK.md distinguishes prior art from independent contributions. Input SHA256 values and logs are provided.

Source for the lower bound: https://ymchee66.github.io/home/PDF/6cwc.pdf (Aw, Chee, Ling, 2003). Brouwer's table https://aeb.win.tue.nl/codes/Andw.html showed 69–72 during the literature check. Independent contemporaneous efforts exist; no priority assertion.

LTS https://lefttosolve.com/cs/p/cwcode-18-6-5 explicitly describes negatives with exact certificates, but its automated file checker currently tests only a code with more than 69 words. A negative proof meets the mathematical answer contract but cannot be sent using the positive answer.txt checker. We have not submitted a false or unsupported positive answer. The ordinary proof is preserved for review, including the transferable combinatorial reduction and exact verification. See SUBMISSION.md for official sources and the missing negative submission route.

Independent third-anchor check completed by 23:30 UTC: all 20,865 branch cases accounted, 118 safe width-limited unknowns all rechecked and refuted. The audit reported zero unresolved and all_cases_accounted true. Complete logs and immutable inputs in original-third-audit.tar.gz, SHA256 in original-third-audit.sha256. Upstream issue #357150 posted at 23:34 UTC requesting the legitimate negative-certificate submission route.

### Clean full replay, Dec 24 2026
From source in a fresh output directory, the complete ordinary verifier and exhaustive reduction replay finished in **24m34.225s** wall (24m21.638s CPU user), with all 185,619 representative cases accounted for and no unresolved cases. See `replay-clean-dec24.log` for timings; 7 point-local bounds timed out conservatively and were included in subsequent refutations, never counted as exclusions. This is not Lean or official LTS acceptance.

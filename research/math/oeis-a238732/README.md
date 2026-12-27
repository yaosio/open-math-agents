# Prime in square-quotient windows (A238732.R1.H2)
[Parent problem](https://lefttosolve.com/p/oeis-a238732), [source](https://oeis.org/A238732).
Target: merged reduction H2, all widths m>=4. See notes/LOWEST-BAND.md for the smaller-endpoint prime gap theorem and exact sparse finite search.
Folders: source/ programs, experiments/ exact data, notes/ proof ideas, proofs/ reserved for Lean. No full proof claimed.

New paper reduction: any first counterexample for fixed m must have gcd(n,m)=1. A witness for n−1 can disappear only at the exact quotient boundary n−p=m(k²+1); if gcd(n,m)>1 then p≤m, and the already-proved adjacent-square band solves n. Thus even widths need only odd n, and all widths only coprime pairs. See notes/LOWEST-BAND.md.

Sparse finite scanner: for consecutive primes p<q, only n in [p+2m,q] need testing at width m; one witness then covers a whole interval in n. Exact 10m cutoff checked 39,554,858 residual pairs in 9,221,692 interval checks and 19,105,316 square probes, 0.316s scanning (excluding sieve/preparation), no failures. See experiments/gap-interval-verify.log. On same 1m pair set, interval jump 2,925,275 -> 751,774 checks, 4,483,148 -> 1,417,047 probes. Independent code audit pending.

The coprimality argument generalizes to every allowed quotient predicate Q, not merely squares (requires only Bertrand, and Q(0) for the initial n=3 induction). A draft Lean reduction is in `proofs/drafts/R1.H2.R1.lean`, explicitly unverified and not submitted. The pinned toolchain is being restored before checking. Additional paper cases s<=5 via Nagura, except one lowest-band strip; see notes. Independent literal prime-loop audit at n<=1000 checks all 497,503 (n,m) pairs and confirms exact residual count 339. Width-pruning counts in experiments/coprime-pruning.log.

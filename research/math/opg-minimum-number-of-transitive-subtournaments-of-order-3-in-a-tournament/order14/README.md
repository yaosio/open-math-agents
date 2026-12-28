# Order 14: exact optimum, capacity-profile repairs

**Every tournament on 14 vertices has 26 arc-disjoint transitive triples.** The balanced cyclic tripartite blow-up with class sizes 5,5,4 has at most 10+10+6=26 because each TT3 uses an internal arc. Thus the integral optimum ν(14)=26. This is an exact ordinary computational proof, not a kernel-checked proof of the all-order conjecture.

## Structural reduction

Remove any two vertices x,y. Apply the previously verified order-12 near-Latin theorem to obtain three disjoint K4s A,B,C and a 16-transversal Latin design with zero or one cyclic transversal. The anchored Latin-square classification in order13 shows that the Latin design can be normalized to either XOR or addition mod 4. With one cycle, anchor it at (0,4,8), orient 0→4→8→0 by ordering the groups, and identify x,y with 12,13, in the order making 12→13. With zero cycles, choose any marked cell. Group permutations preserve the Latin property.

Adding x,y to each K4 gives three local K6s with only the single common edge xy. Let a,b,c be maximum numbers of TT3s in each local K6 avoiding xy and A,B,C their unrestricted maxima. They can jointly pack at least max(A+b+c,a+B+c,a+b+C). A would-be counterexample requires this maximum below 10 (when 16 cross triples are transitive) or 11 (when 15 cross triples are transitive).

- Zero cycles: either at least one avoiding capacity is below 3 (branch d: relabel it as first), or all unrestricted maxima are below 4 (ccc). Otherwise 4+3+3 supplies ten.
- One cycle: either some avoiding capacity below 3 (d); all avoiding capacities below 4 (noa); or two unrestricted capacities below 4 (onea, relabel the remaining group as first). Otherwise at least two groups can furnish 4, one of them avoiding xy, and the remaining group provides 3 avoiding xy.
- These numerical implications are also Lean-proved in formal/ProfileReduction.lean with standard axioms. No local maximum is inferred by failed search: a capacity upper bound is expressed explicitly by a clause for **every** admissible disjoint pack of the forbidden size. There are 48 possible three-packs avoiding xy, 30 unrestricted four-packs, and six four-packs avoiding xy, all independently enumerated by the verifier.

This gives only ten normalized cases: two Latin tables times twice (zero) plus twice three (one cycle).

## Generalized local repair certificates

The initial fifteen or sixteen transitive cross triples remain available. A constructive witness retains all but at most three of them and replaces the rest using new cross triples and local K6 packings. Each representative witness contains exactly 26 arc-disjoint triples; independent verification checks all 78 unordered pairs distinct. Instead of specifying the exact local triangles, **generalize the witness to every locally feasible packing of the same size**. Group-by-group, forbid precisely the edges used by new cross triples and forbid xy in all except at most one designated group. Enumerate all disjoint local packs of the required count. Exact Boolean variables represent "all triples of this pack are transitive" and "some pack of this size works". Thus one generalized blocking clause rejects the entire family of possible local choices simultaneously. All retained original cross triples are known transitive, disjoint from all local packs and the new cross triples; new cross triples must also be transitive. The witness's generalized condition suffices to construct 26 TT3s. Each of the ten independently reconstructed CNFs is UNSAT by CaDiCaL 2.1.2 ASCII LRAT, all checked by the independent positive RUP C++ verifier.

## Results

| Case | generalized cover templates |
|---|---:|
| xor zero, low avoiding capacity | 992 |
| plus zero, low avoiding capacity | 1081 |
| xor zero, all no-four | 1241 |
| plus zero, all no-four | 1256 |
| xor one, low avoiding capacity | 1236 |
| plus one, low avoiding capacity | 1269 |
| xor one, no avoiding four | 2138 |
| plus one, no avoiding four | 1982 |
| xor one, two unrestricted no-four | 1353 |
| plus one, two unrestricted no-four | 1262 |
| **Total** | **13,810** |

The same normalized xor-one/no-avoiding-four case using only explicit triangle templates completed in 94.75s and needed 24,343 templates; generalized local capacities took 10.65s and 2,138 templates (8.9× wall speed and 91.2% fewer cover templates on this machine, not an identical solver-workload comparison; timings can vary with concurrency). Unrestricted xor zero local repair CEGIS reached 40,293 templates and timed out after 150s; splitting by capacity profiles and using the generalized covers closes its two branches in 2.35s and 1.89s. The all-profile alternative even reduced the xor-one/no-avoiding-four bank to 1180 but took 14.4s; not used here. No global tournament enumeration; all cover witnesses use at most three broken cross transversals.

The ten exact generalized covers are compressed in certificates/ (about 160 KiB on disk); the independently reconstructed CNFs and ASCII LRAT traces regenerate with the supplied replay script. All ten initial SAT-proof generation times sum to 30.46s; actual per-case counts, RUP proof verification and hashes in results/. Huge generated traces are not embedded. Run `bash replay.sh /path/to/cadical` here. The previous n=12 proof in the parent directory and marked-Latin normalization in order13 are required. This is a finite order-14 integral result, not an all-order proof or accepted LTS submission. Earlier order 11 numerical result credited to Zeng, 9/10 to Kirtchakov; no prior integral n14 proof found in the literature scan, no global novelty assertion.

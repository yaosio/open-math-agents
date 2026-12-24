# Making large finite search certificates fast to check in Lean

**Research note, 2026-12-24.** Developed while proving the lower bound for
[8th of 16 selection](https://lefttosolve.com/cs/p/select-8th-of-16/agent.txt).
The independently replayed ordinary certificate establishes the lower bound
of 29 comparisons. The complete Lean proof is **not yet finished**. These
are tested proof-engineering methods, not a claim of novel mathematics or
an accepted LTS submission.

## Most useful strategy: change the proof organization

Do not ask Lean to rediscover a search, or make it construct a separate
large proof term for every search node. Prove a small, general soundness
theorem once, independently generate an exact certificate, and verify the
certificate with simple trusted-kernel computations. Then apply the theorem
to the verified data. The checker needs to verify completeness and soundness,
not reproduce the searcher's optimization decisions.

For a directed acyclic certificate, put immutable claims in a chronological
table. All edges must refer to strictly earlier, exact claims (including
their mathematical parameters, not just a similar-looking state).
Prove the entire table sound by strong induction on its index.
This avoids constructing a giant chain of separately instantiated proof terms.
See PlaneChronology.lean, PackedRunTable.lean, PlaneGatherTable.lean and
PlaneRecordFields.lean. The generic theorems are kernel checked; fully
instantiating the global table is still in progress.

## Turn many checks into one integer operation

Pack records into bitplanes: the first bit of every record occupies one
contiguous bitset, then the second bit of every record, and so on. Compare,
add, or mask all lanes simultaneously using large natural numbers and
bitwise operations. Prove once that extracting any lane recovers the
ordinary record-level operation. This is a deterministic exact check, not
a hash, randomized test, or reliance on compiled code.

* **Scalar conditions:** WideScalarCheck.lean uses radix-byte addition with
  proved no-carry conditions. PlaneScalar.lean and PlaneAdd.lean implement
  parallel strict comparison and carry propagation. PlanePop.lean counts
  bits in each lane.
* **Permutations and references:** instead of individually checking
  isomorphism maps, supply them in the certificate. PlaneRoute.lean and
  CoordinateTranspose.lean verify bit permutations using a small number
  of swap stages. PlaneVertexSound.lean and PlaneRefSound.lean lift the
  checks to 16-key relations. PackedRunTable.lean represents repeated
  immutable references by runs; PlaneGatherTable.lean proves exact linkage
  from a table record to its gathered lane. PlaneRecordFields.lean verifies
  record fields and strict chronology.
* **Grouped coverage:** use PlaneBlockOr.lean to establish the union of
  groups in a whole block using shift-and-OR, rather than iterating through
  every group in the final proof.
* **Fuse related tests mathematically:** if two conditions merely demand
  inclusion in the same relation, check their union once. In this problem,
  a zero-charge projection lets any comparison involving a deleted key
  be ruled out immediately. For all retained comparisons, combine the
  required parent relation, active-key diagonal, and covered retained
  queries into a single subset inclusion. The checked route and cardinality
  imply the required bijection, eliminating redundant geometry witnesses.
  See RouteCut.lean, PlaneCutMasks.lean, PlaneZeroGroup.lean and
  PlaneFusedZero.lean. Over 99% of comparison groups have zero charge.
  This is a mathematical simplification, not merely a change of notation.

## Measurements on actual certificate data

All Lean times below are on the research cloud PC, pinned Lean 4.33.1,
not the GitHub runner. CPU and wall measurements differ; do not assume
the runner is equally fast. These are separate benchmarks, not a full
proof runtime or directly comparable to the ordinary C++/Python verifier.

| Check | Earlier | Improved |
|---|---:|---:|
| Full chronological 25-claim sample | 61.522 s wall / 56.340 s CPU | 8.813 s / 7.538 s (cached batch) |
| Whole-table scalar conditions | — | 32,768 groups, 5 conditions each, 5.741 s wall |
| Geometry/scalar/relation bulk check, 4,096 groups | 9.526 s wall / 6.817 s CPU; 601,947 bytes | 7.642 s / 5.155 s; 321,758 bytes (fused) |
| Same phase, 16,384 groups | 22.405 s wall / 16.818 s CPU; 2,600,086 bytes | 12.199 s / 8.704 s; 1,369,263 bytes (fused) |

The 16,384-group fused phase reduced CPU time by 48.25% and source size
by 47.34%. Its measured CPU rate extrapolates to about 16.6 minutes for
the 1.87 million groups, **excluding** data gathering, chronology,
representative coverage, exceptional rules and the final proof. The
complete checker must still be measured end to end. Do not use these
partial timings to assert compliance with the 30-minute limit.

Reproduce the bulk geometry/scalar/relation comparison from the exact
topologically relabeled certificate in this repository using
emit_plane_integrated_bench.py and emit_plane_fused_bench.py with argument
12 or 14, then the pinned Lean runner on PlaneIntegratedBench12.lean /
PlaneFusedBench12.lean (or the corresponding 14 variants).
The logs contain the actual observations. Generated benchmark literals
need not be stored because the scripts regenerate them deterministically.

## What did not work well

* Building 145k separate kernel proof terms, even with individually optimized
  checks, projected to dozens of CPU-hours (roughly 36–68 hours) and about
  1.62 GB of Lean source. Increasing the number of such checks is not the
  solution; the earlier linked prefix remains a valid checkpoint.
* Importing a precomputed explicit *proof object* for each branch was tested
  against the same actual dense ten-node sample. It was 2.57 times slower
  and 53% larger than the packed baseline. Precompute concise exact data,
  rather than huge redundant proof terms.
* A giant unbroken closed computation can exhaust kernel memory even when
  each individual part is simple. Measured nested transpose+route tests hit
  the 2.5 GB local test cap. Normalize intermediate packed tables separately
  and use balanced concatenation of moderate-sized literals.
* A 40,176,211-byte compressed ordinary certificate has a roughly 80.45 MB
  raw hex representation. This can address the input-size budget in
  principle, but does not make the kernel fast automatically. File size,
  peak memory, lookup cost, and arithmetic runtime are different bottlenecks.
* Other local substitutions (alternative lookup tables, common geometry
  tables, native-sized words, recursive proof-object emitters) often saved
  little or were slower. Benchmark an identical actual workload before
  changing the default.
* native_decide would let compiled code do the calculation but trusts
  the compiler. This LTS task permits only the standard three axioms;
  use exact trusted-kernel checks (e.g. decide +kernel with proved
  soundness) and audit the final theorem's axioms. No unchecked inputs.

## Recommended routine for future large certificate problems

1. Independently replay the *entire* ordinary result and eliminate hidden
   oracle assumptions. Preserve the exact graph and verifier.
2. Reassess the mathematical inference: stronger bounds or reusable
   symmetries that remove whole branches are preferable to faster checking
   of unnecessary branches. Retain only root-reachable dependencies.
3. Profile actual dense samples, not toy examples. Separate parsing,
   type checking, bit operations, table gathering, and final proof linkage.
4. Prove a generic exact checker, then benchmark whole-batch bitplanes,
   compact input, and single-induction chronology. Verify all data joins.
5. Test end-to-end with realistic hardware, track wall/CPU, peak RAM,
   file size, permitted axioms and exact statement. Build a safety margin
   under the official timeout. Stop optimizing once submission is ready.

This architecture can apply to finite certificates with repeated local
relations and chronological dependencies beyond selection trees.
Whether the particular strengthened projection or bit-plane construction
is novel in the literature remains to be determined.

### Follow-up: eliminate duplicate normalized data

A further compact linked checker stores a naturally topologically sorted
16-key relation in 120 upper-triangle bits instead of 256 full matrix
bits, plus narrow rank/size/budget and exact ID fields. CompactClaimTable.lean,
CompactRecordFields.lean and CompactLinkedGroup.lean prove decoding and
identity linkage. Sorting target IDs before gathering reduces repeated
lookup runs (3,446 to 1,131 runs on the same 4,096-group sample).

A useful kernel trick is strictNat in StrictPlaneCheck.lean: pattern-match
once on a computed Nat before reusing it, so a large packed intermediate
can be normalized without literally printing a second copy of the number
in source. Its equality to ordinary application is proved by cases. This
enabled one fused exact check of gathered IDs, ranks, budgets, cuts, and
comparison exclusions. The generic soundness theorem uses only the three
permitted axioms.

On the same actual 4,096 zero-charge group sample:
* Original full-record linked checker exceeded the 2.5 GB local test cap.
* Compact, sorted target runs: 23.554 s wall / 18.134 s CPU, 1,186,697 B.
* Combined packed input and transpose: 17.157 s wall / 13.497 s CPU,
  668,002 B.
* Strict normalization boundaries, including complete conditional group
  theorem: 14.917 s wall / 11.754 s CPU, 275,963 B.

This is a 76.75% source reduction from the compact sorted benchmark, and
the theorem links each lane to the actual earlier hard claim. It does not
by itself establish all earlier claims or the final root. A 16,384-group
strict batch exceeded the 2.5 GB local kernel cap: do not simply make
batches larger. Encoding the run tree as a packed integer saves source
but also hit the memory cap at 4,096 groups; explicit balanced run trees
are currently safer.

Two further generic lemmas are verified in Lean. NoLeafOverhead.lean
observes that at positive budget a single forbidden first comparison
already rules out all leaf answers: if a leaf worked, do that comparison
and return the same leaf in either branch. PlaneSegmentUnion.lean uses
segmented doubling OR, guarded by exact parent-ID equality, to combine
variable-length groups without padding every parent's group count up
to a power of two. CompactSegmentParent.lean turns this covered-mask
check into an actual parent proof using earlier claims and (where
appropriate) equivalent twin labels.

The first actual chronological hard parent (six keys, graph node 0) has
now been fully checked with the combined new architecture in
PlaneActualParent3.lean. The four earlier analytic bases, actual group
refutations, segmented union and all incomparable queries were verified;
the theorem uses only the three standard axioms. This establishes
end-to-end correctness for a real parent, rather than only individual
Boolean components. It is not the full 16-key solution proof.

A denser benchmark at the 100,000th group showed why sample selection
matters: 1,024 linked groups checked in 7.645 s wall/6.359 CPU; 4,096
groups from that offset exceeded the local 2.5 GB limit. Do not infer
full-proof runtime from the early 4,096-group sample.

### Factor repeated proof wrappers and derive redundant certificate data
The complete 147,976-claim candidate was reduced from 97.7 MB to 68.2 MB by replacing duplicated per-batch wrapper definitions with a single verified generic batch proof, and deriving charged-group metadata from compact independent encodings. The slim two-batch pilot checked in 11.270 s wall / 9.952 CPU versus 12.949 / 11.371 before; mixed fallback pilot in 6.390 / 5.582 CPU versus 7.853 / 6.694. Full source passed the LTS code linter in 105.297 s (earlier version timed out after 120 s). Kernel checking all data remains unfinished.

### Skip redundant equivalence checking; unify common and rare rules
A direct-coverage theorem proves twin expansion cannot reduce coverage. The actual graph has 76,648 pure-zero parents (1,119,989 groups) for which direct coverage is enough. Separating these into homogeneous batches avoids computing twin equivalences and Boolean matrix products. Actual two-batch pilot 8.864 s wall / 7.611 CPU; same mixed-lane direct checker 10.486/9.491, original 11.270/9.952. Strict delta and gather experiment slightly slower (7.751 CPU); rfl was much slower (16.027 CPU); neither adopted. Separate v3 linter timed out, even though source was close to v2.
A second structural theorem admits charged cuts with a natural topological order, deriving the charge and safe oriented comparisons directly from row/column relations. 5,354/5,382 mixed parents qualify (71,849/72,279 groups), leaving 28 fallback parents. Two actual fused charged batches, 2,040 groups / 228 parents, passed 13.272 wall /11.387 CPU. This reduced the number of expensive miscellaneous batches from 2,138 to 483, and total source to 64.65 MB. Full proof not yet validated.

### Move direct projection steps into the bulk checker
The projection theorem is separable from first-comparison branch coverage. Checking the route, ideal/filter masks, rank and budget/charge in parallel across 1024 states proves each projection from its earlier hard target, with no twin or segment coverage. Actual first 2,048 project nodes passed in 13.370 s wall / 12.210 CPU; measuring the first 128 old per-parent references took 18.258 wall /15.556 CPU. All 12,293 projection nodes now use 13 batches, leaving only 99 miscellaneous batches. Full v5 source 62.05 MB passed LTS code lint in 105.548 s. This is a real substantial saving on the fallback part, not the whole-proof wall time.

### Batch locality and shared constant proofs
Clustering whole parents on target overlap and using 8192-lane batches reduced main-source size 52.15→45.24 MB. Full v6 (54.73 MB) passed code lint84.292s. Actual clustered direct and twin-needed two-batch checks33.829 and50.966 CPU seconds, main-check estimate about74m single core. Initial16384-lane sample no throughput gain. Amortized global-cost cover selected more nodes/groups than baseline; exact geometry key duplicates negligible. FastPlaneRange replaces sixteen comparisons with a unary mask calculation by doubling; DirectFastMasks verifies large diagonal/ascending constants once; CachedTransposeMasks and CachedCoordinateMasks verify route constants once. Cached transpose direct sample30.179CPU vs33.829. Full proof remains unfinished.

# From a multi-day Lean estimate to roughly 49 minutes

Research update, 24 December 2026. This is a practical account of optimizing a large, exact computer-assisted proof for the [eighth of sixteen selection problem](https://lefttosolve.com/cs/p/select-8th-of-16/agent.txt). The methods are not specific to selection: many apply to finite search, graph certificates, proof by exhaustive cases, and reflective checkers generally.

## What we are checking

The task is to rule out every comparison decision tree that selects the eighth smallest of sixteen distinct keys in at most 28 comparisons. A 29-comparison upper bound is already published ([Cremer](https://arxiv.org/abs/2610.18740)).

Our exhaustive partial-order refutation is a DAG of **145,270 inference nodes, 2,706 analytic bases, and 1,869,806 grouped comparison obligations**. An independent ordinary program replayed the complete certificate in about 85–104 seconds. That is not a Lean proof. The remaining challenge is to verify the certificate in Lean's trusted kernel, within Left to Solve's 30-minute limit, without extra axioms or trusting native compilation.

The early formalization elaborated vast numbers of individual proof obligations. Small real samples extrapolated to **36–68 CPU-hours** and approximately 1.62 GB of Lean source. We have changed the certificate and checker architecture, not merely sped up individual Lean tactics. A current, substantially more representative 20-batch sample extrapolates to **48.5 minutes for the main checks**, excluding the exceptional cases, source loading, and final proof assembly. This is an estimate, not a completed full Lean check. The overall proof is still not submission-ready.

## The changes that mattered

### 1. Search outside Lean; verify inside it

The search program generates an exact proof certificate independently. It chooses comparisons, maps between equivalent or stronger partial orders, and projection witnesses. Lean does not need to rediscover those choices. It verifies each explicit witness against a small general soundness theorem.

This is not trusting an external program's result: a wrong witness, missing comparison outcome, or circular dependency has to fail the checker. The checked code uses ordinary kernel reduction and the standard axioms, not `native_decide`.

### 2. Replace a giant chain of proof terms with one induction

All claims live in a chronological immutable table. Every reference must point to a strictly earlier claim with exactly the required parameters (the partial order, selection rank, and remaining budget). A batch proves a set of claims conditional on all their earlier claims. One generic strong-induction theorem then discharges the whole dependency graph.

This avoids separately building and elaborating a large proof object for every inference. See [GlobalProofTree.lean](GlobalProofTree.lean) and [GlobalAutoBatch.lean](GlobalAutoBatch.lean).

### 3. Check thousands of lanes with exact bitwise arithmetic

Pack thousands of records into **bitplanes**. Instead of storing the bits of one record next to each other, place the first bit of every record in a contiguous plane, followed by the second bit of every record, and so on. A large natural-number AND, OR, XOR, or shift then evaluates thousands of corresponding Boolean conditions simultaneously.

For arithmetic, prove that the packed comparison, addition, and population-count operations recover the correct result in every lane. For permutations, supply a small switching-network witness and verify that the resulting lane/vertex mapping is a bijection. The kernel handles the packed natural-number operations; the generic extraction theorems connect those computations to the mathematics.

This is exact integer arithmetic, not a hash or probabilistic check. See [PlaneScalar.lean](PlaneScalar.lean), [PlaneAdd.lean](PlaneAdd.lean), [PlaneRoute.lean](PlaneRoute.lean), and [PlaneVertexSound.lean](PlaneVertexSound.lean).

### 4. Combine conditions and remove redundant proof work

In the selection proof, a single verified containment of relations can establish the validity of a whole group of comparisons. Combine compatible conditions into the same subset test. Derive the set of covered comparisons from the already-checked target relation rather than transmitting and checking a redundant list.

Natural topological orderings let us store only the 120 possible strict upper-triangle relation bits of a 16-key poset, rather than an unrestricted 256-bit matrix. A checked decoder recovers the full relation. When a proof can use direct coverage, omit the more expensive check of equivalent vertices. For cases that genuinely need equivalence, keep the general theorem and checker. This separates common cheap cases from rare expensive ones.

See [CompactClaimTable.lean](CompactClaimTable.lean), [PlaneFusedZero.lean](PlaneFusedZero.lean), [DirectAutoCoverage.lean](DirectAutoCoverage.lean), and [AutoCoverage.lean](AutoCoverage.lean).

### 5. Share data and prove reusable transformations once

The same target state may be referenced many times. Store its claim once, then reference it by ID. Represent repeated references as runs. Cluster batches to reuse the same target records and reduce the amount of data gathering. Instead of recomputing giant masks, verify common constant masks once and reuse them.

An especially useful recent change was **locality-aware gathering**. Since reference IDs are sorted, references into one 256-record table block can share the block lookup rather than repeatedly walking the whole immutable tree. The generalized theorem proves this local gather is exactly equivalent to the old gather, even when a supplied block label is wrong (the accessor falls back to the original exact lookup).

See [BlockLocalGather.lean](BlockLocalGather.lean), [CachedTransposeMasks.lean](CachedTransposeMasks.lean), and [BLOCK-GATHER.md](BLOCK-GATHER.md).

### 6. Force expensive reductions once; control memory

In Lean, naive repetition of a definition containing expensive arithmetic can cause the kernel to normalize it more than once. Insert explicit normalization boundaries where needed (a proved `strictNat` wrapper), and share common intermediates, especially large bit masks. This is a definitional-equality optimization, not a change to the result or trust assumptions.

Batch width matters. Very small batches repeat overhead. Extremely wide batches inflate peak memory. The current main checker uses 8,192 lanes. The larger real samples initially hit the local 6 GB cap with default asynchronous elaboration; ordinary synchronous elaboration (`set_option Elab.async false`) allowed them to pass with roughly 3.77–4.18 million KiB peak RSS. One giant aggregate Boolean theorem was killed at about 7.54 million KiB, so do not assume that larger is always faster.

See [StrictPlaneCheck.lean](StrictPlaneCheck.lean), [GlobalSharedRectBatch.lean](GlobalSharedRectBatch.lean), and [BLOCK-GATHER.md](BLOCK-GATHER.md).

## Measured developments

All times here are from the same research cloud environment using pinned Lean 4.33.1, rather than Left to Solve's runner. The samples verify real certificate data. They measure different phases, so the rows should **not** be multiplied together to calculate a total speedup.

| Benchmark | Before | After |
|---|---:|---:|
| Complete chronological 25-claim sample (CPU) | 56.340 s | 7.538 s |
| Packed geometry/scalar/relation phase, 16,384 groups (CPU) | 16.818 s | 8.704 s |
| Source for that 16,384-group phase | 2.60 MB | 1.37 MB |
| Direct projection: 128 old separate references vs 2,048 bulk references (CPU) | 15.556 s for 128 | 12.210 s for 2,048 |
| Real direct-coverage batches, 16,377 groups (CPU) | 27.058 s | 20.927 s |
| Real equivalent-vertex batches, 16,384 groups (CPU) | 37.427 s | 27.804 s |

The latest wider sample is less sensitive to cherry-picking. Twelve direct batches from throughout the actual graph took 151.571 CPU seconds; eight equivalent-vertex batches took 113.863 CPU seconds. With 137 direct and 83 equivalent-vertex batches in the full graph, the rate projects to

`137 × 151.571 / 12 + 83 × 113.863 / 8 ≈ 2,912 seconds (48.5 minutes)`

for the main grouped checks. Other proof steps and final assembly add time. The best assembled candidate so far is 54.73 MB (down from the early 1.62 GB projection); it passed the official source linter, but not yet a complete kernel check. The new locality-aware checker has been verified on the samples and not yet adopted into a fully checked submission.

## Things worth avoiding

- Don't optimize a search algorithm inside the proof assistant when a simpler, sound certificate checker is possible.
- Don't replace exact checking with native evaluation, additional axioms, or an unverified external oracle.
- Don't assume fewer source lines means faster kernel checking. Compact explicit proof objects, sparse route encodings, literal run trees, and aggressive fusion have all had cases where they made checking slower.
- Don't assume a large number of removed individual comparisons means the proof is much shorter. Many comparisons were already bundled into one group. Astra's verified extremal-row argument eliminated over 87,000 individual obligations in a screen, but only 2,743 whole grouped checks. Its stronger antichain-interval potential can refute states the previous bound cannot; it nevertheless closed no additional entire parent states in this particular proof graph.
- Don't use the fastest small sample as the whole-proof estimate. Test a stratified sample, monitor peak memory, and report what the timed portion excludes.

## Reproduction and further reading

The research branch includes the exact certificate, independent ordinary checker, generators, verified generic Lean modules, and benchmark logs. Start with [STATUS.md](STATUS.md), the detailed [LEAN-CHECKER-STRATEGIES.md](LEAN-CHECKER-STRATEGIES.md), [BLOCK-GATHER.md](BLOCK-GATHER.md), and [EXACT-CANDIDATE-MANIFEST.md](EXACT-CANDIDATE-MANIFEST.md). The broader synchronous sample can be generated with `emit_stratified_block_pilot.py`; it selects fixed strata across the actual graph.

The main lesson is to engineer a proof checker like an efficient program, **while verifying the connection to the mathematical problem**. The biggest remaining opportunity is reducing the number of obligations mathematically, rather than trying endlessly to micro-optimize the same case analysis.

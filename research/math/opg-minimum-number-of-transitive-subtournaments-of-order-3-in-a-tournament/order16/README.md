# Order 16: exact local profile quotient (partial, NOT a proof of ν(16)=35)

The parent archive proves ν(12)=18, ν(13)=22, ν(14)=26, ν(15)=30 by ordinary exact finite certificates. Yuster's full conjecture remains open. This folder records a validated, much smaller **order-16 local allocation problem**, not a new global lower bound.

## Strategic shared vertices and local allocation

Take any vertex x, then choose a transitive dominating triple S0 of the remaining 15 by the order-15 lemma. Set S=S0∪{x}. No private vertex outside S beats every member of S0. Apply the order-12 near-Latin theorem to the complement: three private K4 groups, 16 edge-disjoint transversal triples, at most one cyclic. Add S to each group, yielding three K8s sharing six edges (internal to S). The old transversals use none of the local edges.

For a local K8, p(M) is the maximum size of an arc-disjoint TT3 packing allowing only shared edges in M, so a profile has 64 entries. For three profiles p,q,r the optimal local packing is max over all partitions A⊔B⊔C=E(S) of p(A)+q(B)+r(C). There are 3^6=729 assignments; unused edges can be allocated arbitrarily. If zero old Latin triples are cyclic, 19 local triples suffice; with one cyclic, 20 suffice.

## Local profiles: two independently implemented exact algorithms

Fix S0=(4,5,6) transitively oriented; shared vertex 7 has eight possible orientations against S0. Each private vertex has 14 possible four-bit rows into S (exclude two rows beating all of S0). Permuting the private vertices preserves capacities. Sort their rows: C(17,4)=2380 multisets ×64 private orientations = **152,320 representatives per shared pattern**, 1,218,560 total. Duplicates from identical rows are harmless.

Two independent algorithms enumerate all 231,577 unoriented edge-disjoint packing shapes, including empty:
* Direct: descending-size pack masks and integer transitivity tests on each orientation.
* Bitset: independent outdegree-two transitivity predicate, truth tables over all row-sorted local orientations, intersections over packing shapes, unions, then subset/count closure.

All **77,987,840 capacity entries** (1,218,560 ×64) agree byte-for-byte. Counts of distinct profiles: 3544, 3515, 3440, 3467, 3313, 3420, 3317, 3422. Baseline p(empty) is always 4, 5 or 6; among row-sorted representatives, 4 occurs 192 times, 5 occurs 6,651 times, 6 occurs 145,477 times in each pattern. These are enumeration counts, not frequencies of labeled tournaments.

Identical pattern-0 workload, same 152,320 orientations and identical capacity bytes and histogram, AMD EPYC 9V74: direct 9.2940 CPU seconds, bitset 0.7881 CPU seconds, **11.79× faster**. See results/local8-benchmark.log and local8-sha256.txt.

A useful explanation of baseline six: a local triple without a shared edge uses at least one private edge. Write x for private-only triples and y for triples with two private and one shared vertex. Then 3x+y≤6. If x+y=6 (or even 5), x=0. Saturating the six private edges is exactly a **proper list edge-coloring of K4 with four colors**: color a private pair with a shared vertex forming TT3 with that pair. Same-color pairs must form a matching. Just 96 proper four-colorings of all six pair edges (432 proper colorings of five-edge subsets). This interpretation extends to general private/shared sizes at saturation.

## Exact quotient: 226 billion sorted profile triples

Sort groups only by baseline values. Within equal baselines retain all ordered choices, so counts refer to distinct profile tuples, not labeled tournaments or probabilities of global success. Two exact independent algorithms:

1. Split profile domains recursively on a capacity entry. Componentwise minimum/maximum over each domain gives lower/upper feasible totals over all assignments; certify whole rectangular products at once or split. Every failing rectangle stores a componentwise upper bound whose 729-assignment maximum is below target.
2. For each ordered pair p,q with p(empty)≤q(empty), allow third profiles with r(empty)≥q(empty). Use the pointwise minimum of permitted third profiles; any allocation reaching target rejects the pair from further failure testing. Otherwise compute exact ceiling on every r(C) by maximizing p(A)+q(B) over complementary allocations; intersect bitsets of third profiles satisfying all ceilings. This is max-plus elimination and exact bitset dominance, not checking each tuple individually.

Identical counts in all eight patterns at both targets:

| Local target | Passing tuples | Failing tuples | Total |
|---|---:|---:|---:|
|19|226,319,477,589|895,090|226,320,372,679|
|20|226,290,704,735|29,667,944|226,320,372,679|

**99.9996045%** and **99.9868912%** of the respective normalized profile tuples already suffice without repair. This does NOT imply the same fraction of order-16 tournaments is resolved.

For pattern 0 target19, the independent pair algorithm eliminates 10,742,874 of 10,744,361 pairs (99.98616%) before expensive third-profile intersection. Only 1,487 need bitsets, covering the same 31,671,763,616 total profile tuples in 0.111 seconds wall time. Target20 takes 0.611 seconds for the same-sized quotient. Independent rectangle classification takes about 0.5/4.5 seconds sequentially (times vary with concurrency). No global tournament enumeration.

The exact rectangles establish that for target19, **at least two local groups must have baseline ≤5** in every failing tuple, all eight patterns. For target20 and patterns 2 or5, all three baselines equal six suffice. Source/verify16.py checks every rectangle's allocation maximum and baseline implication, matches independent counts, and verifies baseline-sorted domain totals. Replay regenerates all data (clean replay 90.092 seconds). The reusable arithmetic and max-plus/rectangle pruning implications are also kernel-checked in formal/ProfilePruning.lean (standard axioms). Profile enumeration is ordinary exact computation, not fully formalized.

## Remaining obstacle and bounded experiments

The failing profiles still represent many actual orientations and are NOT eliminated. Four attacks on normalized xor, zero-old-cycle, shared-pattern-0 timed out at 180s (704, 678, 598, 630 valid repair templates respectively; no UNSAT certificate). Alternatives: direct exact capacity constraints, low-baseline restriction plus allocating unused shared edges, same-side cross repairs, exact failure-rectangle cuts. Exploratory banks are not complete solutions.

When removing exactly one old transversal in the zero-cycle case, each new cross triple other than that original transversal must attach one released cross edge to one member of S. If both private endpoints have the same orientation toward that shared vertex, the new triple is transitive regardless of cross-edge direction. This removes reliance on the 48 old cross-edge bits for such repairs. In a deliberately biased sample of 100 failing local-profile cases (two weak minimal-profile witnesses plus random third), each had both an all-six-old-directions repair and one same-side repair. Not a representative sample or a universal result; some actual SAT countermodels required removing two old transversals.

32 normalized cases (eight distinguished S patterns ×two Latin forms ×two old-cycle counts, without further collapse) require substantially better structural control for a reasonable complete campaign. We retain exact local quotient and useful pruning, but do not claim order16 solved. No priority claim: Yuster's primary paper and Open Problem Garden consulted, existing LTS work earlier reviewed; live desk degraded.

## Replay

Run bash replay.sh from this directory, with g++, Python 3 and numpy. Regenerates tables twice, compares every vector, independently computes counts and checks rectangles. Parent n12 and n15 domination results are needed for the conditional application to n16, not for arithmetic counts. Optional exploratory CEGIS sources use PySAT and compiled repair shared libraries; not in exact replay. Run Lean 4.33.1 with pinned Mathlib for formal/ProfilePruning.lean.

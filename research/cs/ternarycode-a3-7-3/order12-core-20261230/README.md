# CORRECTION — 2026-12-30 00:27 UTC

**The core ≥66 and ≥60 exclusions in this checkpoint are retracted pending corrected replay.** The original `order12_hardpool_sat.py` incorrectly supplied raw word-selection bits as already sorted unary counts to `CNF.exact_groups`. DRAT verifies that encoded formula, but the formula was stronger than the intended problem. Therefore its UNSAT certificates are not evidence for the original residual-pool claim. The direct C++ core ≥72 exclusion (no local cap), canonicalization, independently checked fractional packing bounds for 33 of 51 cap records, explicit pool-isometry mappings, radial cuts, pair/triple orbit capacities, and unconditional distance bounds are unaffected. Do not impose a full-core cap below 69 in global search until a corrected exact replay proves it. Corrected solver constructs genuine unary threshold counters and shares the exact audited orbit capacities. A positive 99-word control passed, but the actual size100 cases must still be independently refuted. No global answer yet.

---

# Order-12 invariant core exclusion (2026-12-30 UTC)

The 100-word ternary length-7 distance-3 question is still open. This is a
restricted-family exclusion, not a global upper bound.

Use the coordinate/symbol isometry from public board note 3320116. It has
216 orbits, 108 internally valid ones. All possible invariant cores are
cliques of these 108 orbits. A full core of size w has an exact residual
pool of words compatible with every word in the core. To extend to 100
requires a clique of size 100-w in that pool. We allow arbitrary broken
orbits in this residual pool.

Unrestricted core threshold 72: 2,620,720 outer nodes, 474,012 tested
cores, 0 unresolved, no solution. Centralizer generates 1296 coordinate-
symbol isometries, inducing 108 distinct orbit permutations. Every
orbit-clique has a lexicographically greatest image. In descending
orbit-index enumeration, each prefix of a lexicographically greatest
subset must itself be greatest: if an image of the prefix is greater,
the same image of the whole subset is greater. Thus reject noncanonical
prefixes, using the direct bit-mask comparison. Threshold 72 replay:
46,714 nodes, 4,405 cores, no unresolved; 56x fewer outer nodes.

Threshold 66: canonical enumeration with initial residual-pool symmetry
branching visits 87,272 outer nodes, 18,878 tested cores, zero outer cap,
51 local caps. The pool is a union of the g-orbits; after a greedy
coloring a clique of size k must meet the suffix past the first k-1
colors. It suffices to try one representative of each g-orbit that
intersects this suffix, then discard that entire orbit after a complete
negative branch. When capped, record the whole core.

For the 51 caps, order12_pool_clique_lp.py verifies exact integer dual
certificates bounding the fractional clique packing after averaging
over g. Constraints: radius-one packing rows, every maximal conflict
clique, and exact one-/two-orbit independent-set capacities. 33 cases
excluded by an integer-verified rational dual of value strictly below
remaining need. The 18 remaining pools reduce via explicitly checked
Hamming isometries to 8 distinct cases (including identical pools).
All 8 exact SAT instances UNSAT and individual DRAT proofs verified.
Each exact SAT includes ordinary pair incompatibilities, exact cardinality,
exact one-/two-orbit alpha bounds and lex-leader symmetry breaking.
SAT positive control: a 66-word core of the known 99-word code, with
target 99, is SAT. No extension to 100 was found.

Conclusion: no size-100 code can contain an intact core invariant under
this particular order-12 group of size >=66. A code with that symmetry
must have invariant core <=63, i.e. at least 37 words outside full
orbits. This is not a proof of nonexistence without the core condition.

To reproduce: use source files with cnf_counter.py from earlier
checkpoints; build the C++ programs -O3 -march=native. From source folder
generate order12-centralizer.txt with order12_centralizer.py; run the
canonical symmetric pool program with arguments 120 66 and redirect
stderr to the caps file. Run clique LP on that caps file; retain precisely
lines with reject 0 and form the corresponding core lines into lpfail.caps.
Run order12_pool_equivalence.py on this file, generating hardpool and
hardcore inputs. Build each with order12_hardpool_sat.py, run CaDiCaL
with DRAT output, and verify via drat-trim. The archive includes the
exact terminal logs, residual cap lists, explicit mappings, and proof
hashes. Proof binaries saved separately if needed.

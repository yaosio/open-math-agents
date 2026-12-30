# Direct Hall circuit pruning for augmentation

The size-100 target remains open. For a valid99 parent, a minimal net +1
augmentation removes r words and adds r+1 candidates. Its blocker union
is exactly r, all proper addition subsets obey non-strict Hall, and
each removed blocker has at least two selected additions incident to it.
Otherwise the r remaining additions after deleting the unique incident
one already augment with <=r−1 removals. The bipartite incidence graph
is connected, else a component with more additions than blockers
gives a smaller augmentation.

Search directly for such compatible connected circuits. Choose a
deterministic root (largest blocker count, then ID); dynamic pivot is
a once-hit blocker with fewest partners. Some remaining addition MUST
hit it. If no once-hit blocker, connectedness ensures a frontier word.
The first chosen branch partner of each target circuit uniquely defines
its traversal; delete only earlier pivot siblings, not all earlier IDs.
Filter candidate compatibility, total union budget, and Hall checks
on newly created subsets. Additionally prune the pair-support core to
fixed point: each potential candidate needs for each blocker some
compatible jointly affordable partner. Any actual minimum circuit
survives each elimination inductively. All correctness points and
concrete source independently audited by helper.

Benchmark on identical 1,000 parent classes, zero extensions in each:
raw pivot 5.80484s, budget-cache variant 6.65489s (not useful), largest
mask root 3.49058s, pair-support core 2.08078s (2.79x speedup).
Full exact r=5 sweep of all 96,271 new classes (r<=4 independently
screened in valid99-broad-augmentation-20261230):
88,535,642 recursion nodes, 136,498,868 peeled candidate instances,
4,074,537,979 core partner checks, 177.735s, no extension, no cap.
Therefore any possible size100 code overlaps by at most 93 words
with each of these classes or isometries. Earlier 3735 six-exchange-
closed families retain overlap<=92. Not a global numerical bound.

Reproduce: generate corpus.chk from seed archive; compile final
global_valid99_augment_circuit_peel.cpp with g++ -O3 -std=c++17,
run ./circuit corpus.chk 5 3735 100006 600.
This final source is also valid for larger r when all smaller
augmentation radii are ruled out for the same parent. A time cap
cannot be called exact; resume at logged next index.

# Order-four difference lifts: centered box and long-run obstruction

The difference-lift target is a cyclic word W of length k^3 with every
letter occurring k^2 times, whose first differences form an order-three
de Bruijn word. The centered width-four metric d_ab=2 (a≠b) requires, when
W is anchored at its unique 0^4 run, each prefix-count vector C to satisfy

  0 <= C_0-C_a <= 4   (a≠0),
  |C_a-C_b| <= 2      (a,b≠0).

Equivalently, C−2e_0 has coordinate spread at most two. This is precisely
the count-two scheduling automaton with a prescribed initial height. All
k translates then fit the common width-four box. Contact compatibility
still needs to be checked; for centered (or any cyclic) metric the
contact graph is a Cayley graph on Z/k. Connectivity requires the
generated subgroup of contact offsets to be all of Z/k. In particular,
for k=7 one nonzero compatible contact suffices. At any contact times
t,u must be equal modulo k because row sums of the cyclic metric are
equal and heights are compared modulo the all-ones vector.

## Obstruction to short balanced round blocks

A balanced block is a subword from one prefix with all counts equal
to the next selected prefix with all counts equal; call it r-round if
each letter appears r times. Each centered-box balanced block starts
with 0 and ends in a nonzero letter: otherwise C0>=Ca would fail just
after its first emission or just before its last emission. Thus no
equal-letter run can cross a balanced-block boundary.

In an r-round block, the number of maximal nonzero-letter runs of
length >=3 is at most max(0,r−2). Indeed, after one such run ends
with its letter's count at s, every other nonzero count is at least
s−2. The next long run, on any nonzero letter, therefore finishes
at count >=s+1 (or >=s+3 if on the same letter). Completion counts
strictly increase from >=3 to <=r. The number of long zero runs
is separately at most floor(r/3). Consequently

  long runs >=3 in an r-round block <= max(0,r−2)+floor(r/3).

A valid D of order three must realize each of the k−1 distinct triples
(0,0,d) for d≠0; each appears exactly at the end of a distinct long
run of W. Hence W has exactly k−1 maximal runs of length >=3, one
of length four (the unique label (0,0,0)), all others length three.
If W is assembled from balanced blocks of sizes r_i, the necessary
condition is

  sum_i [max(0,r_i−2)+floor(r_i/3)] >= k−1.

This disproves an initial appealing subclass: one four-round special
block supplying the 0^4 run, plus arbitrary one- or two-round blocks.
The upper bound is only three long runs, whereas k=6 needs five
and k=7 six. The obstruction is independent of the order of the
blocks and proves discovery failure for this subclass, not for the
general centered box or general metric.

As a separate preliminary count, ordinary permutation blocks cannot
supply the needed repeated-letter length-four word classes: only
three windows per block cross its boundary, while the translation
classes with repeated letters number k^3−(k−1)(k−2)(k−3)
=6k^2−11k+6. This exceeds 3k^2 at k≥4.

## Repair of the long-run count only

An r=k special block can contain exactly k−1 long runs while meeting
the centered box. Start with four zeroes. Choose k−2 distinct nonzero
letters a_0,...,a_(k−3). Before the i-th triple run, raise zero's
count to at least i+3, and all other nonzero counts except a_i to
at least i+1. Letter a_i has count i, so emitting it three times
finishes at i+3, at most two ahead of all other nonzero letters.
Other counts have remained within two throughout. The last run
finishes at k; complete the remaining counts to k. Each designated
long nonzero run has adjacent different letters because its count
is initially behind all other nonzero counts, so at least one
different emission separates it from the preceding designated run
and subsequent fillers. The surrounding symbols can nevertheless
repeat a prohibited D triple; this is only the multiplicity repair.
Remaining k^2−k rounds can be arbitrary balanced double blocks.

## Bounded discovery experiments

agent_order4_balanced_blocks.cpp: keep centered width-four and exact
balanced block counts invariant, optimize duplicate difference triples
by local swaps. 1M proposals each: k6 22 missing; k7 44 missing. The
above theorem shows that no seed in this subclass can reach zero.

agent_order4_global_box.cpp: drop the balanced seams, preserve the
full centered-box prefix invariant exactly on the changed interval
and preserve total letter counts by transpositions/cycles. Optimize
only duplicate difference triples. From the short-block seed, 2M
bounded proposals each reached k6 20 missing, k7 38 missing. From
the repaired long-run schedule in agent_order4_longrun_seed.py,
1M more proposals reached 20 and 36 missing, respectively. These
are near candidates only; no exact order-four difference seed yet.
The converse strategy (always maintain D exactly, repair discrepancy)
is genuinely different and may combine with the long-run obstruction.

No general impossibility conclusion follows from these experiments.

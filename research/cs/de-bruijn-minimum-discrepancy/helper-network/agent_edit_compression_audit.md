# First/last occurrence compression for bounded substitutions

Independent proof audit: **sound for at most d unrestricted single-coordinate
substitutions and the free predicate**, including d=0 and empty words.
It does not by itself preserve modular gap/mean of the compressed word.

Let w be a word over a fixed K-letter alphabet, with substitution budget
d≥0. Mark first and last d+1 occurrences of each symbol (if there are
fewer, mark all). Keep all marked positions. For every gap between
successive marked positions, retain any min(d,gap length) positions,
and delete other positions. Call the retained word w'.

## Proof via a common ordered skeleton

Every unmarked occurrence of a symbol a has d+1 marked a's *strictly*
before it and d+1 marked a's *strictly* after it. After at most d
substitutions, at least one of each remains unchanged. In particular:

- an unmarked position that retains its original symbol is neither the
  first nor the last surviving occurrence of that symbol;
- removing all such unmarked positions cannot alter support or the
  existence of a before-b relation for any symbols (including a=b,
  where this means two occurrences). Explicitly, any pair witness can
  use first a and last b instead;
- this remains true in w' because all marked positions were retained.

Given any ≤d substitutions of w, consolidate repeated edits to the same
coordinate to their final value. Carry all edits of marked positions
identically into w'. In a gap with m unmarked edits, m≤d and m≤gap length,
so at least m positions of the gap were retained. Map the edits to
distinct retained positions in increasing order, preserving their
sequence of **output symbols**. If a target equals the source symbol
at its representative, this is a conceptual no-op; the actual number
of substitutions is still ≤d.

The ordered skeleton in each resulting word consists of (i) every
marked position, with its edited or unchanged value, and (ii) the
output at every selected unmarked edit position, including conceptual
no-op representatives. These two skeletons are the identical ordered
symbol sequence: order is preserved within each gap and the edit
outputs of marked positions agree. Every other position retained in
either full edited word is an unchanged unmarked symbol, whose
earlier and later surviving marked occurrences remain in the skeleton.
Consequently support and the relative ordering of every first and
last occurrence are exactly the same in the two words.

Conversely, lift each actual substitution of w' to its original
retained position in w. The same skeleton argument applies to all
additional deleted positions, which are unchanged unmarked symbols
sandwiched between surviving marked occurrences. Thus this direction
preserves all output targets and even the exact original source/target
of each actual substitution.

The free predicate is whether for every missing a, some a−1 precedes
some a+1. It depends solely on support and order of first occurrence
of a−1 versus last occurrence of a+1 (with strict order), hence is
preserved. This proves both directions of feasibility.

The proof actually preserves the complete length-at-most-two
scattered subword language and all relative first/last endpoint order
types. It does NOT claim arbitrary length-three subword support.
The existential equivalence also holds if the acceptance predicate
is any function solely of these endpoint/support data.

## Length

There are at most M=2K(d+1) distinct marked positions. Even allowing
both exterior gaps, retain at most M+d(M+1), hence

    |w'| ≤ 2K(d+1)^2+d.

For a nonempty word, its first and last positions are always marked,
and the two exterior gaps are empty. Then the sharper bound is
M+d(M−1)≤2K(d+1)^2−d. For d=0 this retains only the first and
last occurrence of each symbol. Empty words are unchanged.

The argument uses a fixed alphabet and ordinary substitutions, not
insertions/deletions or weighted source-dependent edit costs. Repeated
edits can be consolidated without increasing the budget.

## Optional source-preserving strengthening

The basic gap mapping need not preserve the *source* symbol of an
unmarked substitution (and may use a no-op). Therefore it does
not preserve an exact count of actual substitutions, source-specific
permissions, or the additive change of letter sum/gap. The original
word's total length and total letter sum may also change during
compression. Do not use this theorem alone for gap-colored constant
mean, affine reservation, or normalized-rare-head assertions.

If source-dependent edit deltas matter, keep a stronger subsequence
representative in each gap. Starting from the beginning of the gap,
recursively retain the earliest occurrence of every possible next
symbol, stopping after depth d. Every source subsequence of length
≤d present in that gap then has its greedy earliest embedding among
the retained positions: induction on its length proves this. The
number of retained positions is at most Σ_{i=1}^d K^i per gap
(possibly many duplicate positions, only count once).

Now map the original unmarked edits using the retained greedy
embedding of their **ordered sequence of source symbols**, and
preserve their corresponding output symbols. The same skeleton proof
works, and every actual substitution has the same source and target
in both words. This preserves exact edit count, additive letter
sum delta, any source-target-dependent costs or allowed pairs, and
the support/precedence endpoint predicates simultaneously. The total
gap of the base compressed word may still differ from the original,
but that fixed difference is separately computable.

For a single edit d=1, simply retain one occurrence of each present
source symbol per gap. For d>1 arbitrary d copies per source symbol
are not enough to preserve their **relative order**; earliest
subsequence embeddings avoid this gap.

## Additional exact invariants and replay

For any e≤d, the entire set of support/precedence relation states
reachable under ≤e edits is identical before and after compression.
Consequently minimum substitution distance to any predicate depending
only on these relation states is preserved when truncated at d.

Also the per-symbol count truncated at d+2 is exactly preserved. If a
symbol has an unmarked original occurrence, its first/last d+1 marked
sets are disjoint, so at least d+2 unchanged marked occurrences survive
in both outputs after ≤d edits. If it has no unmarked original
occurrence, every output occurrence of that symbol lies in the common
skeleton and its exact count agrees. This preserves singleton and
other small-count threshold conditions without preserving entire
histograms.

For source-preserving d=2, first and last occurrence of each symbol
*within each gap* suffice in place of the general subsequence tree:
every occurring ordered pair of source letters has its first/last
witness inside these ≤2K positions. For d=1 one occurrence per
symbol suffices.

Independent randomized direct transport test
agent_edit_compression_audit.py (5,000 trials, both directions,
basic and source-preserving variants) passed exact relation comparisons.
The basic compression strictly decreased length in 3,125 trials.
This is a falsification check in addition to, not a replacement for,
the universal skeleton proof.

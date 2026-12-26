# Checksum-normalized forced-orbit matching

New **kernel-verified** primitives:
* `CenteredChecksum.unique_phase`: an integer twisted-difference
  necklace of total sum -1 has exactly one cyclic rotation whose
  position-weighted sum is zero modulo its length. Compute this phase
  directly; no lexicographic rotation search.
* `FreeHeadCriterion.free_cons_iff`: adding one head letter repairs
  exactly its own bad missing letter and, when the following letter
  is present, the next bad missing letter.
* `FreeHeadSmallWitness.four/five`: for five symbols, any subsequence
  of four or five runs (adjacent letters distinct) containing a
  nonadjacent pair of cyclic alphabet symbols admits a free head.
  These are small exact finite Lean proofs (standard axioms, no
  native_decide), not an enumeration of long words.

## Why the checksum identifies a useful canonical phase

For a ternary representative over 0,1,2, take the ordinary integer
twisted differences: delta_0=w_last-w_0-1 and delta_i=w_(i-1)-w_i.
Their sum is -1. Centering each residue modulo 5 in [-2,2] yields
the original differences except when delta_0=-3, which becomes +2.
Thus the centered difference sum of a forced orbit is either -1
or +4. In the latter case, choose a 2 entry whose -3 lift starts
a legitimate ternary representative. All such choices can be checked
on the difference necklace; each restores integer sum -1.

For d with integer sum -1, the weighted checksum of its rotation by
r equals weighted(d)+r modulo N. This follows by writing d=A++B:
weighted(B++A)-weighted(A++B)=N*sum(A)-len(A)*sum(d).
The zero-checksum rotation is therefore unique. The rotated
integer state is a rotation of the ternary representative with one
wrapped prefix incremented by 1. Its entries lie in [0,3]. The zero
checksum means that its integer sum is a multiple of N (indeed the
weighted difference sum equals sum(w)-N*w_last). Translate the
integer state so its mean is 1. Then it lies in [0,3] or [-1,2]
(or is constant 1), and its sum is N.

## Ordinary polynomial exceptional-family reduction

For such a mean-balanced representative, **if no change of its head
can make the orbit free, its twisted-difference necklace has at most
six nonzero entries.** This is an ordinary argument using the Lean
primitives above; the complete composed theorem is not yet in Lean.

Proof: compress adjacent equal tail letters to their runs. If the
tail has four or more runs and any nonadjacent cyclic-symbol pair,
choose its first four runs. If those already contain a nonadjacent
pair, the verified four-run lemma gives a repairing head. Otherwise
the four runs alternate between exactly two adjacent letters. If
any other symbol occurs in the tail, take its first subsequent run:
the resulting five-run subsequence has a nonadjacent pair (the
5-cycle has no three-clique). The verified five-run lemma gives a
repair. Such witnesses lift to the full tail by order-preserving
subsequence embedding. Hence a tail with no repair either has at
most three runs, or uses just two adjacent cyclic letters.

In the first case, at most two internal tail changes and two
head/end boundaries give at most four nonzero twisted differences.
For an adjacent-symbol pair in the mean-balanced integer range,
the two symbols are adjacent integers: -1 and 3 cannot both occur
because the range width is <=3. Both lie on the same side of the
mean 1 or one equals 1. Since the single head deviation has magnitude
at most 2, at most two tail letters can differ from 1 if the pair
contains 1; if both are strictly on one side, the tail has length
at most two. Two isolated tail deviations create at most four internal
tail changes, plus two head/end boundaries. So there are at most six
nonzero differences in every no-repair case. The number of possible
exceptional necklaces is bounded by
sum_{j<=6} binomial(N,j)*4^j, a polynomial rather than 3^N.
This bounds **absence of any helper at the chosen phase only**, not
the number of conflicts between helpers chosen for different orbits.

## Exact matching experiments

Enumerate only ternary representatives, use integer-lifted zero
checksum phases, and connect each forced orbit to each free orbit
obtainable by changing that phase's head. Exact augmenting-path
matching gives distinct free helpers to almost all forced orbits.
For N=12: 177,142 forced orbits (including pure), 259,582 possible
helpers, 177,012 matched, 130 unmatched in 16.27 seconds. That's
99.9266% matched; the remaining necklaces have at most seven
nonzero entries in this instance. N=6..12 data is in
db_lifted_checksum_matching.log. The polynomial bound on *matching
failures* is not yet established; Hall conflicts may be more complex
than the no-head cases proved above.

The matching-first forest experiment reuses a small connected seed
from an existing exact witness (core, exceptional paths and boundary),
then fixes the matched helper relative depths and grows via exact
ordinary star contacts. At N=9, seed 4696 nodes, 5189 remaining forced
orbits, greedy found 5157 additional forced (32 unresolved); simple
expansion into unused free neighbors did not remove those remaining
conflicts. This is not a solution or a claim of an independent
construction. Keep it distinct from the full N9 proof already archived.

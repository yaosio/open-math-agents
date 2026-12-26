# A connected all-order five-letter star-reservation hub

This is an ordinary mathematical lemma, not yet a Lean proof of H4.

Let a word be free if each alphabet residue c modulo 5 is either
present or has a witness c-1 occurring before c+1. For N >= 8 let

    U_N = { (3,T) : T in {0,1,2,3}^{N-1}, T has at least
                    two occurrences of each 0,1,2 }.

Every U_N word is free: only 4 can be missing and the head 3
precedes a 0. Each oriented word in U_N admits the star gap
(sum(w)-N) mod 5 without conflicting with *any* normalized
rare-head reservation (apart from a deliberately promoted exception,
which must be disjoint from the hub or separately accounted for).
Here is a proof that does not enumerate phases.

Write a nontrivial twisted rotation of w as (a,S,P+1), where
w=(P,a,S), P begins with 3, and addition by 1 is modulo 5.
If a is not unique, this orientation is not a rare-head reservation.
If a is unique, its tail (S,P+1) is already free:

* 4 occurs, since P starts with 3.
* If 0 is absent, S has no 0; because 0 occurs twice originally,
  P contains a 0. Its shifted value 1 follows the shifted initial 4,
  witnessing the absent 0.
* If c=1,2,3 is absent, S contains no c and P contains no c-1.
  Some c-1 lies in S (it occurs at least twice originally, so it
  cannot be entirely the removed head a). Some c lies in P
  (for c=1,2 use its two occurrences; for c=3 use the original
  first letter). The former c-1 precedes the latter shifted
  c+1, witnessing missing c.

Translations preserve freeness, so replacing the head of such a
rotation cannot make the word nonfree. These orientations therefore
have no private rare-head reservation.

At the original orientation, if 3 is repeated, there is no rare head.
Otherwise T contains 0,1,2 each twice and no other letters. Test a
translated word against the normalized source intervals [-1,2] and
[0,3]. Translations by 2,3 cannot fit the tail in either interval.
Translation by 1 has six or more positive deviations from the mean-one
tail baseline (at least two 2s and two 3s), and by 4 has six or more
negative deviations (at least two -1s and two 0s). No single hidden
head in the required interval can compensate these. Thus only
the original orientation can be reserved, and its required gap
is precisely sum(w)-N. This proves consistency with all private reservations, but NOT coherence across arbitrary U_N orientations. For example w=(3,3,2,1,1,2,3,0,0,0,2,0) has U_N orientations of two different gaps. Restrict now to the unique-marker subset H_N with T over {0,1,2}. Two distinct twisted cuts in H_N are impossible: any nontrivial rare head has a free tail by the preceding lemma, whereas a tail over exactly {0,1,2} is nonfree. At the same cut the head 3 fixes the translation. Thus each H_N orbit has exactly one oriented H_N representative, and this smaller hub has coherent colors.

Connectivity for N>=8:
1. Within tails over 0,1,2 with counts >=2, change any surplus
   count towards a fixed target count vector, one letter at a time.
2. With counts fixed, any two such tails differ by a permutation.
   A transposition of positions x,y takes two edits if either
   x or y has count at least three: first replace the surplus
   symbol by the other, then replace the other by the surplus.
   Otherwise use a third symbol z with count>=3 (exists since
   N-1>=7); temporarily change one z to x, perform the swap,
   and restore z. Each intermediate keeps every count>=2.

Thus H_N connects by safe single-coordinate edges, with
O(N) edits to a selected canonical representative. Any compatible
colored paths entering it can be joined without searching an
exponential graph.

In particular any private helper w=(4,T) with T containing >=2
of 0,1,2 and otherwise only 0,1,2,3 enters U_N in ONE head
edit (4 -> 3). Eliminating extra 3s gives a path to H_N, with
all intermediate orientations individually consistent with private
reservations. However different paths may prescribe conflicting new
colors to nonreserved U_N orbits, so one must independently resolve
that issue before asserting a global connection. Neither this nor hub
connectivity alone connects every private or exceptional orbit,
proves global buffer-anchor synchronization, or handles the
small nonflexible core. Those remain obligations.

## Coherent enlargement by ruling out all other hub cuts

Restrict extra-marker U_N words to those with witnesses
0 before 1, 1 before 2, and 2 before a (tail) 3.
Then no distinct U_N orientation of the same orbit exists.

Indeed an alternative cut starts with some a in {0,1,2,3}, and
must translate by 3-a. Absence of 4 in the translated word says
that the unshifted suffix contains no a+1 and the original
prefix contains no a (arithmetic modulo 5). If a=3, the prefix
already contains the original initial 3, contradiction.
For a=0,1,2 this would put all occurrences of a+1 before all
occurrences of a, contrary to the specified witness.

Consequently we may join this enlarged region coherently to H_N:
retain the three witnesses while replacing excess 3 in the tail
by 0, then replace the final tail 3. The remaining word is in
H_N. Removing extra 3s cannot destroy the 0-before-1 or 1-before-2
witnesses and the last 3 can be chosen after a 2. It follows that
every such U_N helper has a coherent path to the unique-marker
hub with O(N) edits, no search. All these paths share a single
consistent orbit coloring. This still does not cover every root
or remove possible core/exception overlaps.

## All rich marker-3 normalized helpers enter the hub

Suppose w=(3,T) is a normalized private repair and T has each of
0,1,2 at least twice. It may also contain residue 4, lifted to -1
in the normalized source (A,T), whose sum is N. An alternate
nontrivial twisted cut still has free tail: the missing-letter
proof above never used absence of 4 in the original prefix or
suffix. At the same cut, if T contains -1 then its four distinct
symbols fit the permitted source intervals in exactly two ways:
original translation/lift into [-1,2], or translation by 1 into
[0,3]. The second raises tail sum by N-1 and requires hidden
head A-(N-1), impossible at N>=8. (Here both translations refer
to the normalized alphabet.) Thus each such normalized repair
has a unique private orientation and a coherent reserved color.

Remove every -1 from T by a direct edit -1 -> 0 and decrease
the hidden head A by one. When A=-1, first change a 2 to 1, which
raises A to 0. This is always possible while retaining two 2s:
the normalized sum identity is c2=2*c(-1)+c0+1-A, and here
c(-1)>=1,c0>=2,A=-1, so c2>=6. The hidden head remains in
[-1,2]; the required extreme order (all -1 before 2) is
preserved: replacing a 2 by 1 or a -1 by 0 only removes
an extreme; in the compensating step A increases only
from -1 to 0, and lowering the head never introduces a
2 before a -1. The tail continues to contain 0,1,2 each twice,
the marker is absent from it, the helper is free and the
normalized source is nonfree (missing at least the marker 3).
If -1 remains, the source nonfreeness follows because all -1
(i.e. 4) precede all 2; a witness for missing 3 would require
2 before 4. When -1 disappears entirely, the source is over
0,1,2 with the same nonfreeness; even if A=-1 the same
extreme condition suffices. Every intermediate is therefore a
normalized private repair in its unique reserved gap, not a
potentially conflicting unreserved halo. At most 2N edits take
it to H_N. All such rich marker-3 helpers are handled by a
deterministic all-order argument.

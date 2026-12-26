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

## Marker-4 helper family with all four tail counts >=3

Let w=(4,T) be a normalized private helper, T over 0,1,2,3,
all four tail counts at least two. Its normalized repair
orientation is unique. A nontrivial twisted cut at a rare head
has tail (S,P+1) with P beginning in 4. A missing 0 is impossible
(initial 4 shifts to 0). For a missing c=1,2,3, every original
c except possibly the cut head is in P, and every c-1 except
possibly the cut head is in S. Their original counts >=2
give witnesses c-1 before c+1. For missing 4, P contains no
3, so a 3 remains in S (at least two originally), before the
shifted initial 0. Thus the tail is free and cannot have a
rare repair. At the same cut the original four-symbol tail fits
only [0,3] as-is or [-1,2] translated by -1; the latter would
need hidden head A+N-1>2. This proves uniqueness.

If each tail count is at least THREE, sort T numerically with
the already proved local insertion-sort swaps (global sorting
audit, with the hidden normalized head). At each inversion swap,
only two distinct tail symbols are touched, hence each can lose
at most one occurrence in any intermediate word; every tail
symbol still occurs at least twice. The local swap preserves
normalized extreme order, sum, head range and helper freeness.
Each intermediate therefore has a unique consistent reservation.
Sorted T has witnesses 0 before 1, 1 before 2, 2 before 3.
One edit of the marker 4 to 3 enters the coherent enlarged
marker-3 hub above, then remove extra marker letters as before.
This is a search-free all-order connection for this dense family.
The remaining marker-4 helpers have some tail count <=2; the
general exceptional treatment and anchor synchronization remain open.

## A one-edit family that removes the largest residual marker-3 class

In a normalized marker-3 repair, suppose c0=1, c1>=3, c2>=2.
If A<=0, edit any 1→0. The hidden head increases by 1,
remaining in [-1,1]; the new tail has 0,1,2 each twice.
If A=1 and a -1 occurs in the tail, instead edit -1→0,
which lowers the head to 0 without introducing an extreme
inversion. If A=1 and no -1 occurs, the mean identity would
give c2=1, contrary to c2>=2.
If A=2, the normalized extreme-order condition prohibits a
-1 later in T, and the mean identity c2=2*c(-1)+c0+1-A
then gives c2=0, contradiction. Thus A=2 never occurs in this
family. The edit cannot introduce an extreme inversion and
the resulting rich helper is covered unconditionally by the
previous marker-3 lemma. Starting from an already consistently
reserved helper, this single edit is safe regardless of the
order of its tail letters. It covers, in particular, the huge
family with exactly one 0 and exactly one -1.

Similarly, if c2=1,c0>=2,c1>=3, then A>=0 by the mean identity.
Edit 1→2 and decrease A by 1. Choose any 1 after the last -1;
such a 1 exists in this setting because the mean identity
forces c(-1)=0 (c0>=2,A<=2,c2=1 implies c0=2,A=2).
This enters the rich family in one edit.

These are unbounded-family arguments. The finite census script
rich_entry.py additionally measures all one-edit routes whose
endpoints satisfy a rich hub condition and whose private colors
are not inconsistent. At order 30, 263463 of 430422 oriented
roots already have a structural route and 127657 more have
a one-edit route (90.87% together). Core/exception overlaps and
absolute anchor requirements still require separate checks.

## The one-extra-marker bridge covers the major remaining family

Let w=(4,T) be a consistently reserved normalized private helper,
with T containing >=2 of 0,1,2 and EXACTLY ONE 3. The mean gives
c0=c2+2+A-1>=3. The normalized source has A in [0,3] and all
tail 0s before the unique tail 3. Change head 4→3, giving u=(3,T).
It is in U_N; it has no private reservation at any phase (head
repeated, and alternative rare-cut tails are free). Change the
single tail 3 to 1 to enter H_N. We show that every such bridge
u has a uniquely prescribed orientation among ALL bridges of
this type, not just a compatible private color.

An alternate U_N orientation cuts at a in {0,1,2,3}, translates
by 3-a, and requires no a in prefix P, no a+1 in suffix S
(including head separately), as in the coherent-enlargement
argument. a=3 is impossible because P begins with 3.

* a=0: all original 0s lie in the unshifted suffix (including
  cut head). Translation +3 makes at least c0>=3 marker 3s.
  Such an orientation cannot be a one-extra-marker bridge.
* a=1: all original 1s lie in the suffix, mapping to marker 3.
  Every original 0 in P also maps to marker 3. For exactly two
  markers we must have c1=2 and no 0 in P. All original 2s lie
  in P because S lacks 2. In the translated rotation, the second
  original 1 maps to a tail 3 before the transformed prefix,
  which contains 0s from the original 2s. Thus the alternative
  tail violates the required normalized parent order 0 before 3.
* a=2: both original 3s are in P because S lacks 3, and all
  original 2s in the suffix because P lacks 2. The second
  original 2 maps to a tail 3 before the transformed prefix,
  which contains 0s from the original 3s. Again the parent
  extreme order is violated.

Therefore no two normalized parents of this single-tail-3
family prescribe different colors to the same bridge orbit.
No bridge overlaps H_N at a different cut (a rare-cut tail
is free), or a coherent enlarged-hub orientation at a different
cut (the latter is unique among all U_N orientations).
The whole set of bridges can thus be added simultaneously
with consistent gap colors, and each connects directly to H_N.
This removes the dominant marker-4 residual family at ALL
orders, not only the sampled finite orders.

The exact finite audit one_extra_marker.py independently checked
64,415 such normalized parent orientations at N30, including
40,754 new direct hub connections. In the old two-edit census,
20,241 of the 21,083 remaining oriented roots had this property.
The special core and promotion overlaps and absolute buffer
anchors are still separate requirements.

## Stronger simplification: ALL rich marker-4 helpers, any extra-3 count

The previous one-extra-marker proof actually yields a simpler
coherent enlarged region. Let U'_N be the U_N words for which
every 0 in the tail precedes every 3 in the tail. Unlike the
earlier coherent enlargement, no order conditions on 1 or 2
are needed. If T contains no 3 the condition is vacuous.

Suppose an alternate twisted cut, then translation to head 3,
gives another U'_N orientation. As before a=3 is impossible;
for a=0,1,2 its absence of 4 implies that all original a's are
in the suffix, and all original a+1's are in the prefix.
There is at least one original a in the suffix after the cut
head itself, since 0,1,2 each occur twice. That letter becomes
a tail 3. There is an original a+1 in the prefix: for a=0,1
by the required counts; for a=2 already the original leading
3 suffices. After the twist and translation, this prefix
letter becomes a tail 0, AFTER the tail 3 just found. This
contradicts the defining U'_N extreme order.

Thus U'_N has a unique oriented representative in each orbit.
All its orientations are individually compatible with private
reservations by the earlier free-tail lemma, so this gives a
globally coherent expanded hub. Remove tail 3s by changing
them to 1; the 0-before-3 order survives and the path ends in
H_N. This also proves self-contained U'_N connectivity.

Every normalized marker-4 private repair with 0,1,2 each
occurring at least twice has its tail extreme order 0 before 3
by normalization, and enters U'_N by ONE head edit 4→3. No
conditioning on the number or position of 1s/2s or number of
extra 3s is necessary. Combined with the rich marker-3 result,
all normalized private helpers with each 0,1,2 twice now have
a structural all-order route to the coherent hub. Earlier
partial hub lemmas are superseded by this version where
applicable. Remaining private families have at least one of
0,1,2 absent or unique. Core/promotion overlaps and absolute
anchor synchronization remain separate.

## A weak ordered hub when an interior letter is unique

Allow c0>=2 and c1,c2>=1 in T, still all 0 before all tail 3.
If c_a=1 for a=1 or 2, require witnesses a-1 before a and
a-1 before a+1 in the original tail. For a=2 the second witness
requires a tail 3 (not the leading marker). Call this W_N.

Alternative rare-cut tails remain free. A cut at the original
unique a=1 or 2 cannot have rare head: its predecessor appears
in the prefix and shifts to a, duplicating the cut head.
For the missing-letter argument, any originally unique
interior symbol therefore cannot be the removed rare head;
when the earlier proof needed a second occurrence, its
existing occurrence suffices because it was not removed.
The leading 3 remains in the prefix, hence 4 is present and
a missing 0 is witnessed as before. At the original cut,
repeated 3 excludes private reservation. If 3 is unique,
the tail uses 0,1,2, and translations by +/-1 still cannot
meet mean one: upward gives at least one 2 and one 3, i.e.
>=3 positive deviations and a negative needed hidden head;
downward gives >=2 copies of -1 plus a 0, i.e. >=5 negative
deviations and too large a needed head. Other translations
cannot fit an allowed interval.

No distinct twisted cut is another W_N orientation. As in U',
the translated missing 4 requires no a in the prefix and no
a+1 in the suffix. If a occurs >=2, the earlier suffix/prefix
inversion gives tail 3 before 0. If a=1 or 2 is unique,
the witness a-1 before a+1 lies entirely in the prefix
(because a+1 must lie there), and after the shift+translation
gives a tail 3 before a tail 0. a=3 is impossible, a=0 is
repeated. Thus globally coherent colors remain valid.

To enter the rich hub, retain witness marks. For unique a=1,
mark a 0 before both 1 and 2 (choose earliest 0), their
witness occurrences 1 and 2. For unique a=2 mark a 1 before
both 2 and a tail 3 (choose earliest 1), and those targets.
When both are unique they share the 1 and 2 marks. This
requires at most one marked occurrence of each of 0,1,2,3.
Change an unmarked surplus letter to an extra copy of the
deficient 1 or 2. Preserve two 0s, every already-rich count,
every witness, and the extreme order (the target is interior).
If no surplus exists the tail contains at most two of each
0,1,2 and at most one tail 3, length <=7. Thus for N>=9
a surplus exists until both interior letters are rich.
At most two edits suffice, and all intermediates stay in W_N.

Corresponding normalized marker-4 parents can enter W_N by
the head edit 4→3; this broadens the structural region to
some parents whose inner letter is unique. This is ordinary
all-order reasoning, not a complete treatment of all roots.

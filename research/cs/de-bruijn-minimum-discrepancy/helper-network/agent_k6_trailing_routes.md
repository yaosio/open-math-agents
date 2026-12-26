# Widened K6 uniform exits with a large trailing 2-run attach to broad core

Ordinary exact symbolic route. Covers every
H=(2,0^n,5,T1,0,2^m), T1 in 0*4 0*1[01]*, m>=120, arbitrary n and
T1. This is a partial global routing theorem, not all K6 exits.
It uses the connected P-chart/backbone and broad checksum-tag active
chart of large-alphabet-arbitrary-rich-core.md.

## 1. Route, colors, and broad endpoint

Write r=sum(H) mod6 and j=3r+2 (2<=j<=17). Starting uniform, use
constant star anchor1 and gap equal to current sum minus r.

1. Change the last trailing 2 to 4. The sole missing symbol remains
   3, with witness head2 before original or duplicated4. The gap is2.
   (Do not start by editing first trailing 2 to3: at j=1 this can
   exactly coincide with a V2-stage word from a different source.)
2. Replace the first j trailing 2s by3, in order. At the h-th such
   edit the raw word is (2,0^n,5,T1,0,3^h,2^(m−h−1),4);
   gap=2+h. All words from h>=1 are surjective.
3. Convert all remaining trailing 2s before the final4, from left
   to right, to alternating 0,1,0,1,... starting with0. Marker3
   count j is fixed and encodes r; every edit preserves the
   checksum invariant sum−gap=r. The completed suffix has
   length m−j−1>=102, so at least51 copies of either ordinary
   letter, and head2 is unique.
4. Keep its first five 01 pairs as guard zeros. Change the next
   spare0 to5, then change the old5 (before T1) to0. Change the
   following spare0 to4, then change the old4 (inside T1) to0.
   The two duplications and removals preserve surjectivity.
   The final4 from step1 is retained at the very end.

All edges are one-coordinate edits between free orbits. The
generic star-contact lemma (rotate edited coordinate to the head,
translate the donor to current star depth minus one) makes each
edge compatible with the indicated fixed-anchor color, starting
from uniform H and allowing any subsequent gap including zero.

The final word has exactly one head2, counts
(3-count,4-count,5-count)=(3r+2,2,1), and >=49 occurrences of
both binary letters. At least five zeros precede every 4 and5.
It thus belongs to the existing connected broad checksum-r
active chart using the exact required color.

## 2. Exact regular-language collision proof

agent_k6_trailing_routes.py builds the seven new regular
languages (tag, conversion odd/even, four marker-move stages).
The first tag count ranges conservatively over 0..17 and requires
>=24 remaining2; conversion uses a fixed count3 in 2..17 and a
nonempty alternating ordinary prefix before the remaining2 run.
The marker-move languages deliberately overapproximate lengths
and exact checksum choices. All actual routes are contained.

It checks their self and cross-phase collisions against each
other, all previous widened local stages, a conservative
superset of one-/two-4 direct free marker words, the entire
P-chart P[12]*, and every finite raw backbone prefix followed by
a 2-run of length >=13. It constructs epsilon-closed NFA
products for the two translations q and q+1, where prefix and
suffix are swapped at a nontrivial twisted cut. For each
potential cut-state pair, exact graph reachability requires
nonempty prefix and suffix paths. Thus it searches a finite
automaton state graph, not word lengths or source tails.

There are ZERO collisions, except deliberately excluded same
language literal identity (zero cut, translation zero). This
also proves full orbit periods for all actual new words.
At a literal tag collision its count3 determines the gap2+h.
At a literal active collision its count3 encodes r, determining
the gap from the whole word's sum. Therefore same-stage literal
coincidences are harmless. The tag-to-conversion boundary is
the tag's final word (conversion language requires nonempty
ordinary prefix); all other new stages have distinct shapes.

## 3. Compatibility with broad active and portal chart

The broad chart uses exactly one head2, >=24 copies of both
ordinary symbols, 3-count <=18, 4-count <=3, 5-count <=2,
and >=4 zeros before each 4/5. A twisted cut at symbol h
translated to target head2 has q=2−h, changing the suffix by q
and the prefix by q+1.

First consider tag/conversion stages with >=24 remaining2.
- h=0 maps all other 2s into 4/5, whose total allowed capacity
  is five. h=1 maps them into 3/4 (capacity21).
- h=2 maps them into 2/3 (capacity19 including head).
- h=3 maps preceding original head2 to duplicate target2.
- h=5 (old5 before the remaining run) maps every remaining2
  into target5, exceeding capacity.
- h=4 at the old4: the only contributors to target1 are
  unshifted tag3s (<=17) and the original prefix head2
  (one); fewer than the required 24.
- h=4 at final4: any tag3 in the prefix becomes duplicate
  target2. If tag count0 (only possible before conversion),
  the old5 becomes target4 with no preceding zeros, violating
  the broad guard.

Consequently none of these words is in any broad chart orbit.

If the remaining2 count is <24, the converted ordinary prefix
has length >=79 with >=39 each of 0,1. The same abundance
holds at the subsequent marker movements (lose at most two
zeros transiently).
- h=0 or1 maps copies of that head symbol into 2 and3,
  exceeding their combined capacity19.
- h=3 again maps the original prefix head2 to duplicate2.
- h=2 at a trailing2 (if any) maps preceding converted ones
  into duplicate2. The original head2 cut can satisfy target
  uniqueness only with no remaining2.
- h=4 at original4 puts the abundant converted zeros/ones
  into 4/5, exceeding rare capacities. Any cut at final4 or
  the new late4 has at least five prior guard zeros, which
  become target5 (capacity2).
- h=5 at original5 puts abundant converted zeros/ones into
  3/4, exceeding capacities. A cut at new late5 has at least
  five prior guard zeros, which become target4 (capacity3).

Thus a broad overlap is possible only at the raw orientation
after all trailing2s have been removed; all subsequent marker
moves also satisfy this exclusion. At that orientation there
are always >=2 markers4, so no earlier one-4 broad portal
can collide. Any broad active overlap has its checksum class
r fixed by count3=j (the allowed active counts 3r+2 or3r+3
are disjoint) and assigns the identical color sum−r. No
conflicting color can occur. Direct one-/two-4 movement
families are already excluded by the NFA checks.

This completes a coherent connection of every m>=120 H exit
to the existing broad core. Initial and terminal marker counts
also exclude all nonfree ordinary default core orbits via
freeness. This result does not claim compatibility with every
future unresolved sparse gadget; newly selected gadgets must
check against the seven exact route languages.

## 4. Independent direct finite replay

agent_k6_trailing_verify.py constructs the actual words for
12 representative sources, checks freeness, full orbit
period, every phase's constant-star safety, concrete rotated
and translated equal-tail transfers, broad endpoint guard
and marker conditions, and the shared palette. This is a
sanity check; the proof above is all-length.

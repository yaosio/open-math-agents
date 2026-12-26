# Complete large-order routing of widened insertion-square K6 uniform exits

Ordinary all-length routing theorem, not a complete K6 discrepancy proof.
The local widened square construction gives a uniform free exit
H=(2,0^n,5,0^p,4,0^q,1,B,0,2^m) with m,n,p,q>=0 and B binary.
For every order N>=720, **all such H attach coherently to the connected
broad checksum chart** of large-alphabet-arbitrary-rich-core.md.

Write r=sum(H) mod6 and j=3r+2 (2<=j<=17). Assign all actual new
star vertices the same absolute anchor1, and gap=sum(word)−r.
Every one-character edit between free words then has a compatible
equal-tail star contact: rotate to edited position, then translate so
old head+1 is previous depth and new head+1 is next depth. Uniform
H permits the initial anchor choice. A completed tag has exactly
j letters3, so r is decoded by its count3 and is invariant across
arbitrary subsequent edits preserving that tag count.

The length of H is m+n+p+q+B.count(0)+B.count(1)+5.
If all six variable counts were <120, the total would be <=719.
Choose the first applicable large-count branch below. The priority
order makes the input families disjoint, though the overlap tests
also conservatively allow supersets.

## 1. Large exterior runs m or n

The m>=120 route is in agent_k6_trailing_routes.md: insert 4 at
last trailing2, tag j first trailing2s by3, convert remaining
trailing2s into alternating binary, move old5 and old4 to guard
suffix positions by duplication then removal.

The n>=120 route is in agent_k6_prefix_routes.md: first initial
zero→temporary5, next j→3, final initial zero→4, convert remaining
initial zeros to alternating binary, convert trailing2 to binary,
erase temporary front5. These proofs include all broad-chart and
old-core overlap checks. The temporary5 before the guard positions
keeps the early tag stages outside the broad chart.

## 2. Large internal zero-runs p or q

The same initial tag works for either p>=120 or q>=120:
first zero of selected internal run→temporary5, next j→3,
last zero of that run→4. Then convert the unconsumed internal
zeros to alternating binary by changing every second to1,
and convert trailing2 to binary. The new alternating segment
has length >=101, >=50 occurrences of either binary letter.
The final4 of the selected run is retained; keep the first
five 01 pairs as guards.

If p was selected (before original4), duplicate5 at the next spare
zero in the alternating segment, erase original5 and temporary5
to0. Both original and inserted4 are already after the guards.

If q was selected (after original4), do the same 5 movement.
Additionally duplicate4 at the following spare zero, then
erase original4 to0. The inserted4 at the end of the selected
run is retained.

Both endpoints have unique head2, 3 count j, 4 count2, 5 count1,
rich ordinary counts and >=4 predecessor zeros before every4/5.
They lie in the broad active class r with required color.

The exact regular-language proofs are
agent_k6_internal_zero_routes.py and
agent_k6_internal_second_zero_routes.py. They compare all route
stages against every exterior route, widened local stage, direct
one-/two-4 family, P-chart and finite-backbone family, and every
other new stage. There are only two same-color literal overlaps
in each branch (convert vs tail-odd, where one extra terminal
zero can be parsed into the earlier binary loop). Zero twisted
collisions, so full periods and cross-family palette compatibility.

Tag stages carry 4 count1,5 count2, hence are outside both
earlier broad one-5 portals and active 4-count>=2 charts at their
raw orientation. Once j is completed and 4 duplicated, any raw
active overlap is already assigned coherent r-color. A raw
overlap before guards are complete is impossible unless the
chart actually permits the current marker placement.

Alternate broad cuts cannot produce a chart representative:
the selected rich run contains >=50 zeros throughout conversion.
A cut h=0 exceeds combined head2/marker3 capacity; h=1 has prior
zero (which shifts to duplicate2), since the first converted
one is preceded by zero and the retained1 comes after the
selected long run. A trailing h=2 has prior retained1 shifting
to duplicate2; h=3 shifts original head2 to duplicate2.
For h=4/5 at old or temporary markers BEFORE this long run,
unshifted abundant zeros map respectively to rare4/3, exceeding
capacity. For h=4/5 at a marker AFTER this long run or newly
inserted after its guard pairs, preceding zeros shift into rare5/4,
again exceeding capacity. The only possible broad match is thus
the original raw orientation. A tag-stage raw match is excluded
by marker multiplicities; an active raw match is color-compatible.

## 3. Large arbitrary binary B

Let donor beta be 0 if B has >=120 zeros, otherwise 1 (then
>=120 ones). Only edit positions in B, preserving the displayed
retained1 and terminal0 of H. Use first occurrences of the donor
in their actual order. Old marker names refer to the displayed
5 and4 of H.

### Donor0 tag

Change first B-zero→temporary5, next j B-zeros→3, next B-zero→4
(extra4). Before the extra4 the tag stages have count4=1,
count5=2 and count3=h, with gap=5+3h. The initial 5 duplication
preserves missing3's witness head2 before old4; insertion of
first3 makes the word surjective. The completed tag has count3=j.

### Donor1 tag

Change first B-one→temporary4. Then old5→3. At this point
5 is absent, but its witness is old4 before terminal0; the
word is still free. Change next j−1 B-ones→3, next B-one→5.
During the initial 4 duplication gap=3; after old5→3 and h
further donor1→3 edits gap=1+2h. The completed tag has count3=j
(including old5 now changed to3) and is surjective.

### Common active continuation

After the last tagged marker there remain >=101 donor copies,
so there are at least100 remaining B positions. Overwrite the
first100 of those positions with alternating 0,1,... beginning
with0 (skip identities). There are >=50 donor copies in this
suffix throughout this process: at most50 donor positions
are changed to the other symbol. At completion there are >=50
of each ordinary symbol in the alternating segment. Convert
trailing2 to alternating binary, leaving unique head2.

Keep first five 01 pairs of the new segment fixed; the first
three spare zeros are used as new markers at offsets10,12,14.

- Donor0: change offsets to5,4,4 in order. Immediately after
  adding5 erase old5 and temporary5 to0; after adding first4
  erase old4 to0; after adding second4 erase extra4 to0.
- Donor1: likewise change offsets to5,4,4. After adding5 erase
  its former tagged-B position to0; after adding first4 erase
  old4 to0; after adding second4 erase temporary4 to0. The
  old5 converted to3 during tagging is retained as part of tag.

All active stages are surjective. Tag3 count j never changes.
The final words satisfy the broad rich checksum-r chart with
unique head2, count4=2,count5=1, every such marker after guards,
and >=47 of each ordinary symbol. Literal equalities within an
active stage have the same checksum color determined by count3.

### Exact regular-language separation

agent_k6_binary_tail_routes.py implements all donor tag counts
and active-entry patterns. For example, donor0 selected positions
are recognized by 1*5 (1*3)^j 1*4 before unrestricted remaining
binary B; donor1 tags use 0*4 (0*3)^(j−1) 0*5 and the earlier
old5 now3. Earlier tag stages terminate at any intermediate
h count with unrestricted remaining B. This captures first
occurrence substitutions exactly (and conservatively allows
all n,p,q,m counts).

The exact NFA comparisons to every earlier route, widened
local stage, P-chart and backbone, and other tag families have
zero twisted collisions, EXCEPT two hits against the conservative
supersets direct1/direct2:
b0_tag0 vs direct1 and b0_tag1 vs direct2, q=1.
Neither belongs to actual retained direct families. For q=1
the prefix is shifted by2; any prefix0 becomes forbidden
duplicate head2 and any prefix1 becomes missing3. The cut is
therefore exactly the retained1 immediately after old4, with
no original0 between the earlier markers. In the suffix any
other1 would become duplicate head2, so the temporary5 is
immediately next and becomes the target's first0. All >=100
remaining B-zero donors become later1s. There are at most two
target zeros (original4 in the prefix, temporary5 in the suffix).
Undoing the sole4 in the one-4 target to either original donor
leaves >2 ones after the first0, contradicting the retained
residual direct-star source policy. The double-4 target has
far fewer than the >=50 zeros required for the earlier rich
double4 movement policy. Thus these conservative superset
hits are harmless for the actual selected subsystem.

agent_k6_binary_tail_move.py performs exact comparisons of
all 13 late-marker movement stage languages against everything
above, including arbitrary extra 3s as an overapproximation
of tag counts. It finds ZERO unintended intersections. All
new stages have full periods; literal self-matches only carry
their fixed checksum color.

### Broad orientation/capacity proof

Throughout tagging and partial suffix conversion, one donor
occurs at least50 times in the suffix after the latest selected
marker. At completion both ordinary letters are abundant.
- If h is the abundant donor, it maps into target2/3, exceeding
  capacity19. If h=0 and abundant donor1, the donor maps into
  3/4 (capacity21). If h=1 and abundant donor0, prior zero
  would become duplicate2; with no prior zero, target zeros
  come only from old prefix4s and suffix5s (at most five total),
  below rich threshold24.
- A trailing h=2 has the retained1 preceding it and creates a
  duplicate2. A cut h=3 has the original head2 preceding it
  and likewise creates duplicate2.
- A cut h=4 or5 at any old/temporary selected marker before
  the abundant suffix maps abundant donor0 into rare4/3 or
  abundant donor1 into rare5/4, exceeding the respective caps.
  A cut at the new late guard markers instead maps at least
  five preceding guard zeros into rare5/4, also impossible.

So only the raw orientation can match a broad chart. Before
donor0 tag completion, marker counts4=1,5=2 exclude both
earlier one-5 portals and active charts. Before donor1 tag
completion, counts4=2 with either 3 absent or5 absent exclude
the active and one-4 portal charts. Earlier one-/two-4 pure
marker movement is covered by the direct-language checks.
Once tag is complete, every raw broad active overlap is already
compatible (class r fixed by count3). Final all-guarded words
actually belong to the broad active chart.

## 4. Verification and scope

The exact NFA algorithm's epsilon closure and product reachability
handle unbounded raw words, arbitrary binary tails and the
alternating converted segments; no enumeration in N occurs.
The independent direct route replayers verify actual buffer safety
at all F phases, full periods, concrete equal-tail star contacts,
and palette consistency for representative words in every branch:
agent_k6_trailing_verify.py, agent_k6_prefix_verify.py and
agent_k6_all_large_exits_verify.py. These are finite sanity checks,
not the proof of all-order coverage.

This closes the global routing obligation for every widened local
insertion-square exit at N>=720. It does NOT by itself attach the
remaining cubic ordinary binary sources, other isolated forced
orbits, all small N, or every short-period core. Any later sparse
gadget added to the subsystem must check its palette against these
regular route languages and the broad active chart. The exact
route logs and generator files permit that check.

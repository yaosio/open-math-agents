# Complete nohead exceptional-source coverage for both core variants

Ordinary all-parameter subsystem proof, for five letters and N>=17.
The original 39 affine source families describe all normalized heads
with no possible rare repair. The small overlapping cone cover and
successive residue refinement reduced these to explicit paths, source
inclusion reuses, or already connected core cases. The completed
base-7 refinement found 265 further paths and 748 exact source-family
inclusion reuses (44 raw discovery failures; overlapping cones can
cover many of those). The independent deep coverage pass with the
verified merged palette left just 31 distinct nohead residue families
for base7. Targeted short-run splitting gave 46 residual subfamilies.
Twenty-two were already covered under exact inclusion; 11 new paths
and five core subfamilies accounted for 38/46. The remaining eight
are resolved below.

## A recurring tail-pair source

Five residual families have form 0 1^a 2 1^b, with b=2 or 3
at the base and growing in steps of five. For b=2, split off the
zero pump branch, which is exactly a subfamily of the separately
verified promoted 41004 source. Three such subfamilies are covered
by exact inclusion. For b>=3, change the first trailing 1 to 4
and then the head 0 to 3. These two fixed edits are each safe in the
selected residue families. From that marker region, four explicit
short paths reach already connected helpers. One broad family
conflicts with a prior halo only when the trailing pump is positive;
split zero vs positive. At zero the original first trailing edit
is compatible, at positive choose the next trailing coordinate.
Both attach; independent exact replay verifies six total routes
and three promotion inclusion witnesses.

## Two four-run source families

For sources 1 2^a 0^b 3^c with large a,b and c>=2, a direct formula
also works. Choose a position j in the long zero run with j>=2 and
b-j-1>=2 so that 1+a+j=0 mod5. Edit the zero at that position to
4, then twist-rotate at that rare marker. The resulting oriented
word is 4 0^(b-j-1) 3^c 2 3^a 1^j, with the same gap. Edit the
first 3 in the first run into 1, edit a 3 in the later run into 2,
and edit head 4 into 3. The endpoint is a coherent ordered marker
hub. Every edit, reorientation, private-color and palette audit is
verified for the two previously unresolved residue families. The
wide-cut discovery also found paths for all three remaining
four-run families (the first is a different signature); those three
were independently replayed in the global palette. The direct formula
is a simpler alternative for two of them.

`verify_nohead_end.py` independently rolls up the base7 remaining
coverage: 42 subfamilies directly covered, four covered by targeted
tail splits, zero unresolved. `replay_nohead5.py` first adds the
five independently verified base5 broad conflict repairs (including
both missing broad nohead routes), then replays donor nohead paths
under the active base5 palette, not the other variant's colors.
It checks exact contacts, endpoint inclusion, and every remaining
base5 source family. 360 subfamilies covered directly and four via
tail splits, zero unresolved. The special promotion remains protected.
No whole H4 claim: collision-source residue families, small N cases,
and larger alphabets still remain.

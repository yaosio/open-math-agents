# One all-order symbolic promotion for the special blocked 41004 source

For N>=17 put a=N-4, and write repeated letters as powers. The source

    S1 = 0 1^a 2 1 1

has the troublesome normalized suffix 41004. Its adjacent free
helper H=0 1^a 2 4 1 has suffix 43304, and the uniform source contact
requires gap 3. The unique normalized private orientation of H is

    Hprivate = 3 0 0 1^a 2,

which demands gap 1, with normalized owner S2=2 0 0 1^a 2. The
exact rare-cut audit in promotion_repair.py enumerates all cuts and
integer lifts, solves every affine hidden-head equation, and proves
there are no other private orientations at ANY parameter value
(two lifts give the same orientation and owner). This matches the
finite obstruction that was previously handled with an ad hoc
per-order promotion.

Designate H as a promoted orbit with gap 3, excluded from all paths
that rely on its previous private reservation. The all-order sorting
reduction may stop just before an excluded orbit. Therefore add every
private one-coordinate predecessor of Hprivate to the prescribed
root catalogue, and add the displaced owner S2 to the exceptional
source obligations. The exact affine edit-family generator yields
only 20 predecessor families (18 with one parameter, one with two,
one finite). Their independent expanded catalogue is exactly equal
to the direct neighbor census at N=17,20,25,30.

For each repeating core variant, all 20 extra predecessor families
attach to rich/weak hubs or previously connected explicit root/halo
paths that avoid H, and all five owner residue families attach as
well. 29 auxiliary paths were found for each variant (including four
initial promoted-orbit residue paths). The remaining promotion itself
has a direct uniform two-edit route, inspired by the verified finite
N20/N30 terminal seed paths:

    H = 0 1^a 2 4 1          (gap 3)
        3 1^a 2 4 1          (gap 1)
        3 1^a 2 0 1          (gap 2)

Both new vertices satisfy the exact all-parameter private reservation
audit and avoid all core/bridge/promoted orbits. The last is a normalized
compatible private helper; after the promotion-near roots are closed,
the original private sorting theorem connects it to the network.
There is no circularity: the new predecessor paths attach independently
of this last two-edit route. The original source S1 connects to H by
its single permitted uniform-to-star contact.

verify_promotion.py independently verifies all actual affine contacts,
chosen colors, completeness of predecessor/owner obligations, exact
inclusion in any earlier terminal path, and the universal two-edit
route. Both variants passed: 51 edit contacts, base7 8.075 seconds,
base5 10.192 seconds. The entire selected merged exceptional-path
palette in the checked snapshots remains compatible. Future paths
must protect the promoted orbit and recheck the global palette.

This closes the formerly separately promoted family for every N>=17,
not the rest of the exceptional source catalogue or H4.

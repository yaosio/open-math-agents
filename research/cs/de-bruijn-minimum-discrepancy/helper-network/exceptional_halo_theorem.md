# Exception-family routes through universally ambiguous reservations

Ordinary exact reductions, not a complete five-letter theorem or H4.

A consistent private-root network has a reservation applicable only
when a free orbit's normalized private repairs all demand the same
gap. An orbit with two different normalized repair gaps is explicitly
excluded from that network. It is therefore legitimate to place a
star buffer of any gap on the ambiguous orbit in a separate halo path,
provided the global selected palette agrees, all core/bridge exclusions
hold, and the corresponding uniform exceptional sources are handled.
This is the same logic as the finite exceptional catalogue, promoted
to entire affine families. Do not simply interpret an unsuccessful
reservation audit as ambiguity: that may be a single incompatible
reservation or a conflict only at selected parameter values.

`ambiguous_halo.py` proves universal ambiguity by exhibiting TWO
normalized rare-head orientations, both valid for every pump value,
with exact affine orbit equality and differing constant gaps. Each
new path vertex is either compatible with every private reservation
(exact audit) or has such a universal ambiguity witness. The root
subsystems now have exact complete coverage for both repeating core
variants, so an exceptional route may terminate at ANY compatible
private helper, not just a rich marker hub. This removes a major
unnecessary restriction of the earlier halo search.

Base-7 pilot: 74/80 nohead and 79/80 collision residue families
attached. The independent `verify_exception_halo.py` checks all 153
actual paths, including 11 with the ambiguity rule, and combines them
with 21 broad nohead cone paths and the corrected prior palette.
All 174 paths verified, zero palette conflicts, 6.19 seconds total.
The remaining seven pilot cases are not impossibility claims.

## Small overlapping cone cover

Let a parametric word have base length b and d independent pumps of
positive lengths c_i, with parameter t_i>=0. If b<M, total length
N>=M implies at least one

    t_i >= floor((M-b-1)/(d*c_i)) + 1.

Indeed if all t_i were smaller than those thresholds, each individual
length contribution would be at most (M-b-1)/d, giving N<=M-1.
Consequently at most d shifted copies of the original affine family
cover every sufficiently large order. A path proved for a shifted
cone works for every parameter point in that cone; overlaps are
harmless because the paths share the same compatible palette.
No splitting of all residues and all small orders is required at the
outset. Apply the residue split only to unresolved shifted cones.

`pigeonhole_sources.py` applies this to the 39 original nohead affine
families, obtaining 14 core families and 13 wholly covered source
families for each base variant, leaving only 18 (base7) or 19 (base5)
shifted cones to refine. Actual large-N proof coverage includes 21
base7 and 20 base5 universal paths. Exact inclusion can reuse a
previous proof when its pump variables are nonnegative integral affine
functions of the new family's variables.

`pigeonhole_collision.py` applies the same strategy to the 1,287
original collision-source families, including the prior direct
structural connections and exact inclusion. It checkpoints paths
and remaining cones regularly. `nohead_refine.py` applies a second
small cone cover, then residue splitting only where necessary.

## Share routes rather than rediscovering them

All new halo path vertices are conservatively blocked against core
and nonuniform bridge possibilities of BOTH variants, so the algebraic
path proof itself works in either variant. Only the previously selected
star-color palette differs. `merge_exception_palettes.py` independently
replays paths discovered by one variant under the other variant's
palette; compatible proofs are reused with no discovery search. For
the initial 107 broad collision paths discovered for base7, all 107
are also compatible with base5, including 13 that had independently
been discovered there before the cross-variant shortcut. Thus stop
the duplicate collision discovery and reuse base7 paths in base5;
only genuinely conflicting/missing families need separate search.
That initial merged palette check found one broad nohead conflict,
which is retained as unresolved rather than silently dropping colors.

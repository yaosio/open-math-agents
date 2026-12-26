# All-order private-root and nonstar-boundary closure, base-7 case

This is an exact ordinary **conditional subsystem result**, not a
Lean proof or completion of H4. Applies to the repeating core variant
for orders N mod 4 in {2,3}, N >= 17.

The earlier root sorting reductions left 93 distinct affine families
(after discarding N<17 finite branches). The root_halo.py pass establishes
73 complete paths and splits the remaining 20 into residue subfamilies:
59 more paths and 61 unresolved. The residual_halo.py pass finds 9
further gap-preserving reoriented paths. All remaining 52 families are
universally ambiguous: universal_ambiguity.py constructs a second rare
normalized orientation with a distinct constant gap and verifies exact
parametric orbit identity and both normalized source equations. This is
not merely ambiguity at the base word. Therefore none of those 52
families is a required consistent private root, and all actual remaining
private-root obligations of this catalogue are covered for the base-7
variant. They are instead handled through the exceptional-source
subsystem, which remains incomplete.

The base-7 nonstar-boundary catalogue initially left 409 residue
families after direct private/core/hub classification. boundary_halo.py
establishes 374 paths, leaving 23 possible bridge overlaps and 12 other
misses. A conditional-start lemma removes the unnecessary requirement
that every parameter value of a boundary starting orbit avoid the core
or an existing bridge: on overlap it is ALREADY connected; only off
that overlap is its new star path needed. All *new* path vertices still
must independently avoid the core/bridges and pass every private-color
and palette audit. This yields 29 additional paths and 5 families
wholly in the core/bridges. One family remains. last_boundary.py tries
cuts in interleaved gap classes, instead of selecting ten nearly
identical top-scoring cuts. It finds a one-edit path for that last
family after just four candidate cuts, 1.779 seconds including setup.
Hence all 409 are accounted for (404 paths and 5 already connected).

The global chosen path colors are checked against the canonical and
arbitrary nohead palettes. A direct replay independently checks exact
parametric orbit equality and fixed-coordinate edits, every new
private-color reservation, core/bridge exclusion, and palette
consistency. For base 7, 374 initial boundary paths, 132 root paths,
29 boundary retry paths, 9 root retry paths, and the last boundary
path all pass. 1,141 symbolic edit edges replay in 7.852 seconds.
The universal-ambiguity checker independently accounts for the 52
excluded root families. These results do NOT yet connect the residual
uniform exceptional sources, nor prove the larger alphabets.

Reproduction (all input catalogues regenerate from the archived scripts):

```sh
python boundary_halo.py 7 25
python root_halo.py 7 25
python residual_halo.py 7 45 boundary
python residual_halo.py 7 60 root
python universal_ambiguity.py 7
python last_boundary.py 7
python verify_halo_paths.py 7
```

The boundary generator's discovery cap affects only which branches
need retry; outputs here are from the actual archived logs and hashes.

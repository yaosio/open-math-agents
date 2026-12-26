# One-edit reduction of exceptional uniform sources to private roots

Ordinary all-parameter reduction, not a full H4 proof. The 4,594
unresolved residue branches of the collision-source catalogue contain
4,582 distinct affine families. Rather than demand a direct rich-hub
contact, it is enough to reach any compatible private helper: the
private sorting theorem then reduces it to the already identified
root subsystem (subject to the excluded core/bridge handling).

For each source S, take any fixed twisted cut and translation T
that preserves sum(T)-N=0 modulo five for all pump values. Make a
single fixed-coordinate edit to a free word V. A rare-head rotation
H of V is allowed if its cut and translation preserve the same gap,
the exact affine hidden-head equation and extreme order give a
normalized source at every parameter value, and the private-color
audit establishes that no other normalized rare repair imposes a
different gap. All possible core or nonuniform core bridge orbit
overlaps are conservatively excluded. The uniform source and chosen
star buffer can make the corresponding actual same-tail contact.
Thus no arbitrary new halo color or absolute buffer anchor is needed.

`force_to_private.py` yields 1,309 universally valid contacts, 12
families lying in the previously identified core, and 3,261 distinct
unresolved families. `verify_force_to_private.py` independently checks
exact affine orbit equality under the twisted cuts, single-coordinate
edits (including invariance after moving the pump within a run),
constant source/target gap, normalized private endpoints and all-
parameter reservation audits. All 1,309 replayed in 2.201 seconds.

This is a reduction to the private-root network, not a proof that
all such roots are connected or that H4 is complete. Paths through
private helpers still require the previously stated core/bridge
exclusion and root connectivity argument. Reproduce from generated
residue catalogue:

```sh
python force_to_private.py collision-source-exception-residue-unresolved.json
python verify_force_to_private.py
```

`affine_containment.py` additionally tests a general sufficient
family-inclusion rule: express target pump variables as nonnegative
integer affine functions of source parameters, comparing exact
canonical twisted-difference zero-run coefficients. It found no
full-family reuse among the remaining collision or nohead families
against previously connected source families, so that particular
optimization should not be repeated. `forced_reuse.py`'s separate
one-edge contact to existing nohead halo paths found only one in the
first 1,650 cases and was stopped as unproductive. Neither negative
experiment is an impossibility claim.

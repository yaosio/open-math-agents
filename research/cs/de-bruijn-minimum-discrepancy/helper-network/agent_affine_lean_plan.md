# Affine exceptional-route checker and all-order coverage: proposed Lean plan

This is a design, **not a Lean-checked proof**. Keep the existing Python search
and exact replay as certificate producers; never trust their results in Lean.
The generic reservoir/core assembly is a separate interface.

## 1. Kernel-facing types and lemmas

A valid affine word family has positive constant run lengths and nonnegative
integer slopes in a common fixed parameter dimension. A family is interpreted
by `eval F t : List (Fin 5)` for any `t : Fin d → Nat`, not by sampling values.
Represent lengths by vectors of small natural coefficients. Require fixed rare
head = length one and all-zero slope.

Prove the following checker soundness lemmas once (schematic statements):

- `checkValid F = true → ValidFamily F`.
- `checkGap F g = true → ∀ t, gap (eval F t) = g`.
- `checkEdit F G = true → ∀ t, OneEdit (eval F t) (eval G t)`:
  edit one fixed symbol, restoring it recovers the original merged run
  coefficients. Pump redistribution within identical run symbols is immaterial.
- `checkSame F G = true → ∀ t, OrbitEq (eval F t) (eval G t)`.
- `checkDisjoint F G c = true → ∀ t u, ¬ OrbitEq (eval F t) (eval G u)`.
- `checkContain F G c = true → ∀ t, ∃ u, OrbitEq (eval F t) (eval G u)`.
- `checkAudit F c = true → ∀ t, all normalized rare repairs of eval F t
  impose its designated gap`.
- `checkAmb F c = true → ∀ t, two valid normalized rare repairs in
  this orbit impose distinct gaps`. Such an orbit is excluded from the
  ordinary private reservation network; its admitted explicit halo color
  must remain compatible with every other mechanism.

Here `OrbitEq` must use the actual increment-register orbit of the assembly,
not ordinary rotation of words. Its complete invariant is the cyclic twisted
difference necklace. Split into the cyclic sequence of nonzero differences
and the affine lengths of the intervening zero runs. **All** matching cyclic
rotations of that nonzero sequence must be considered, including periodic
sequences.

## 2. Cheap certificates for linear questions

Avoid porting rational RREF/simplex into the kernel.

For disjointness at a matching rotation, collision requires
`M z = b` with `z ≥ 0` (stack the two parameter vectors).
Either an integer row combination `y` has `gcd(yM) ∤ yb`
(including zero-row/nonzero-right-hand-side), or `yM ≥ 0` coordinatewise and
`yb < 0`. The latter is the elementary Farkas contradiction. Full-rank
nonintegral or negative unique solutions also produce these witnesses after
clearing denominators. Python finds witnesses; Lean verifies dot products,
signs, and divisibility. Reject if there is no verified witness.
No claim that rational feasibility implies integer feasibility.

For universal containment, an affine map of parameters is enough. Store
nonnegative integer offset z0 and columns zj giving

    A_G z0 = b_F - b_G
    A_G zj = A_F[:,j].

Instantiate u = z0 + Σ t_j zj. Verify a matching difference-shape rotation and
all equalities. For color-sensitive inclusion, also prove equal prescribed gaps.
Map witnesses suffice; failure to discover one is not noncontainment.

For reservation audit, split parameter values by zero/positive where the
support of a rare-head tail fragment changes. Every rare-head orientation
cuts at a last occurrence of a symbol; enumerate the five translations and
the two permitted integer normalization intervals. The checks reduce to
constant support/order and one affine mean equation. For gap conflict,
substitute t = r + 5u for every residue vector r giving unequal gap.
Certify infeasibility of the resulting one-row equation by gcd violation
or one-sign bounded exact coin reachability (with all-positive coefficients,
every variable is bounded by the target; negative case changes all signs).
Mixed-sign gcd feasibility is exact, but only its infeasibility direction
is required for the safe checker. Explicit ambiguity witnesses prove the
opposite class without relying on failure of audit.

## 3. Universal catalogue generation and coverage

Checking all listed paths is **not** coverage of all words. Three catalogue
soundness layers must be established: all sorted roots, all collision pairs,
and all normalized one-edit neighbors of collision pairs. Likewise account
for no-head sources and the separate promotion.

### Finite support and run shape

For a collision pair, write it as rare head b, block P, rare cut letter c,
block Q. The second orientation is the prescribed twisted rotation at c,
then translation q. Exhaustively enumerate b,c,q, both integer intervals,
hidden source heads A,B, support sets of P,Q, and before/after relations.

Each support configuration must either have a verified impossibility witness
or a verified finite run bound. For a bound, certify a linear score on the
two mean equations: all columns have nonnegative score and every declared
bounded type has strictly positive score. This bounds total bounded-letter
occurrences. After deleting bounded occurrences and cutting at the at most
two large-jump internal edges (one per orientation), the remaining runs follow
an acyclic graph on the unbounded types. Check acyclicity by an explicit
topological order, and derive a finite path-length bound. There are at most
B+4 surviving pieces over the two blocks, ≤2B transitions incident with
bounded occurrences, ≤2 exceptional internal transitions, and a few joins.
All possible run patterns can therefore be generated by a verified finite
DFS. For discarded partial run patterns, verify the actual reason for
impossibility; do not trust a precomputed list of 1,312 patterns.
Same-cut distinct translations must be separately ruled out.

### Affine solution families without polyhedral theory

For each fixed run shape the positive lengths give one/two integer mean
equations A z = b after subtracting lower bounds. A catalogue of nonnegative,
nonzero integer pumps r with A r=0 is given as data. Repeated pump subtraction
terminates because Σz decreases. Prove an elementary finite bound for every
irreducible residual:

1. Choose M ≥ largest pump coordinate, M ≥ 1.
2. Let H = {j | z_j ≥ M}.
3. For every possible H, supply either a pump supported on H (contradiction
   to irreducibility) or an integer functional w with w·A_j ≥1 for all j∈H.
4. The latter yields

       Σ_{j∈H} z_j ≤ w·b + Σ_{j∉H} max(0,−w·A_j)(M−1).

   Other coordinates are at most M−1. Thus all irreducibles lie in a finite
   explicit box. Verify the entire box (or a proved partition of it), and
   prove every irreducible is a known base or has a nonnegative affine
   coverage witness into one. Then restore the subtracted pumps.

This bypasses the rational extreme-point/cone decomposition argument in the
Python generator. The bounds may be wider than the original enumeration;
never assume those additional coordinates are already covered. If too wide,
branch on a blocker coordinate for each pump, and use more precise checked
linear inequalities to bound each branch. For low-rank systems, explicit
pivot elimination with checked divisibility can avoid cartesian enumeration.

The collision-source catalogue is then obtained by restoring the hidden
head from the normalized mean equation; the chosen pair's equations ensure
the hidden A,B remain constant for every pump value. The fixed rare head
must stay singleton. Extra normalizations are harmless, but do not need to
cover a slice-dependent normalization here: the original pair catalogue
enumerates each actual hidden A,B separately. Canonical merging/deduplication
of identical nonzero pump columns preserves represented family by summing
their parameters. A zero column may be dropped.

For one-edit neighbors, split edited position by whether in fixed base or a
pump block, then by pump index and finite within-block offset. In a pump block,
split its count into preceding and following independent counts plus the
one edited block, applying this split to **every** affected run. Split
zero-length support cases and impose new normalized mean equation with
the above pump checker. This is exhaustive independently of n.

### Cover trees and assembly

`checkCover F tree = true` implies every represented order N≥17 in the
relevant N mod 4 class is covered by a leaf. Nodes:
- Overlapping cone shifts: if N≥17, at least one parameter meets the
  checked pigeonhole lower bound, or base already ≥17.
- Residue splits: Nat quotient/remainder, with all residue vectors checked.
- Short-run splits: t=0 versus t=1+u; all positive-base filters justified.
- Order-class filter: decide whether length's affine residue can lie in
  the active core variant (gcd test has conservative soundness).
- Inclusion: explicit affine witness into a known connected family, or
  into an active core/bridge with verified class restriction.

Prove path DAG validity by induction on chronological path IDs. Start
family is forced where applicable, each intermediate contact is one edit
with free/color safety, final is a verified structural/private endpoint
or inclusion in an already connected family at the same gap. A referenced
prior path must have smaller ID; avoid cyclic assumptions.

Global palette: group by nonzero difference shape, then by gap. Only cross-gap
pairs inside the same shape need disjointness certificates. Verify every such
pair and every matching rotation, not only pairs appearing in a provided list.
Also certify exclusion from incompatible core/bridge/promoted orbits and
respect private and structural hub colors.

## 4. Replay hardening already independently audited

- `source_forall(w,P)` itself omitted checking a zero head slope. Add explicit
  fixed singleton head to every normalized private or ambiguity candidate.
- `global_collision_replay.py` replayed reservation compatibility and palette
  conflicts but did not itself check independent structural hub priority.
  Require all arbitrary halo nodes to be compatible with the hub's color
  policy, in addition to their exact reservation or ambiguity certificate.

The mixed-collision agent independently reran these guards: no hub compatibility
failures among selected seed/repaired/global/final palette vertices, and no
accepted fixed-base-singleton private-head candidate with a nonzero pump among
the scanned accepted path files. Preserve the stricter guards in the consolidated
replay and Lean specification. This addresses the missing checks, not the
unproved catalogue coverage theorem.

The two-edit formula for all 19 residual collision families in each variant
has a small explicit path and can either be proved parametrically directly
or fed through the same checker.

## 5. Practical file/compute budget

Current ordinary data already include roughly 1 MB of collision paths in
each variant, 1.26 MB of near-root families, ~186 KB of collision families,
and ~185 KB of sorted-root families, before cross-pair witnesses. Raw JSON
is unsuitable for one 512 KiB Lean submission. Use shared run-family IDs,
small coefficient records, compact binary/hex strings decoded by a proven
checker, and each shard comfortably below 512 KiB. Test 64–128 KiB pilot
shards with Lean elaboration and kernel reduction before fixing shard size.
Use kernel `decide` or explicit soundness proof terms, not `native_decide`
or untrusted external conclusions. Group by difference shape, partition
large cross-color groups, and avoid repeatedly unfolding long shared lists.
Prove chunk coverage and exact partition coverage once; top assembly imports
already proved subtheorems.

LTS reduction hypotheses may not have new helper definitions or excessively
long statements. Do not assume arbitrary imported helper modules or many
small external files are accepted. First verify official reduction and
checker constraints, and expose independent mathematical statements using
the actual allowed vocabulary; a separate reusable formal library may be
needed. Keep each independent check well under 30 min on the pinned toolchain.
No runtime or final file count is yet established.

The largest remaining formal effort is not the finite route edits themselves;
it is proving the catalogue generators exhaustive, integrating the private,
explicit halo and structural hub color mechanisms coherently, and linking
all of this to the already designed generic reservoir/core assembly.

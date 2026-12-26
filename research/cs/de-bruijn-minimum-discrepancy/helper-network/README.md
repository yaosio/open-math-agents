# All-order connectivity reduction for five-letter dense forced orbits

**New ordinary exact all-order reduction, not yet Lean.** The previous
kernel-checked theorem establishes a rare-head free helper for each
five-letter forced orbit with >6 nonzero twisted differences. The
previous independently checkable finite-pattern audit establishes
that a shared rare helper with two distinct normalized source phases
has source support <=10. See ../rare-collision-certificate.

The new theorem removes the *global connection problem for every
forced orbit whose support exceeds fourteen*. Such an orbit attaches
through a path of uniquely oriented, consistently star-colored free
helpers to a polynomial family of prescribed root helpers. The
paths are obtained by elementary sorting; no exhaustive search in
the order N. This does not solve the smaller exceptional subsystem.

## 1. The correct color of a canonical helper

Let a normalized integer source be W=(A,T), mean one, with entries
in I=[-1,2] or [0,3] and all low extremes before all high extremes.
It represents an actual forced register orbit (undo the rotation
at the cut between low/high, subtract one from the wrapped suffix,
and globally translate; the result uses 0,1,2). Conversely a
normalized phase from the preceding construction obeys these
conditions. A cyclic five-letter word H=(b,T mod 5) is a rare
helper when it is free and its first symbol b is absent from its
tail. As in the earlier rare-head result, a repairable tail has
exactly one rare repairing letter.

Assign a fixed common star anchor alpha, and depth
  depth(H) = alpha + (sum(H)-N) mod 5.
The source is uniformly colored, depth alpha, and the head edit
A->b adds b-A = sum(H)-N modulo five. Thus this is exactly the
depth needed to join the source to H. Every oriented one-coordinate
edit connecting two such helpers is color compatible: the depth
difference is the edit increment. The actual equal-tail contact
with these star buffers follows from the already Lean-verified
GenericTerminal.star_contact, by rotation and translation. These
colors are constant on each orbit once its oriented helper has
been chosen.

Crucially, the earlier rare-collision audit establishes more than
just different-source matching: its distinct-cut argument did not
depend on whether the source necklaces differ, so two different
normalized repair orientations sharing one helper orbit can occur
only when both sources have <=10 nonzero twisted differences.
Same-cut different translations were excluded by the separate
audit; with identical cut/translation, the tail and mean determine
the original head uniquely (integer residues have unique lifts in
[-1,3]). Hence every >10-support repair helper orbit has a UNIQUE
such oriented normalized repair. The depth definition above is
well-defined on this class; even if multiple sorting paths encounter
the same orbit, their colors agree. An edit that changes an oriented
helper above this threshold cannot give the very same orbit.

## 2. Local swaps with a hidden mean-restoring head

Fix a normalized source W=(A,T) and its rare helper b. Let S be the
set of tail integer letters, and keep b absent from the tail.
Mark each unique-occurrence tail symbol (r marks). Additionally,
for each missing helper symbol c, if its predecessor c-1 is b
then its witness remains automatically valid (the head is before
every tail letter and the successor is present). Otherwise choose
one witness consisting of two tail positions and mark them.
The marked positions never change. For |S|=4 there are no missing
symbols. For |S|=3 there is at most one tail-only witness. For |S|=2
there is also at most one tail-only witness, because one ordered
pair of two distinct symbols can witness only one missing residue,
and its reverse is not difference two modulo five. |S|<=1 is
impossible for a free helper (two present symbols leave adjacent
missing symbols). Thus at most r+2 marks for S size 2 or 3, and r
for S size 4.

Between adjacent marked positions we sort the tail with adjacent
transpositions; additionally split at a cut between low/high
extremes if both occur. During a swap of two unmarked original
tail symbols x,y, every original tail letter still occurs: unique
letters are marked, and at most one occurrence of each of the two
original symbols is temporarily removed. Witnesses remain unchanged
or automatic. Introduced tail symbols cannot invalidate any old
missing-letter witness. Hence all intermediate helper words are
free, provided b is never introduced.

To keep the source mean one, compensate every single change of
one of the two tail coordinates by changing its HIDDEN original
head A (not the helper b). The local move state is a pair (x',y')
with head A'=A+x+y-x'-y'. Head values must lie in J=I minus b
(if inside I), additionally excluding high when a low extreme
occurs in the tail. Tail coordinate values lie in K=I minus b,
excluding initially absent extremes, and excluding high on the
left of the low/high cut or low on the right. Thus every intermediate
source is normalized, including correct extreme order. Its mean
is exactly one. The helper edit changes exactly one actual tail
coordinate, since the head b never changes.

The finite integer audit swap_audit.py checks all support cases
(at most four possible tail letters, 5 marker choices, two
intervals, four head choices). Necessary mean feasibility is a
one-dimensional cone/gcd condition. Actual distinct-letter order
possibilities are summarized by the first/last precedence DAG,
as in the previous collision proof; source nonfreeness, helper
freeness and extreme order are checked from these summaries. For
each surviving case and each pair of distinct actual tail symbols
in either allowed region, BFS in the finite set of pairs with
A' in J finds a legal path (x,y)->(y,x). **All 32 cases pass,
maximum THREE single-coordinate edits per swap.** This is a
fixed finite proof of the local rule, independent of N.
The audit allows interior temporary letters not in S. Sorting
restores A and the tail multiset after each completed transposition.
The marked witnesses and initially present extrema are preserved
throughout, so the same rules continue to apply.

## 3. The sorted endpoint has bounded support

There are m<=r+2 marks for |S|=2,3; m=r for |S|=4.
Each unmarked sorted block contains only nonunique original
letters, so at most |S|-r distinct runs. If both extremes occur,
each side additionally excludes one extreme. If |S|=4 that
limits each block to <=min(3,4-r) runs; if |S|=3 and split, to
<=min(2,3-r) (a two-element region can contain at most two
of the original S). If |S|=2 with both extremes, each region has
at most one original symbol. There are at most m+1 unmarked blocks
without the extreme cut, m+2 with it. Summing marks and block
runs gives these upper bounds, checking integer r from zero up
to |S| (when all letters unique, there are no unmarked blocks):
  |S|=2 : at most 8 tail runs
  |S|=3 : at most 11 without split, 13 with split
  |S|=4 : at most 10 with split (both extremes necessarily present).
In particular the tail has at most 13 runs at the conclusion.
There are at most 12 changes inside it, one head-tail edge and
one twisted wrap edge. Therefore the final source has **<=14
nonzero twisted differences**.

Each intermediate single-coordinate helper edit changes the
normalized source in at most two coordinates (head and tail).
Each coordinate affects at most two incident differences, so
the support changes by at most four. For an initial >14 support
source, stop at the FIRST source reaching <=14. Its support must
be 11..14. All sources on this path, including the endpoint,
therefore have >10 support. Every helper orbit on the path
has its unique canonical depth, even if different paths intersect.
The sorting needs at most N(N-1)/2 elementary transpositions
and at most three helper edits per transposition.

## 4. Consequence for the original global assembly

Let prescribed root helpers be *all* rare-head helpers of normalized
forced sources with 11..14 nonzero twisted differences. The number
of such source difference necklaces is at most
sum(j=11..14) binomial(N,j) 4^j, even ignoring rotation and sum
conditions; each orbit has at most 5N orientations, so this is
a polynomial root family. Their star depths are uniquely determined.
Every forced source above support14 admits a path of free helpers
to one of these roots (first join the uniform forced source to its
own helper). The union of all these compatible paths is a graph
with every component meeting the prescribed root set. It admits
a spanning forest rooted at those roots, and arbitrary cycle-swap
attachment is sound by GenericReservoirJoin/ReservoirTransfer.

Thus it is SUFFICIENT to construct a connected valid initial
subsystem covering:
* all forced orbits with support <=14, including pure/core cases;
* all prescribed root helpers, with the canonical colors;
* the free neighbors of any covered nonflexible core orbit;
* any further dense rare helpers already used in the subsystem
  must have their canonical color, to avoid a conflict when
  attaching their forest components.
Then all remaining exponentially many dense forced sources can
be joined using the paths above, with no further global color
choices. Afterward the previously kernel-checked
GenericAssembly.finish finishes the free remainder. It is
important that constructing the initial subsystem is still open;
we have NOT proved every root can be connected using only sparse
states, or that a compatible small seed exists automatically.
The theorem is a polynomial FAMILY OF SPECIFIC REQUIRED ORBITS
and endpoint conditions; not yet a polynomial-time decision
algorithm for the original infinite family.

## Validation

mean_helper_graph.py is an independent direct small-order census:
form all private oriented rare helpers, connect them when they
differ in exactly one coordinate. At N11 there are 1024 >10
support sources, all reach <=10 with nonincreasing support.
At N12 all 13,312 dense sources do (13,307 have an immediate
strict decrease); only two dense-containing components, both
meet sparse helpers. These exact counts are finite evidence for
a sharper bound, not required for the sorting proof.

sort_to_root.py implements the constructive algorithm and verifies
actual intermediate source mean/range/extreme order, nonfreeness,
helper freeness, marker absence, and single-coordinate edits
on deterministic sampled ternary words. It checks first-crossing
root support 11..14. No random test is used as justification for
the finite local audit. See scripts and logs.

The all-order connectivity reduction is ordinary exact
mathematics plus a tiny independently executable finite audit;
not yet a checked Lean theorem. No full H4 solution claimed.

## Stronger reduction: quartic explicit root catalogue (supersedes degree 14)

We need not stop at support 14 if the helper's color remains unique.
Continue sorting through ALL private helpers (including support<=10).
Stop immediately BEFORE the first ambiguous helper; otherwise stop
at the fully sorted endpoint. All private helper colors remain
consistent, independently of support. Ambiguous helper orientations
themselves are generated by the earlier fixed cubic run-pattern
audit. The generator in oriented_collision.py deliberately retains
distinct orientations even if they came from the same source
necklace. Thus every possible preambiguity stopping root is a
one-tail-edit predecessor of one of O(N^3) oriented collisions.
There are at most 4N candidate edits; solve the original hidden
head uniquely from the tail mean, validate interval, extreme
order, free/nonfree conditions and rarity, then exclude ambiguous
keys. This creates at most O(N^4) private roots. There is no need
to enumerate arbitrary support-14 necklaces.

For the fully sorted endpoints, the finite run catalogue in
sorted_root_patterns.py improves the degree bound much further.
Mark unique letters; choose the FIRST occurrence of the witness
predecessor and the LAST occurrence of its successor. Before
the first mark that predecessor cannot occur; after the last
mark that successor cannot occur. If both extremes occur, align
the cut immediately after the marked last low or before the
marked first high, whenever possible; then the gap between
the cut and that mark is necessarily empty. Otherwise choose
the cut as before. The sorting algorithm is updated accordingly.

The catalogue enumerates the 32 valid support cases, every
subset of unique letters, every possible order of the at most
four distinct marked letters (witness marks coincide with
unique marks if needed), and positions of the extreme cut.
For each gap its permitted letter set determines a sorted
block with nonnegative lengths for each allowed letter. All
actual sorted endpoints are represented by that finite catalogue.
After fixing marks, the variable run lengths obey the two
equations for total length and total mean. The rank of the two
rows (one, letter value) is exact, and allowing every possible
run slot only increases kernel dimension. The catalogue has
620 maximal-domain patterns, at most six variable run slots,
and **maximum FOUR free length dimensions**. Thus fully sorted
roots are O(N^4) also.

Together all private normalized helpers connect to roots in a
quartic explicit catalogue, and exceptional forced sources
are only the no-head or ambiguous sources from the earlier
quadratic/cubic catalogues. The resulting sufficient initial
terminal subsystem therefore has O(N^4) prescribed root helper
orbits (unique known colors), O(N^3) prescribed exceptional
forced orbits, and the necessary nonflexible core/boundary
conditions. As before we must still find a compatible connected
initial subsystem; its other allowed free vertices have not
yet been bounded in number. No claim of a solved conjecture.

Exact concrete generation, with no enumeration of ternary
representatives:
* N12: 1,220-ish exceptional forced (exact 1,222), 9,482 private roots.
* N20: 6,312 exceptional forced, 94,891 private roots in 6.1--8.8s,
  while 3^20=3,486,784,401 ternary words precede quotienting.
* N30: 22,852 exceptional forced, 544,650 private roots in 49.2s,
  versus 3^30=205,891,132,094,649 ternary words.
Generated 300 deterministic random forced representatives each
at N12,20,30 and independently checked their entire actual sorted
paths; every nonexception source reached a member of the computed
private root catalogue (either sorted or preambiguity). See
verify_quartic_paths.log. These finite tests corroborate the
all-order combinatorial proof; they are not its justification.

Reproduce the preceding rare_collision_parametric.py first to
generate its pattern JSON. Then run:
  python3 swap_audit.py
  python3 sorted_root_patterns.py
  python3 quartic_roots.py 12 15 20
  python3 verify_quartic_paths.py 12 20 30
The scripts expect the sibling rare-collision-certificate directory
(collision-work is accepted for the local development layout).

## Further refinement: global sorting, cubic sorted endpoints,
## and compatible-voltage collision handling

Splitting at the extreme cut is not necessary. For an adjacent
numeric inversion x>y, the pair cannot be (high,low) because the
original normalized source has all lows before highs. In a local
swap allow all interior symbols except marker b, and permit
an extreme only if it belongs to the pair x,y. If x is high,
there is no low after the pair; if y is low, no high before it.
Throughout the local swap the other extreme cannot be introduced.
Thus every intermediate respects extreme order. The hidden head
domain J is unchanged. The finite audit global_sorted_patterns.py
checks all 82 relevant inversion cases among the 32 valid support
cases; all succeed, max three one-coordinate edits. This makes
global ascending sorting between marks valid without a cut
separator.

To count sorted endpoints, mark unique tail letters and first/last
witness positions as before. Each unmarked block is sorted.
For extreme order, at most one block may straddle the cut; it is
allowed both extremes, while earlier blocks exclude high and
later blocks exclude low. If the cut is at a marked position no
block needs both. The finite catalogue has 896 maximal-domain
patterns. When all run symbols' deviations from mean one have
the same sign, total count of nonzero deviations is bounded by
the constant head/mark contribution; only value-one slots can
grow. Otherwise the two exact length/mean equations remove
two free variables. The audit gives at most **THREE unbounded free
dimensions** (max six run slots). Hence fully sorted roots form
a cubic candidate family. Ambiguity-predecessor family is still
quartic; together global root choices remain O(N^4).

Shared helper orientations only conflict if their required depth
gap is DIFFERENT. A helper with unanimous gap across orientations
can join multiple uniformly buffered forced sources. The cubic
collision catalogue computes this exactly, so now stop before
a genuinely inconsistent-gap helper only. The same-gap cases
remain valid even when orientations differ: an actual one-edit
connection changes gap by the nonzero edit increment, and the
common color is well-defined at either orientation. At N12 there
are 373 inconsistent helper keys vs 560 total collisions.

The improved roots_global.py generator finds (N20) 77,412 private
or color-compatible root keys and 4,302 exceptional sources;
N30 430,356 roots and 15,422 exceptional sources. Actual sampled
global sorting paths validated independently against these
catalogues at N12,20,30. A graph on root helper orientations, with
edges for one edit and equal-orbit identification, has 3,994
components at N20, only one large component of 73,104 roots.
Local sorting/neighbor-then-sorting joins reduce the count to
3,067 with 74,346 in the largest. Subsequently allowing a single
arbitrarily colored FREE halo vertex between two root vertices
joins every other component: 3,066 two-edge bridges. They are
validated with the inverse rare-repair oracle for the halo orbit
(all phases/translations; if reserved, the required gap must
agree; inconsistent or conflicting labels rejected).
**The entire quartic N20 root network is connected** at a
consistent gap; N12 also all 8,142 roots connected.
N20 overall connected free network includes 96,935 distinct
orbits (roots, sorting paths and halo nodes), enormously fewer
than the exponential orbit universe. This is a finite exact
constructive graph result, not a universal connectivity proof
for every root catalogue.

## Absolute anchor flexibility and actual symbolic core contacts

Gap = depth - anchor modulo five. For an oriented edit of
increment delta from u to v, the target gap must be g+delta.
There are two valid ways to transfer one buffer token:
  * keep anchor A, change depth D to D+delta;
  * keep depth D, change anchor A to A-delta.
They are realized by translating the equal-tail contact to align
either the removed unit with the old depth, or the added unit
with the old anchor (direct star-token algebra). Consequently
each such graph edge permits the next anchor to be either A
or A-delta. Along any path of FOUR nonzero increments modulo
five, those independent shift choices reach every absolute anchor:
a proper nonempty subset of Z/5 cannot be invariant under
translation by a nonzero element, so adding {0,-delta} increases
its size until it is all five. This elementary lemma generalizes
to prime q with q-1 nonzero increments. It concerns ABSOLUTE
anchor, not the gap, which is already determined by the edit.

Existing symbolic core generator builds 16 whole register orbits,
7 successor cycles for N12; 20 orbits, 9 cycles for N20. No
overlap with the root/halo network in either case. Direct
star-only contacts reach only a few core cycles. Testing
constant safe nonstar buffer moves toward uniform reaches six
of nine N20 cycles; remaining three have a uniform-buffer
forced neighbor. Including those first steps followed by a
free edit gives explicit short contacts from ALL nine N20
core cycles (and all seven N12 cycles) into the connected
root network. Buffer safety is exactly tested using global
singleton maximum and adjacent-pair min/max over all orbit
phases/translations; transfer vectors are checked at each step.
The absolute anchor conditions for these short contacts are a
separate requirement; two core cycles 2 and 4 demand different
anchors at their shared direct contact, but they have a separate
compatible direct core-core swap, so only one of those contacts
is needed. This is being tested by exact five-state spanning-tree
dynamic programming in anchor_tree.py. The entire terminal
subsystem is NOT yet established: remaining exceptional source
attachments and all free neighbors of the non-star core/bridges
still need to be dealt with, with jointly compatible colors.
This is meaningful progress on the actual core connectivity
obstruction rather than the previous matching-only relaxation.

Core generator/dependencies already archived in sibling
five-symbolic-core. Copy db_symbolic_five_core.py, db_A_pair_gadget.py
and its three original source JSONs to helper-network/core before
running python db_symbolic_five_core.py 12 20 there.
Run roots_components.py 12 20, connect_root_components.py 12 20,
halo_connect.py 12 20, connect_core_forced.py 12 20, anchor_tree.py.
Generated graphs and witnesses are reproducible; large intermediate
arrays are not needed as input. See all logs for exact scope.

The exact anchor alignment test succeeded on the FIRST BFS tree in
both orders: N12 all 7 core-cycle attachments with 9,107
network orbits, N20 all 9 with 96,946 network orbits. For N20
there are 198,481 edges in the connected free network and 8
distinct fixed-anchor terminals after using the direct core-core
swap 2--4. Bottom-up DP computes the allowed anchor mask for
each tree node by projecting each child's allowed mask under
{a,a-delta}; a top-down selection supplies and checks each
actual edge relation and every terminal. N20 construction and
assignment took 8.258 seconds after the root generation.
This closes the absolute anchor compatibility of those chosen
core paths. It does NOT settle the remaining exceptional forced
orbits or boundary closure, and no full N20 witness or Lean
proof is claimed.

## Verified complete order-12 seed (ordinary proof of existence)

The prior tentative core connection had a subtle flaw: at N12 one
nonstar bridge orbit was subsequently reused by a star halo route.
The new connect_core_forced.py reserves every nonstar/forced bridge
as the core grows and excludes it from all later star paths, including
candidate nonstar chain vertices during route search. Both N12 and N20
still connect every core cycle with the corrected algorithm; the old
script is kept as diagnostic only.

For the exceptional source family, attach_exceptions.py obtains every
normalized mean-one representative of each source (without enumerating
ternary words), tries every one-coordinate free edit, and assigns the
required gap from its edit increment. It protects existing and reserved
canonical helper colors, and tries direct contacts, canonical sorting
routes, one-/two-edit free halo bridges and alternate orientations
with correct sum. N12 initially had one real blocked source with
twisted suffix 41004, whose two possible free helpers demanded gap 3
but were privately assigned gaps 1 and 2. Promote exactly one of
these sparse helpers (zero-padded suffix 43304) as a special block
with selected gap 3; its canonical owner (suffix 44204) becomes an
extra exceptional forced source. The root catalogue now includes
all private predecessors of that promoted repair, so paths never
require its old private gap. This is the same sparse-blocked-root
argument as for inconsistent collision orbits, not a silent recolor.
Regenerate the network under DB_EXTRA_BLOCK_SUFFIX=43304:3.
The promoted owner has other free neighbors. **N12 now attaches all
849 exceptional sources** (11 already in core/forced bridges, 838
new) without a single residual source. N20 after the same promotion
has one residual source, not zero.

Nonflexible boundary closure is exact: only FREE nonflexible orbit
neighbors matter in GenericAssembly.Inv.boundary. The N12 symbolic
core and nonstar bridges have two such free orbits, with 75 distinct
free-neighbor orbit keys. 62 were not yet included; all 62 attached
via one-edit halo links. New halo vertices carry star buffers, so
do not increase the nonflexible boundary. All old core cycles,
exceptional sources, prescribed root helpers and nonflexible free
boundary now form one compatible connected terminal subsystem.

build_terminal.py creates an actual compact certificate: the complete
symbolic core permutation and state buffers, one representative and
constant buffer for each ordinary whole register orbit, and integer
pairs of actual equal-tail swap endpoints. It rebuilds the free graph
including the new exception/boundary paths; the exact anchor-mask
tree DP supplies actual colors, and translating each one-coordinate
edit gives actual equal-tail witnesses with the prescribed buffer
transfer. Uses direct compatible core-core swap between cycles 2 and
4 rather than conflicting anchors on their shared network target.

verify_terminal.py is an independent representative-level checker:
* checks all core cycles, F-stability, transition recurrence and safe
  histograms; checks constant buffer safety of every ordinary orbit
  over all phases and translations using exact histogram extrema;
* freshly derives canonical twisted-necklace identities, verifies
  every actual same-tail witness and buffer transfer, and union-find
  connectivity of all core-cycle and whole-orbit parts;
* regenerates the entire quartic root catalogue and exceptional
  forced set; checks all required orbits present;
* independent inverse private-colour oracle, using unique-head
  phase histograms and integer lift/mean/extreme order, checks that
  no included free orbit conflicts with any compatible normalized
  repair (8912 reservations verified);
* independently enumerates every free one-edit neighbor of all
  nonflexible free orbits; all 75 are present;
* independent direct ternary representative census at N12 (531441
  ternary words): 177142 forced orbits, EVERY one either already
  in the seed or has a compatible rare helper; 176286 of the latter.
The direct census is a cross-check in addition to the all-order
quartic root proof; it does not enumerate 5^12 words.

**VERIFIED TERMINAL SEED 12**, 10,975 ordinary whole orbits,
16 core whole orbits / 7 core successor cycles, 10,981 actual
compatible swap witnesses, exact independent verification in
6.791 seconds, 140 KiB compressed certificate. Together with
the ordinary all-order private-helper sorting reduction and
the previously established cycle-joining / generic terminal
completion theorem, this establishes existence at order N=12,
five letters, discrepancy exactly 12 (pure run gives lower bound).
It does NOT require constructing the 5^12=244,140,625-letter word.
This is an ordinary constructive/exact proof with a compact
verifiable certificate; it has not been packaged into Lean,
and H4 for arbitrary order and alphabet is still open.

Regenerate from scratch (promotion is essential):
  export DB_EXTRA_BLOCK_SUFFIX=43304:3
  python3 roots_components.py 12
  python3 connect_root_components.py 12
  python3 halo_connect.py 12
  python3 connect_core_forced.py 12
  python3 attach_exceptions.py 12
  python3 cover_boundary.py 12
  python3 build_terminal.py 12
  python3 verify_terminal.py terminal-seed-12.json.gz
The symbolic core JSON must already have been generated from its
three small source files as explained above. The certificate's
promotion scope is embedded and imposed by the independent checker.

The compressed order-12 seed is stored as three raw binary Git blobs
with suffix .part00 through .part02. To replay the archive, concatenate:
  cat terminal-seed-12.json.gz.part* > terminal-seed-12.json.gz
  python3 verify_terminal.py terminal-seed-12.json.gz
The checker requires only the previous rare-collision pattern generator
and its generated JSON; it does not need the large intermediate root
network or symbolic core inputs to reconstruct the submitted seed.
The original compressed SHA-256 is in terminal-seed-12.sha256.

## Complete order-20 proof by the same compact terminal method

The first special promotion of zero-padded 43304 to gap 3 fixes
the same genuine forced-source conflict at N20. Of 4,303
exceptional sources under this promotion, 15 are already covered
by the symbolic core and its auxiliary bridges, 4,287 attach
automatically, and one remained after the initial short-halo pass.
The last source has twisted necklace
00000000002020000023 and many available free neighbors (no genuine
reservation obstruction). resolve_residual.py examines its full
set of gap-compatible orientations instead of just a few: 680
oriented starts, and a three-vertex halo path resolves it in
0.043 seconds after generation. Thus all exceptional forced
sources are covered. The two nonflexible free core/bridge orbits
have 139 free-neighbor targets, 128 missing after forced attachment.
All 128 join via one-edit halo paths, leaving zero boundary misses.

The terminal builder includes the resulting star network of
102,086 orbits (203,623 edges), 6 constant nonstar/forced core
bridge orbits, and the actual core contacts. The FIRST exact
five-state tree DP aligns all eight independent prescribed
anchors (core cycles 2 and 4 have a direct compatible swap).
The resulting seed has 106,380 ordinary whole orbits,
20 symbolic core default orbits, 9 core successor cycles,
and 106,388 actual equal-tail compatible swap witnesses.
It is NOT a full word; it is a concrete initial terminal subsystem.

Independent checker verify_terminal.py verifies the compressed
artifact, including all actual swap transfers and connected parts,
all orbit buffer safety, all 77,427 computed root conditions,
all 4,303 exceptional forced sources, 93,884 independently
reconstructed private colour reservations, and complete boundary
closure for the two nonflexible free orbits (139 targets).
It reports **VERIFIED TERMINAL SEED 20** in **18.309 seconds**.
This, together with the proved all-order root reduction and generic
terminal extension argument, is an ordinary exact proof that a
five-letter order-20 de Bruijn sequence of minimum discrepancy 20
exists. It avoids enumerating the 5^20=95,367,431,640,625-letter
word or even the 3^20=3,486,784,401 ternary representatives.
The checker verifies the polynomial root catalogue rather than a
direct forced census at N20. No Lean proof is claimed; H4 still
requires all orders and alphabets, not just these two orders.

The compressed certificate (1,641,516 bytes) is stored in raw
binary Git blobs part00..part27. Concatenate and run:
  cat terminal-seed-20.json.gz.part* > terminal-seed-20.json.gz
  python3 verify_terminal.py terminal-seed-20.json.gz
The independent checker reads the promotion scope from the
certificate and regenerates the finite root/exception catalogue.
SHA-256 recorded in terminal-seed-20.sha256. Reconstruct from
scratch by the same order-12 commands with N=20, inserting
  python3 resolve_residual.py 20
after attach_exceptions.py and before boundary coverage.

## Universal marker-hub lemma (new direct connectivity approach)

See [marker_hub_theorem.md](marker_hub_theorem.md). One connected star-colored region is provably safe at every N>=8 without enumeration of its exponential size; it takes only O(N) edits to join its words. Coverage of all remaining families and core avoidance still require proof.

## Complete independent order-30 terminal replay

On Dec 26, the same all-order root/terminal reduction gave a
complete exact ordinary certificate at N=30, without enumerating
5^30=931322574615478515625 words or 3^30=205891132094649 ternary
representatives.

- 430381 root obligations, 15423 exceptional forced sources;
  all four remaining exceptions joined by three-vertex paths.
- 592146 free-network vertices, 1209679 verified candidate contacts.
- 12 core cycles, 25 default core orbits, 8 nonstar bridges.
  The direct compatible core link is 2--5 instead of 2--4,
  exposing a hardcoded assumption in the former builder. The
  revised builder discovers compatible core edges and takes a
  spanning forest before imposing absolute anchor requirements.
- 607557 ordinary whole orbits, 607568 actual same-tail swap
  witnesses, 553106 consistent private reservations, complete
  108-target nonflexible boundary.
- Independent verifier: **132.98 seconds**, no cached root catalogue.
  Construction: several minutes. Not yet a Lean checking file.

The complete seed can be regenerated from the archived sources;
the gzip was 12388347 bytes (SHA-256
0750df60b2003b4ed06c5db57d1637a7829c290921b660eaf1a0881e4d18eed0
for the original gzip; timestamps and set iteration ordering can
change the byte digest without changing the verified mathematics).
To reproduce, copy core sources as described above, set
DB_EXTRA_BLOCK_SUFFIX=43304:3 and optionally DB_CACHE_ROOTS=1
for the *constructor only*, run:
```sh
(cd core && python db_symbolic_five_core.py 30)
python roots_components.py 30
python connect_root_components.py 30
python halo_connect.py 30
python connect_core_forced.py 30
python attach_exceptions.py 30
python resolve_residual.py 30
python cover_boundary.py 30
python build_terminal.py 30
env -u DB_CACHE_ROOTS python verify_terminal.py terminal-seed-30.json.gz
```
The core generator must save the N30 JSON (increase its old
N<=20 output condition; the updated source is also archived).
See the corresponding logs for the original run.

The all-order marker-hub lemma above now handles all rich normalized
marker-3 helpers, including tails with -1, by a deterministic
path of <=2N edits. A coherent enlarged hub with a 0-before-1,
1-before-2, 2-before-3 witness also handles some marker-4
helpers. These are research reductions, not the full H4 theorem.

## Symbolic all-order root catalogue and structural hub

See [symbolic_root_reduction.md](symbolic_root_reduction.md) for
the finite semilinear reduction: 2,442 sorted + 14,354 near-collision
root families, independent of order N. The near family is a sound
overapproximation, not restricted to inconsistent collisions.
The original root census at N30 has 430,422 orientations.
The [marker hub theorem](marker_hub_theorem.md) and latest weak
region handle 429,898 of those within two normalized edits of
a general structural region. The parameterized proof checker
then discharges whole infinite families at once. Full H4,
exception family assembly and anchor synchronization remain open.

## Core-contact and sparse-halo progress

[Uniform portal and core contact theorem](hub_anchor_theorem.md):
all recurring pair gadgets, half triple, and fixed base cycles now
have explicit symbolic contacts to a uniform forced orbit for N>=17,
including two short nonstar bridge chains established by exact
affine safety/private-absence audits. This removes the absolute
anchor DP for the core, conditional on global forced connectivity.
Only a small number of nonflexible free bridge boundary templates
remain, plus the unresolved forced attachments.

[Canonical sparse-U prototype](canonical_U.py) defines globally
coherent colors by private reservations first, then structural
score and minimum gap. The rare-cut and U-cut tests reduce all
phases to last/first occurrence of each letter, respectively.
The corrected finite free-only census attaches 512 of 534 nohead
sources at N30, 18 via existing core/nonstar orbits and 4 unresolved.
For N nonzero mod5 the canonical policy alone leaves many failures.
canonical_U_symbolic.py and exception_canonical_symbolic.py prove
1,968 residue/size-partitioned nohead path leaves (not all families).
affine_orbit_conflict.py conservatively checks cross-template color
collisions using fixed nonzero-difference signatures, exact row
congruences and rational cone feasibility. The arbitrary halo
palette then proved 234 additional symbolic nohead leaves, with
all previous selected colors retained. The explicit core bridges
are symbolically disjoint from these chosen paths. The solver
still has unresolved leaves and must not be treated as a full proof.

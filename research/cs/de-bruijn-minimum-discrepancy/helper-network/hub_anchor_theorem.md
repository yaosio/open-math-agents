# Uniform-gap portals remove the absolute-anchor synchronization problem in the rich hub

Ordinary all-order theorem, not yet formalized in Lean. This removes
the need for a per-order spanning-tree anchor DP once prescribed
core contacts have been brought to distinct rich-hub vertices.

For five symbols, define H_N as the coherent oriented words
(3,T), T over {0,1,2} with each letter appearing at least twice.
These have a unique compatible star gap g=sum(w)-N mod5, and their
orbits are distinct whenever their oriented words are distinct.
For nonzero g write a star buffer as
z=1+e_a-e_(a+g). The anchor is a. At gap zero the buffer is uniform
regardless of a. A one-letter edit by delta changes g by delta;
with equal anchor at both ends there is a compatible actual
same-tail contact (the previously proved star_contact lemma).
An edge between a uniform buffer and a nonzero star is therefore
compatible with ANY anchor of the latter.

**Theorem.** Suppose N>=10, and prescribe arbitrary anchors at
M distinct nonzero-gap vertices of H_N. If N-7>2(M-1), there is
a connected star-labeled graph spanning H_N that respects every
prescription. The construction only uses one-coordinate edits.
No search over absolute anchors is required.

## 1. Each prescribed star gets a separate uniform portal

Keep two mandatory occurrences of each of 0,1,2 in the tail and
call the other L=N-7 positions surplus. There are at least three.
Given a nonzero gap, if any single surplus position can be edited
to give gap zero, use that direct edge: no interior is needed.

Otherwise, for any pair of distinct surplus positions, values
x,y can be replaced with u,v in {0,1,2} so u+v=x+y-g mod5,
since 0..4 is exactly the set of possible pair sums. Neither
replacement can be a no-op: if one were, the other would be a
direct one-edit uniform portal, contrary to the premise.
Both edits preserve mandatory counts. Order surplus positions
cyclically and use pair (i,i+1) for each. There are L distinct
first-edit interiors, all with nonzero gap; endpoints are uniform.
For L>=3 the edited unordered pairs are distinct as well.

Process the M prescribed vertices one at a time. Avoid other
prescribed nonzero vertices and the at most one interior already
chosen for each prior prescription. Fewer than 2(M-1)+1 nonzero
vertices are forbidden, so L>2(M-1) ensures a choice. Uniform
endpoints may coincide freely. Give each interior its starting
prescription's anchor. This constructs M compatible individual
paths to gap-zero portals.

## 2. Gap-zero vertices at the same integer sum are connected

A two-edit path preserving total integer tail sum has one
nonzero-gap intermediate, unless the edit is trivial. Its two
uniform endpoints allow that intermediate ANY anchor, including
one already prescribed or used by the previous step.

For a fixed count vector, swaps of two different tail letters
connect its permutations. If either swapped letter has surplus,
perform the edit removing that letter first, then the reverse
replacement. Mandatory counts remain satisfied. If both letters
are at their mandatory counts, use a third surplus letter z as
a temporary swap position: three ordinary transpositions via z
realize the desired swap between x and y while restoring z.
Every sub-swap involves the surplus z and is a valid two-edit
uniform-to-uniform path.

For different count vectors of equal length and sum, c2-c0 is
fixed. The counts vary by integer steps (+1,-2,+1) or its
reverse, achieved by changing two surplus 1s into 0 and 2,
or by changing a surplus 0 and a surplus 2 into 1s. If the new
vector has each count>=2, the edits can preserve those counts
throughout. Thus each fixed-sum set of uniform hubs is connected
by two-edit bridges. Reusing a bridge intermediate does not
cause any anchor constraint, because both endpoints are uniform.

## 3. Connect adjacent feasible integer sums of uniform words

For a tail of length N-1, keep mandatory 0,0,1,1,2,2 (sum 6).
Its L surplus letters may have any sum s in [0,2L]. Uniform
hubs are precisely those with tail sum congruent to N-3 mod5.
For consecutive feasible uniform sums S and S+5, write s=S-6.
Then 0<=s<=2L-5. Choose three surplus positions with values
0,0,x where x=0 or 1, and distribute the remainder among the
other L-3 positions; choose x=0 if s<=2(L-3), otherwise x=1.
The edits 0->2, 0->2, x->x+1 give a three-edit path to sum
S+5. The two internal sums are S+2 and S+4, nonuniform.

There are many independent realizations of the same bridge:
fix the three edited positions and permute the unchanged
N-4 positions. These contain two mandatory copies of each
letter. There are at least binom(N-4,2) distinct permutations
(choose a letter of minimum count, between 2 and one third
of the unchanged length). Intermediates from different
permutations differ at unchanged positions. Internal sums
of different adjacent-level bridges never coincide.
Since the first step has used at most 2M nonuniform vertices,
and binom(N-4,2)>2M under the theorem's hypothesis, select a
bridge with both interiors unused and give both a single
arbitrary anchor. Do this BEFORE choosing within-level bridges;
their one-intermediate flexibility then accommodates all reused
labels, including the newly selected inter-level interiors.
All uniform hubs now lie in one connected graph.

## 4. Finish

The prescribed paths attach to that uniform backbone. H_N
itself is connected by the independent surplus-swap argument
in marker_hub_theorem.md. Add any as-yet-unlabeled H_N vertices
by a spanning-tree extension from the connected labeled set,
retaining the already chosen anchor along each new edge.
Since every previously labeled vertex is already connected,
there is no new anchor constraint in this extension.

The result is a global connected labeling, with arbitrary
prescriptions at the M starting vertices. It also supplies a
direct mechanism to synchronize the five-letter core's
O(N) absolute buffer anchors, conditional on getting them to
distinct rich hub entrances without competing labels along
their non-hub paths. The theorem does not itself supply these
entrance paths, prove core/palette disjointness, cover every
exceptional forced family, or establish H4 for larger alphabets.

## All recurring weight-pair gadgets connect through a uniform forced orbit

A stronger separate structural result removes the linear number
of recurring core gadgets from the absolute-anchor problem.
For each paired isolated-weight gadget A_w,A_(w+1) of the earlier
explicit pair construction, consider the B orbit at phase
t=N-w-1, where its state is

    v = 3^(w+1) 1^(N-w-1),  z=(2,1,1,1,0).

The pair construction prescribes exactly that buffer at this
phase. Compare the equal-tail word

    u = 4 3^w 1^(N-w-1).

The contact update z+e_(3+1)-e_(4+1) is uniform, so swapping
the two outgoing edges gives an actual compatible contact to a
uniform u-orbit (same-tail and buffer transfer exactly as checked
by GenericTerminal.star_contact/its underlying transfer).

The u orbit is NOT a core orbit: its cyclic nonzero twisted
difference signature is (1,1,2), with zero runs 0,w-1,N-w-2
(up to rotation). Every A_j has signature (2,2), and none
of the finite pumped base or even half-triple helper signatures
is (1,1,2), as checked by symbolic_core_catalogue.py. Different
w give distinct u-orbits. Thus no competition with another
nonuniform core buffer at this contact. A uniform forced-orbit
attachment may use any later star anchor; all these paired core
cycles now impose **no absolute anchor prescription**.

For completeness u is forced and has a particularly simple
normalized source. A twisted rotation/translation gives the
ternary representative 2^(N-w-1),1,0^w. For the paired weights
the mean-one-normalizing cut is r=2w+1. Write a=N-3w-2.
If a>=0, the normalized source is

    W=1^a 0 4^w 2^(2w+1);

if a<0, it is

    W=4^(N-2w-1) 2^(N-w-1) 1 0^(-a-1).

Here 4 is the lifted -1 symbol. Neither W contains the
missing marker 3, and all 4 precede all 2, so the missing-3
witness 2-before-4 is impossible. This verifies the u-orbit
is indeed forced. In the standard uniform forced attachment
system, it is included along with every noncore forced orbit;
hence each paired core cycle attaches automatically once that
system is connected. No need to construct N-dependent
absolute-anchor routes for the paired gadgets.

Moreover an explicit direct route covers all but a constant
boundary band even without using the full forced-source theorem.
If a>=3, h=(3,W.tail) is a normalized private repair with two
or more 1s and one 0; edit one lifted -1 to 0, lowering the
hidden head from 1 to 0, and the result is a rich marker-3 helper.
If a<=-3, c0>=2 and the tail has one 1; edit a 2 to 1,
raising the hidden head from -1 to 0, also making it rich.
In both families the initial private helper color passes the
all-parameter rare-reservation audit, not just finite tests:
templates (length and parameter increments) are
  [(3,1,00),(1,2,01),(0,1,00),(4,3,10),(2,7,20)]
and
  [(3,1,00),(4,1,01),(2,6,12),(1,1,00),(0,2,10)].
Their fixed nonzero signatures cannot meet the core catalogue.
The remaining a in {-2,-1,0,1,2} gives at most five
boundary families; they still have the uniform contact, but
require an additional forced-source connection. Finite contact
and normalization controls checked every paired gadget N12..50.

The only remaining absolute anchor prescriptions are therefore
from a bounded number of pumped base and even half-triple
components (and any separately chosen nonuniform bridges).
These are not yet fully connected by all-order symbolic
entrances; the rich-hub portal theorem above applies once they
have been routed to distinct hub entrances.

## Stronger result: every core cycle has a uniform forced contact (N>=17)

The symbolic core can in fact avoid all absolute-anchor prescriptions
entirely. The uniform pairing contacts above reduce all recurring
weight pairs to the uniform forced subsystem. The remaining fixed
base and half-triple cycles admit the following fixed affine contact
templates, checked by exact all-parameter buffer safety.

- base_core_uniform.py identifies uniform forced contacts for three
  of the five base-5 cycles and four of the six base-7 cycles.
  Pump the source vertex's corresponding coordinate in its
  original default orbit; the buffer is inherited. The chosen
  equal-tail neighbors are noncore forced uniform orbits in every
  N>=12, by fixed support nonfreeness and symbolic orbit disjointness.
- half_core_uniform.py supplies a uniform forced contact for the
  one even half-triple cycle, pumping the two prescribed positions
  equally. All absolute anchor constraints from this cycle vanish.
- base_nonstar_contacts.py handles the remaining two cycles in
  either base, with at most two constant nonuniform free bridge
  orbits before reaching a uniform forced endpoint. It gives
  fixed affine words with base length 17 and one independent
  neutral run growth parameter. Each bridge edit transfers one
  unit from an excess to a deficit in the buffer (the edit delta
  equals excess-letter minus deficit-letter mod five).
  The contact configuration is verified for ALL N>=17:
  (a) every ordinary bridge buffer is nonnegative with total 5;
  (b) all default phases and alphabet shifts satisfy the safety
      inequalities by symbolic_buffer_safe.py;
  (c) every nonuniform bridge has NO normalized rare private
      reservation (symbolic_no_private.py);
  (d) all bridge orbit families are disjoint from the core and
      from one another within each base choice, via the exact
      symbolic twisted-difference collision checker;
  (e) each last vertex is a uniform forced orbit, hence included
      in the uniform forced subsystem if it is connected.

The all-parameter safety checker exploits the fact that count
histograms vary linearly while a twisted cut moves through a
constant-symbol run. Every inequality is linear in the position
of that cut, so only its endpoints are needed. The resulting
inequalities are affine in nonnegative pump parameters and are
proved by nonnegative constants and coefficients. The private
absence checker tests all possible rare heads and normalized
mean equations by exact integer feasibility, not sampling.

Initial independent finite controls replayed all selected core
contacts N17..30 against the actual core buffers. The symbolic
nonstar bridge families do not overlap any of the then-existing
1,968 canonical nohead path certificates or 234 arbitrary-halo
path certificates (even the conservative rational collision
test proves disjointness).

All base and paired/half core default orbits are forced. Thus
the only new free nonflexible boundaries are the constant
nonstar bridge orbits: two in the base-5 case, one in the base-7
case. Star intermediate bridges are flexible. Any boundary
neighbor still must be covered by a compatible ordinary orbit;
that is a separate, now fixed-template family problem.
The earlier anchor portal theorem remains useful independently,
but this stronger uniform-contact result means it need not
be invoked for these core components if the complete uniform
forced and free-boundary subsystem is connected.

This is an all-order *core-contact* construction for N>=17,
NOT a complete de Bruijn proof. The remaining global forced
attachments, nonstar boundary, symbolic core validity and
full Lean packaging/general alphabet cases are still required.

## Nonstar boundary also has a fixed finite symbolic catalogue

nonstar_boundary_symbolic.py applies the same pumped-run edit
decomposition to all free neighbors of the two base-5 and one
base-7 nonstar bridge orbit templates. Alphabet shifts and
twisted cuts commute with coordinate edits, so editing one
representative covers every adjacent orbit. It produces just
145 affine families for base-5 and 71 for base-7 (max base
length 19). Independent explicit neighbor-key checks at
N17,20,25,30 all give exact equality. At N30 the base-7
boundary contains 111 distinct free orbit keys.

boundary_private_classify.py identifies families whose every
parameter value already has a consistent private orientation
and is hence included in the normalized root network, or
which meet the coherent ordered hub or an already chosen
bridge. Other families require a coherent colored free path.
boundary_halo.py begins this latter construction using
the shared affine conflict palette. It does not yet establish
complete boundary coverage. The actual core has no free
default orbits at all (fixed support nonfree), so no additional
boundary families come from the pumped core itself.

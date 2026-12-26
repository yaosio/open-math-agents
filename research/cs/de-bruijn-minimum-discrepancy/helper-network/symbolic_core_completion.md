# Universal symbolic verification of the five-letter core gadgets

Ordinary all-parameter core proof, separate from the full terminal
assembly. The earlier `db_symbolic_five_core.py` constructed and
checked each order individually. The two new audits replace the
per-order check for all N>=17 by fixed finite affine equalities.

## Pumped fixed core and half triple

Expand each base word by pumping its prescribed coordinate(s). The
base increment-register orbit phases are represented by rotating the
affine runs at the start of each original coordinate and incrementing
the wrapped prefix, then translating by the completed orbit passes.
For every base state s and modified successor t, put u=F^{-1}(t).
The expanded tails of s and u coincide identically as affine run
words, and the actual head/append symbols give exactly the verified
base buffer recurrence. Take the corresponding modified transition
from expanded s to G(expanded u); follow the default increment
transitions until expanded t, holding the base target buffer constant.
The inserted run phases have affine histogram coordinates in both
the pump and the position within that run. Check the first and last
positions only, as all safety inequalities are linear in the cut.
The symbolic constant and every slope are nonnegative. Also verify
each expanded base state with its base buffer.

To avoid an unproved assumption about orbit size, derive the cyclic
nonzero twisted-difference sequence and intervening zero-run lengths.
Any period must rotate the nonzero entries and have identical
corresponding zero-run lengths. For each possible rotation, solve
the affine equality system in the single nonnegative integer pump
parameter. The audit excludes any accidental isolated periods and
checks that the smallest period scales with the word length. The
actual increment-register orbit has five times the difference
necklace period: the full twist is one mod five, so a repeated
period's translation is nonzero mod five. Exact affine phase wrap
is checked, as is pairwise disjointness of all expanded base orbits.
Thus every inserted phase belongs to exactly one expanded segment,
the modified map remains a permutation, and each modified base
cycle is simply subdivided by the inserted segments.

`symbolic_pump_core_audit.py` verifies 275 base-5 phases/11 orbits,
420 base-7 phases/12 orbits, and all 75 half-triple phases/3 orbits,
for every pump value, in about 0.055 seconds.

## Pair gadget and complete isolated weight coverage

For a paired isolated orbit A_w/A_(w+1), w>=1 and N>=2w+3, write
w=1+u, N=2w+3+v with independent nonnegative u,v. In both words
0^(N-w)3^w and 0^(N-w-1)3^(w+1), the first interval ends at
phase t=N-w-1. Before that phase only zeros have shifted to ones;
after it all zeros have shifted and some threes have shifted to
fours. The two prescribed constant buffer vectors on each region
are checked at the affine endpoints; all inequalities have
nonnegative coefficients. The two equal-tail swap transitions
at t have exactly the fixed buffer identities. Between such
swaps the default transition preserves the buffer. After n phases
translation advances by one on the five-letter cycle. Each swap
alternates A/B, so the pair successor cycle contains all ten
translation segments (lcm(2,5)=10). The unequal zero-run lengths
in the two-entry twisted difference signature ensure each orbit
has full length 5N and weights below the half are distinct.

The pumped base-5 and base-7 cores contain the initial isolated
weights 1..2 and 1..3 respectively, and exactly the required
special marker/leaf-conflict orbits for all orders >=17. Their
non-A signatures are disjoint from the half-helper (exact affine
orbit test); the distinct remaining A weights separate the rest.
For odd N use all weights up to floor(N/2). For even N reserve the
two highest weights for the half triple; the parity-dependent base
choice makes the rest consecutive pairs. Thus the whole isolated
weight catalogue is covered without enumerating weights at each N.
All these default core orbits are forced (nonfree), evident from
the fixed symbol-support/precedence condition in their representatives.

`symbolic_pair_core_audit.py` checks the uniform affine safety,
swap identities and core catalogue facts in about 0.16 seconds.
The separate all-order uniform forced contacts and root/boundary
closure lemmas attach this core to the terminal network. Global
exceptional-source coverage remains a separate obligation.

### Independent mathematical audit

A second independent audit found no substantive gap in the pumped
period, edge stretching, affine safety or isolated-weight coverage.
It made explicit why subdividing modified edges cannot omit or reuse
a segment: F^{-1} composed with the modified base permutation is a
permutation, so each default gap segment is assigned exactly once.
The half-triple top weights are immediately visible from its two
pumped isolated representatives: 0^(h+1)3^(h-1), 0^h3^h.
The histogram audit now explicitly checks that each buffer is
nonnegative and sums to five before testing the inequalities.

For completeness the free/nonfree criterion is invariant along F.
A missing symbol that stays missing cannot lose its predecessor-
before-successor witness by deleting the head, since a deleted
predecessor would append the missing symbol. If a symbol becomes
missing, its predecessor must have been present: otherwise the
previous required witness involving the departing symbol at the
head could not occur. The new appended successor supplies the
witness for the newly missing symbol. This proves F preserves free
words; because F is a finite permutation, it preserves nonfree
words as well. Consequently each forced representative certifies
forcedness of its full orbit, including every pumped phase.

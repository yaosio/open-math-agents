# Alphabet extension by factored new-edge excursions (order three)

This is a different attack on H4, not a solution of H4. We studied whether
a balanced order-three Euler tour over k letters can be enlarged to k+1
letters while preserving the cyclic order of the old triple edges.
Prior work: Becher & Cortés, *Extending de Bruijn sequences to larger
alphabets*, https://arxiv.org/abs/1907.00056 (maximum-flow construction
ensuring bounded gaps between successive new-letter occurrences).
That theorem does not give the pairwise discrepancy bound requested here.
Our excursion decomposition uses the standard graph extension idea;
the following additional necessary bounds and factored exact constraint
model address the stricter discrepancy requirement.

## All-order structural bound (ordinary proof)

Let X be the new letter and consider any contiguous path of de Bruijn
edges (length-n windows) all containing X. Between consecutive Xs in the
emitted path there are at most n-1 old letters; otherwise the intervening
n-window would be an old edge. If the path contains n+1 emitted Xs,
the interval from the first to the (n+1)st of those occurrences contains
at most n(n-1) old symbols. For k>n(n-1), some old letter is absent.
This interval has count difference n+1 between X and that letter,
contradicting discrepancy n. Hence every new-edge-only excursion in a
balanced order-n word has at most n new-letter occurrences when
k>n(n-1). Its emitted length is at most n^2: at most n-1 old letters
before the first X, at most n-1 between successive Xs, and no trailing
old letters for a maximal path returning to an old (n-1)-vertex (the
last edge is X followed by the new old vertex). For arbitrary subpaths
there may be a trailing part, so the length claim is only for complete
excursions. The excursion bound on the number of Xs is independent of
any old-tour preservation assumption.

In particular for n=3, k>=7, every excursion has 1, 2 or 3 Xs, starts
with an old pair ab, between Xs has zero, one or two old letters,
ends with X and then reaches an old pair cd. If the order of old edges
is a prescribed Euler tour, cd=ab. More generally they need not be
equal, as long as the next old edge begins at cd. A pure-X excursion
(contains XXX) necessarily emits abXXX and returns to cd; there are no
other Xs in that excursion. Between the pure run and the previous or
next X every old letter must occur at least once. This gives a
cheap exact cut: prohibit all other excursion placements too close
to the chosen pure placement in the old emitted order.

## Factored exact cover

For order three, the new-edge excursions form directed closed-walk
segments connected by the old edges. It suffices to explicitly cover
two disjoint label classes exactly once:
* all (a,X,b), including cases a or b is X, i.e. K^2 labels
  with new letter in the center (K=k+1);
* all (a,b,X) where a,b are old, i.e. k^2 labels.
Why no other label constraints are needed: at each old vertex ab the
only new outgoing edge is abX and the only new incoming edge is Xab.
Since the old triples themselves form the full balanced old graph,
the new in/out counts balance, giving each Xab exactly once. At vertex
Xa for old a, the K incoming central-X labels are already all present.
Its k outgoing Xab with b old are all present, so exactly one outgoing
XaX remains. These are precisely the missing labels. This argument
also covers nonclosed excursions linking different prescribed old
vertices, since the combined graph is a closed tour.
Thus for k=7 the label exact cover requires just 113 rather than 169
new triples. This is exact, not a relaxation.

The initial narrow construction uses one 3-cycle per ordered old pair
ab: emitted abX. For the two-X triples, use the 3-cycle aXX once per
old letter, and the pure XXX loop. Naively splicing aXX and XXX into a
primary abX excursion necessarily produces four Xs in that excursion,
impossible when k>=7 (indeed the nested four-X patch has too few old
symbols for k>=3). A local repair for special old symbol a is the
five-edge excursion aaXXX and the leftover two-edge fragment
aX/Xa. This preserves every triple exactly once. The narrow model
(lift_order3.py) solves placement and balance exactly within this
class, but the tested k6->7 and both k7->8 old words were UNSAT.
This is a valid negative only about that cycle restriction.

The unrestricted excursion catalogue for k=7 has 128,583 locally
valid types across pairs; each old pair occurs 7 times, so it creates
900,081 placement options. A small partial version (total internal gap
length <=2) uses 9,765 types / 68,355 placement options. The model
lift_general_excursions.py compresses each set of choices with the
same pair difference change/min/max into a single profile selector.
On old7.json it refutes that partial class in 30.991 seconds, with
309,434 variables and 1,057,732 clauses. The second old7b witness
gave a timeout, not UNSAT.

The important speed/size reduction is **not** to enumerate those
excursions at all. Each old position now has three Boolean X flags
and four optional old-letter slots; the target vertex and initial
vertex of every path are known. One-hot symbol slots with small
Boolean conjunctions witness the two label classes. A pair difference
offset in [0,3] is propagated through the at most ten emitted or
disabled microsteps per old position; all pair bounds follow.
The cyclic initial offsets need not be independently consistent:
for every pair, deterministic prefix changes make its offset equal
the actual prefix difference plus the initial constant. Therefore
the four-value domain itself is equivalent to width<=3 for that pair.
The SAT is exact for any fixed old order when k>=7, and for the
restricted <=3-X class at smaller k. The complete factored old7
instance has 400,854 Boolean variables, 1,429,510 clauses; it
refuted **every** balanced order-preserving extension of this specific
old7 witness in 24.307 seconds. No claim about other old witnesses,
arbitrary larger-alphabet sequences, or subsequence embeddings
which do not preserve the old *edge* order.

A second factorization represents every difference offset by two bits
rather than four one-hot flags. Conditional increment/decrement uses
the exact Boolean equations (overflow/underflow forbidden):
increment flips low and sets high=old high OR old low;
decrement flips low and sets high=old high AND old low.
Unchanged pairs alias the current state. This reduces that identical
complete instance to 276,002 variables and 1,155,796 clauses
(31.1% and 19.1% less, respectively), and also refutes it in
18.987 seconds wall (concurrent load differs, not a strict timing
benchmark). Positive control: the same factored model extends the
old binary word 11000101 to an independently verified discrepancy-3
27-letter ternary word in 0.131s. The two-bit solver reproduces
a valid ternary extension too. The 27-letter word is not claimed new.

## Multiple old-edge orders without brute enumeration

A disjoint swap of two adjacent segments of the old tour can be chosen
so that the permutation of emitted old letters stays inside the exact
original pair-prefix difference box (compare inside the changed block;
counts before and after it unchanged). Since the blocks are disjoint,
all independent combinations preserve the box. This does not mean the
swapped edge order already forms an old Euler tour; each mismatch of
two consecutive old vertices forces a new excursion between them.
In the variable model the start pair comes from previous chosen
edge's endpoint and the target pair from the next chosen edge's
start. All path-label coverage and prefix bounds remain exact.
lift_factored_swaps.py represents each independent swap by one Boolean.
Some old7b blocks of length six give 16 independent swaps/65,536
possible old orders with only 285,330 variables and 1,193,816 clauses;
the 40-block old7 pilot has 2^40 old-edge orders with 291,534
variables and 1,220,510 clauses. This broadens the construction
class dramatically without solving separately for each order.
The variant with fixed old pair box and 1/2 new-pair offsets is a
deliberate further restriction, not the entire larger-alphabet
conjecture. See individual logs for exact SAT/UNSAT/timeout status.

## Reproduction and scope
Input words old6, old7 and old7b are the previously independently
verified balanced order-three cycles from this research branch.
Python scripts use standard library plus installed libz3.so.4 via
ctypes (no PySAT dependency). z3's timeout is explicit. Result -1
means UNSAT of this exact model, 0 timeout/unknown, 1 SAT followed
by independent full cyclic triple and pair-prefix discrepancy check.
Run scripts with the same arguments in each log. For example:
  python3 lift_factored.py old7.json 4 240000 -1
  python3 lift_factored_bits.py old7.json 4 120000 -1 all
  python3 lift_factored_swaps.py old7b.json 4 180000 -1 all 16
The work provides a fully bounded search over an infinitely
parametrized structural class and negative information about
certain old representatives, not an accepted Lean proof or a full
H4 result. No proof of the entire conjecture follows from UNSAT.

Further bounded experiments: fixing the old7b original pair box and
allowing new-pair offsets 1/2 refutes all 65,536 selected independent
swap orders in 16.589 seconds. Unrestricted old7b swap orders timed
out (188.749s). For old7, the 40 disjoint old-box-safe swaps (2^40
order choices) are refuted by the factored solver in 18.317s. This
only covers these particular segmented re-orderings. Relaxing to old
pair constraints or new pair constraints alone gave timeouts; neither
establishes a new impossibility theorem.

A DRAT logging experiment is run separately to make the negative result
replayable without trusting a SAT verdict. Z3 4.13.3's own internal
sat.drat.check_unsat mode failed with an assertion in its DRAT checker;
do not treat that run or its partial log as a valid proof. The external
replay experiment is still being attempted, and must be reported
separately from the two consistent solver UNSAT statuses.

External DRAT verification attempt: independently fetched and compiled
the public drat-trim checker (https://github.com/marijnheule/drat-trim).
Z3 produced an UNSAT verdict and a 50,274,855-byte DRAT log with internal
proof checking disabled. All 1,155,796 input records in that log match
the original CNF exactly after the first-occurrence variable
bijection (zero mismatches, checked clause by clause); converted
the log to standard DRAT and ran external drat-trim against the
remapped original CNF. The checker rejected a RAT proof step.
Therefore **no independently verified UNSAT proof artifact** is
claimed for the old7 fixed-order instance. The two encodings still
return UNSAT from Z3, but the proof logging failure is an important
qualification. Source log_unsat_drat.py, replay_z3_drat.py and the
checker output are preserved so the negative result can later be
replayed with a different exact SAT solver. The original DIMACS and
DRAT files are deterministically generated; the bulky failed proof
logs are not treated as accepted certificates.

## Independent UNSAT replay now succeeds (supersedes earlier DRAT failure)

Disabling Z3 SAT variable elimination, blocked-clause elimination,
SCC, probing, subsumption, asymmetric branching, and covered-clause
elimination fixed the problematic DRAT logging. The exact same
276,002-variable, 1,155,796-clause original instance was solved UNSAT
in 23.308 seconds, with a 41,308,688-byte proof log. Conversion to
standard DRAT and replay against the remapped ORIGINAL CNF using
independent drat-trim returned **s VERIFIED** in 5.925 seconds.
The checker reports 29,182 input clauses in the core, 20,062 core
lemmas, 1,136,792 resolution steps, zero RAT lemmas. This is now an
independently checkable exact proof that the specific known old7
balanced sequence cannot be enlarged to an eight-letter discrepancy-3
sequence while preserving the old cyclic triple-edge order. This
restricted negative conclusion is not a refutation of H4 or of
ordinary subsequence extension.

Regenerate with:
  python3 log_unsat_no_preprocess.py old7.json old7-nopre
  python3 replay_z3_drat.py old7-nopre
  drat-trim old7-nopre.mapped.cnf old7-nopre.standard.drat -t 90
The checker is the public drat-trim.c from
https://github.com/marijnheule/drat-trim, compiled with gcc -O2.
The mapped CNF is a bijective relabeling of the original generated CNF,
not an unverified replacement. Earlier failed proof logs were retained
only as diagnostic records; the new replay is the verified result.

### Compact, independently replayable certificate

drat-trim extracted an original-clause core of 29,182 clauses
(2.52% of the original 1,155,796). We verified every core clause
is in the original remapped CNF with exact multiplicities, then
independently checked the compact core and extracted proof:
**s VERIFIED** in **0.525 seconds**. The compact compressed artifacts
are 156,669 bytes (core CNF) and 635,272 bytes (core proof).
They are archived as concatenable binary parts. Reproduce:
  cat old7-core.cnf.gz.part* > old7-core.cnf.gz
  cat old7-core.drat.gz.part* > old7-core.drat.gz
  python3 replay_core.py
  gzip -dc old7-core.cnf.gz > old7-core.cnf
  gzip -dc old7-core.drat.gz > old7-core.drat
  drat-trim old7-core.cnf old7-core.drat
The subset check regenerates the full symbolic constraints rather than
trusting a supplied file or variable mapping. This is a genuinely
independent, compact certificate of the SPECIFIC fixed-old-order
nonextension, not the original conjecture. Note the half-second timing
is checker-only for the compressed proof after regeneration, not the
initial solving time.

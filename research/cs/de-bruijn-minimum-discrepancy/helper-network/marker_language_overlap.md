# Avoid exponential support masks in regular template overlap tests

The original regular-language orbit audit uses a deterministic state
for the set of already seen ordinary symbols. This is exact for small K,
but may use O(2^K) states. For these marker templates a stronger
representation avoids that expansion.

A language is specified by a bounded sequence of marker stages,
a finite set of freely repeatable self-loop symbols at each stage,
and a set of presence obligations (each required ordinary symbol
seen at least once; certain donors after specified stages). A labeled
transition fulfills a subset of obligations. Remove the accumulated
support set from the automaton itself; record obligations on edges.
The remaining stage graph has only increasing stage transitions and
unrestricted self loops. There are no upper multiplicity constraints
inside a loop (bounded-count templates require extra small stages).

For two languages A,B and a fixed alphabet translation q, form the
synchronized product of their stage graphs. A nonloop transition
increases at least one stage, so the product is a DAG after deleting
self loops. On entering a product state, one may take every permitted
self-loop label once in any order, collecting the union of all
obligations those loops fulfill. This cannot harm feasibility: loops
are unrestricted, leave the state unchanged, and obligations are
monotone presence requirements. Enumerate only directed stage paths,
including the possibility of stopping at a state. For a fixed number of
marker stages there are only boundedly many interleavings, independent
of K and word length; each set of obligations is an O(K)-bit mask.
Track whether a path can consume at least one symbol separately.

For twisted-cut equality x=P S in A, y=translate_q(S)
translate_(q+1)(P) in B, guess the intermediate stage of A after
P and B after translated S. The prefix P path is in the product
at translation q+1 from (A.start,B.intermediate) to
(A.intermediate,B.accept); the suffix S path is in the product
at translation q from (A.intermediate,B.start) to
(A.accept,B.intermediate). Both must be nonempty for a nonzero cut.
The OR of their collectible obligation masks must contain every
obligation in both languages. This is necessary and sufficient:
if sufficient, concatenate the concrete loop labels and fixed
stage transitions along the two paths. Zero-cut equality is
the analogous single product path. This is an exact all-length
decision procedure without materializing support subsets.

## Replays and new counterexamples

marker_language_overlap.py checks every paired language, translation
and cut mode for X,Y,W00..W11,V,V1,U. For K6/7/8 all answers agree
with the original support-mask DFA (including K7 short-period collision).
For even K≥10 with beta=K/2−2, it rapidly detects W11↔V1 overlap;
for larger K further free exit self-collisions occur. At K10 the
original support-mask DFA independently recovers the concrete witness

    W11=(6,0,2,8,1,5,5,0,3,4)
    cut=6, translate=1
    V1=(6,1,4,5,8,2,4,0,3,7).

Thus the positive even-K local square safety evidence cannot yet be
combined with that particular free exit family globally. This is not
a disproof of the square's local safety, of alternative exits, or
of the target conjecture.

Timings for the small K6..8 cases are slower than the original
very small support-mask DFA, but the stage count remains bounded
as K grows; K64 full test (10,359 cases) took ~4 seconds despite the
original support state space growing exponentially. This is a
mathematical state-space reduction, not a claim of universal runtime
improvement. See marker_language_overlap.log.

# Universal order-three suffix/contact gadget in the constant-interior metric

A new general sufficient reduction, not a proof that the middle walk exists.
It complements the binary quotient automaton in agent_difference_lift.md.

Let k≥5, L=k−1, and use the n=3,c=1 uniform generator metric:

    d_0b=0, d_b0=3;
    d_ab=1, d_ba=2 for 0<a<b.

Write q_a for remaining occurrences of letter a in a base word W of
length k², with k copies of each letter. In the pure-0 gauge the prefix
height H_a equals −q_a if q_0=0. The exact constant-metric common-box
safety constraints on this suffix are

    0≤q_a≤3,
    −2≤q_a−q_b≤1 for every 0<a<b.

These follow from the all-cyclic-interval token inequalities, or directly
from the constant-interior metric constraints.

## 1. Explicit universal suffix

Take the Walecki alternating-low/high permutation P of 3,...,k−2:
start at 3, then k−2, then 4, then k−3, and so on until every letter
in the interval has appeared exactly once. Set

    S = [1,L] ++ P ++ [L,L,1,2].

It has length k+2. Its counts are: no zeros; two copies of 1; one
copy of each 2,...,k−2; three copies of L. Thus the unique starting
deficit vector for reaching zero is

    q* = [0,2,1,...,1,3].

That vector is safe. After emitting the first 1,L, all nonzero deficits
other than the last are ≤1, and the last deficit is 2. Subsequent
emissions only lower nonnegative deficits, so the inequalities remain
valid regardless of the remaining order. In particular S is a safe
suffix from q* to zero.

## 2. Every one of its k+2 triple labels is distinct

Append the initial two letters 0,0 of the anchored full word to S.
Take successive differences modulo k, represented below as signed
integers where convenient. For k≥8 put M=k−5 and q=L−P_last.
The differences along S followed by 0,0 are

    −2, 4, M, −(M−1), M−2, …, ε·1, q, 0, 2, 1, −2, 0,

where the alternating internal sequence has length M, and ε=+1 for
even k, −1 for odd k. Explicitly

    q=k/2−2 for even k;
    q=(k−3)/2 for odd k.

The triple labels are adjacent ordered pairs of differences; there are
k+2 of them.

- Each entirely internal alternating pair has sum +1 or −1 modulo k.
  Two such pairs with differing parity of starting index have
  different sums; pairs of the same parity have distinct first
  magnitudes less than k and hence distinct first residues.
- The boundary pairs are

      (−2,4), (4,M), (ε,q), (q,0),
      (0,2), (2,1), (1,−2), (−2,0).

  For k≥8 their sums can equal ±1 only for (4,M) and (1,−2),
  each of sum −1. Any internal sum−1 pair has negative first
  magnitude at most k−6, so its first residue is at least 6.
  Neither boundary pair can coincide with one.
- The boundary pairs are distinct by their coordinates: the two
  with first −2 differ in second coordinate; q is at least 2 and
  strictly below k−2, and (q,0) differs from each other boundary
  pair; ε=1 (even) or k−1 (odd), and (ε,q) differs from (1,−2)
  because q<k−2. The remaining pairs have distinct first coordinates.
- None is (0,0). For k=5,6,7 the explicit suffixes and label pairs
  are directly checked; this is a fixed finite check.

Consequently S consumes k+2 distinct labels. The separate anchored
(0,0) label is still available.

## 3. This suffix forces a uniform translated contact

Let t=k²−k−2, u=k²−1. At position t the starting suffix height is

    H_t = [0,−2,−1,...,−1,−3].

At u, immediately before the final emitted letter 2, only that letter
remains, hence H_u=−e_2. The two base contexts are respectively
(1,L) and (2,0), where the last context wraps to the first zero.

For r=−1, these contexts match after translating the second by r:
(2,0)−1 = (1,L) mod k. The uniform generator partner map satisfies

    T(H)_x=H_(x+1)−H_1−v_(x+1), v=[3,0,1,...,1].

Substituting H=H_u gives exactly H_t. The upcoming context shifts
the same way. Thus the fixed suffix realizes the same uniform contact
between cycles j and j−1 for every j, and these contacts connect all
k translated cycles. No search for compatible contacts remains, and
no integer metric solver is needed.

## 4. Exact middle path in the binary quotient

The binary quotient state is (mask, upcoming pair). Its root at the
pure0 triple is (allbits,0,0), phase 0. The forced first emission of
the unique zero-pair label (0,0) goes to (0,0,0), phase 0.

At suffix-start H_t the shifted token differences are

    y=[1,−1,0,...,0,2,−1].

Their linear prefixes have first maximum at index k−1. Rotate by that
index to canonicalize, obtaining proper binary prefix heights −1,0,
then all −1 until the final total 1. Therefore the target quotient
vertex and phase are

    target = (allbits XOR 2, 2,0), phase 1.

An independent direct quotient replay of every suffix label from
this target returns exactly to the root at phase0.

Remove from the available difference labels the forced anchor (0,0)
and the k+2 suffix labels. **It is sufficient and necessary for a balanced integrated
difference-de Bruijn W in this metric, anchored at pure0 and with this fixed suffix** to find a label-unique walk in the
bit automaton from (0,0,0),phase0 to target,phase1, using all remaining

    k²−k−3

ordered difference pairs once. Concatenate anchor, this middle walk,
and S. The full walk is closed with zero voltage, hence balanced;
its difference sequence has every ordered difference pair exactly once;
the fixed uniform contact yields a connected splice. The resulting
de Bruijn word has length k³ and discrepancy exactly three.

This is a reduction to a strictly fixed-endpoint middle walk, with
contact automatically certified. It eliminates all metric/offset and
contact-selection overhead and fixes O(k) edges, but does not establish
that a middle walk exists for every k.

### Ignoring height, the remaining label graph poses no Euler obstruction

The removed suffix labels trace a directed trail on difference vertices
from k−2 to 0; the anchor is the loop 0→0. Thus remaining degrees have
exactly the imbalance for an Euler trail 0→k−2.

For k≥9, each residue loses at most four outgoing and four incoming
ordered pairs: each internal signed magnitude can contribute at most
two occurrences of a residue, and the boundary differences contribute
only the displayed exceptions (−2 twice, 0 up to three including the
anchor, q possibly coinciding with 2 or 4, otherwise at most one).
In particular the maximal row/column loss is ≤4. Remaining minimum
in- and out-degree are at least k−4>k/2. Every ordered pair of
vertices has an out-neighbor/in-neighbor intersection, so the remaining
directed graph is strongly connected. It therefore has the ordinary
Euler trail; only the specific bit-height/voltage constraints remain.

## 5. Independent code and bounded pilot

- agent_suffix_gadget.py constructs S, checks its multiset and safety,
  verifies exact triple-label distinctness, locates the target vertex
  and independently replays S through the direct bit quotient.
- agent_suffix_middle.cpp implements phase-preserving bidirectional
  connected walk search with the suffix labels pre-consumed and both
  fixed endpoints. Uses 128-bit label masks, exact endpoint phases,
  deterministic randomized branch order, local dead-end pruning.
- For k11 the fixed suffix is
  [1,10,3,9,4,8,5,7,6,10,10,1,2].
  Its target is (1021,2,0),phase1 in the exact 35,327-vertex,
  197,076-arc quotient. Exact suffix replay passes.
  Three modest 15,000,000-node caps (seeds 0,11,97) found no complete
  middle walk, with respective search times approximately 4.83,
  4.58, 5.51 seconds. These are not negative certificates.

No all-k existence claim is made. The universal safe/contact suffix and
the narrower middle-walk condition are rigorously established; k11 and
higher remain open in this particular construction.

## Independent failed-state memo experiment

The fixed suffix makes contact checking unnecessary during the middle walk.
A failed search state is exactly (used label mask, two endpoint vertices,
relative endpoint phase). The absolute phases cancel from future feasibility.
A direct-mapped collision-safe cache of 2^20 full keys was tested using
identical branch order and 15M-node cap (`suffix_middle_memo.cpp`,
`suffix_middle_memo_test.log`). It reduces the node count only slightly:
for k9 460025→454773, while runtime increases from 0.077s to 0.303s;
k10 both hit 15M cap, 2.09s vs 6.20s. Do not use this cache by default.
This is a measured negative optimization, not a mathematical obstruction.

## 6. Adversarial small-alphabet extension test

All tests used the same fixed Walecki suffix and fixed constant-interior
metric, with seed0 first and a 10,000,000-node limit per attempt:

| k | Result | Nodes (seed0) | Search seconds (seed0) |
|---|---|---:|---:|
| 5 | exhausted, impossible for this fixed suffix | 204 | 0.0000194 |
| 6 | exact positive witness | 4,253 | 0.000316 |
| 7 | exact positive witness | 8,415 | 0.000584 |
| 8 | exact positive witness | 69,798 | 0.00471 |
| 9 | exact positive witness | 460,025 | 0.0621 |
| 10 | capped (all three seeds) | 10,000,001 | 1.692 |

At k10 seeds11 and97 also capped at 10,000,001 nodes each (2.355
and 1.987 seconds). The separate k10 positive lift with a different
suffix remains valid, so these caps give no negative information.

The k6..9 witnesses are saved as agent-suffix-{6,7,8,9}-witness.json
and each has independently verified k³ windows and discrepancy3.
Their uniform contact consistently occurs at the prescribed suffix
positions and shift −1. For k5 an independent one-sided memoized DP
also exhausts the fixed-endpoint middle problem, reaching 1,028 states
with 44 cache hits. Run:

    python -c 'from agent_suffix_gadget import verify_k5_impossible; verify_k5_impossible()'

This independently confirms the bidirectional exact negative control.
Therefore the adjective "universal" denotes safety and guaranteed
contact, **not** extendability for every alphabet.

The successful middle words share an initial deterministic prefix
for k7..9 (000114322656...) but diverge substantially. No inductive
regularity is proved. In particular increasing k changes modular
difference residues of negative actual increments, so naive insertion
while preserving old difference labels is not justified.

For the k5 negative control, the remaining ordinary difference-label
graph is strongly connected. Independent one-sided layer enumeration
of the augmented walk, without imposing any endpoint in advance,
gives successive distinct state counts
1,3,7,10,18,31,58,98,120,133,152,132,112,79,47,18,8,1.
The sole state after consuming every remaining label is quotient
vertex (6,1,4), phase0; the required suffix target is (13,2,0), phase1.
Thus the obstruction is precisely the height/phase endpoint, not the
ordinary Euler trail condition.

## 7. Generalize the last letter and the permutation block

The fixed suffix does not rely on the particular Walecki order for
safety or contact. Any ordering with the same starting pair and
remaining multiset is safe, and any ordering that passes the exact
distinct-label test can be used. All such suffix masks for a fixed
target can be represented as alternatives in one shared middle search.

There is also a separate family for every final letter b∈{1,...,L}.
At final position u=k²−1, H_u=−e_b in the quotient. Its uniform
partner at position t=k²−k−2 is T(H_u). The upcoming pair at t must
be (b−1,L), since the final pair (b,0) shifts by −1.

For 2≤b≤L−1, choose starting deficits

    q_0=0, q_(b−1)=2, q_L=3, all other nonzero q=1.

For b=L the same prescription applies, and for b=1 choose instead

    q_0=q_1=...=q_(L−1)=1, q_L=3.

In the latter case the normalized height is H=[0,...,0,−2],
still exactly T(−e_1). In all cases the deficit sum is k+2,
and the initial emissions b−1,L leave all lower nonzero deficits
≤1 and last deficit2. For b=1, the initial emitted zero lowers
q_0 to zero. The remaining nonzero sequence is safe under the
same inequalities, provided its multiset completes those deficits.

Convenient short templates that realize these counts are:

- b=1: S=[0,L] ++ P ++ [L,L,1], where P permutes 2,...,k−2.
- 2≤b≤L−1: S=[b−1,L] ++ P ++ [L,L,b−1,b], where P permutes
  {1,...,k−2} minus {b−1,b}.
- b=L: S=[L−1,L] ++ P ++ [L,L−1,L], where P permutes 1,...,k−3.

In all templates the length is k+2, and starting/ending contexts
force the uniform contact T(H_u)=H_t. We make **no claim** that every
b,k has a permutation in its template with distinct labels. The exact
finite filter is identical: append 0,0, form all k+2 ordered pairs
of successive differences modulo k; require them distinct and exclude
(0,0). This check is independent of safety and contact.

For every b the starting height's canonicalization rotates by k−1;
the binary proper-prefix mask is all bits set except bit b−1, and
the shifted upcoming pair is (b,0). Thus the target and phase are

    ((allbits XOR (1 << (b−1))), b,0), phase 1.

The same exact middle-walk condition applies, with the appropriate
chosen b suffix labels reserved. Each b gives its own target;
permutations within one b share the target.

For k5 the tiny complete test of these template families found:
b=1 distinct suffix [0,4,2,3,4,4,1], no middle in 713 DP states;
b=2 earlier no in 1,028 states; b=3 distinct suffix
[2,4,1,4,4,2,3], no middle in 2,412 states; b=4 no
distinct-label suffix. These are negative controls limited to the
specific templates, not the full lift conjecture.

## 8. Actual phase is an algebraic invariant of used labels

A quotient arc labeled (d1,d2) advances the actual first letter
of the upcoming context by d1. Thus if the start is a0, after
consuming a set U of distinct labels the actual first symbol is

    a_actual = a0 + Σ_{ℓ∈U} floor(ℓ/k) mod k.

It depends on the **set**, not ordering, of consumed labels.
If the quotient vertex's representative context starts at a_rep,
then phase = a_rep−a_actual mod k. Hence no independent
phase state is needed in one-sided DP. For a fixed suffix middle
walk, any path meeting the desired quotient vertex after consuming
the full residual set automatically has the prescribed phase.
For bidirectional paths, phase compatibility is still automatic
at the final meeting: the label sums of prefix, middle, and fixed
suffix are prescribed and telescope to zero around the full cycle.

This makes memoization by (front vertex, back vertex, combined used set)
sound for fixed suffix feasibility. However a bounded k10 pilot with
late-path caching of 2 million keys proved slower than uncached direct
DFS: seeds0/11 each capped at 10 million nodes, with 5,667/27,094
cache hits and ~8.35/6.10 seconds versus ~1.7–2.4 seconds uncached.
The third attempt was stopped. Source agent_suffix_memo.cpp records
the experiment; do not mistake phase elimination or caching theory
for a measured speedup.

## 9. Algebraic path formulation and current bottleneck

The binary quotient automaton can be seen as a deterministic transducer
on the next difference d, with state (mask,a) where a is the current
representative first letter. If a≠0 it must have unset bit a−1,
which is then set; the next representative letter is a+d modulo k.
If a=0, find the first unset index s, shift mask right by s, and
the next representative letter is d−s modulo k. The shifted letter
must in turn be legal. A difference Euler trail is thus admissible
exactly when this transducer can process all its labels and reach
the known target. The high-dimensional count box has disappeared.

Equivalently, separate the walk into epochs between emissions of
canonical symbol 0. Within an epoch, each newly chosen nonzero
index is unmarked and is marked exactly once. The reset removes
the leading marked run and the first following unmarked position
by shifting the mask, then rotates labels by that offset. This
may be useful for an algebraic construction via carefully chosen
Euler transition orders. Two overly restrictive forms fail:

- Always fill every bit before a zero reset. Such a reset has s=k,
  so phase voltage is zero throughout; no uniform translated
  contact is possible between adjacent phases.
- Restrict masks to leading contiguous runs of set bits. Each
  nonzero emission then has to be the first unmarked index.
  Between resets actual nonzero letters advance by +1, repeatedly
  creating difference pair (1,1), and within any such epoch of
  four or more nonzero emissions that pair repeats. This does not
  by itself exclude every short-epoch strategy, but it shows why
  a simple long monotone block construction cannot cover all pairs.

A successful general path construction still needs to exploit
noncontiguous bit patterns and controlled partial resets. No
universal admissible Euler ordering has been proved. The observed
k6..9 middle words do not directly nest as k increases; a simple
alphabet insertion changes modular residues of negative increments.

## 10. Positive flexible-family extension to eleven symbols

The parent implemented a shared-search refinement: for fixed b, retain
all distinct suffix-label masks simultaneously; each chosen middle
edge eliminates every mask containing its label. If all alternatives
are eliminated the branch is impossible. At a completed middle walk
the complement of used labels identifies a specific suffix. This
avoids restarting the same common-prefix search separately for each
safe permutation. Canonical target, phase, and metric are unchanged.

The flexible b=2 family found a verified k10 witness in 274,800 nodes,
0.0487 seconds, despite the specific Walecki suffix capped at 10 million
nodes. The b=2 k11 pilots did not succeed within their caps.

The b=3 family then succeeded for k11: 2,990 distinct suffix masks,
1,801,480 visited search nodes, 0.376105 seconds. Its actual suffix is

    [2,10,9,7,4,1,8,6,5,10,10,2,3].

This fits the explicit b=3 template. The saved 121-letter balanced W
in suffix-family-b3-11-witness.json was independently replayed here:
all 1,331 triples of the assembled cyclic word appear exactly once
and discrepancy is exactly three.

These positive witnesses establish the narrower short-contact family
for k6 through k11 (with flexible suffix selection for the last two).
They do not prove extension to arbitrary k. Larger k also requires
more than 128 label bits after k=11.

## 11. A symbolic odd-prime block attempt and precise obstruction

For an odd prime alphabet k=p, partition the ordered difference pairs
by their slope c=d_next−d_current modulo p. For c≠0, the edges
d→d+c form one directed p-cycle; c=0 supplies the p loops.
Center the integrated letter walk by choosing d0=c/2 and W_0=0.
Then

    W_c(t) = c t² / 2 mod p,
    d_t = c t + c/2.

The letters visited are 0 once, the nonzero quadratic-residue class
multiplied by c/2 twice each, and the complementary class zero times.
The first occurrences of all doubled letters precede all second
occurrences, because t and p−t pair symmetrically and the first
(p−1)/2 positive indices represent all such pairs.

Take opposite square classes c,c'. Let R be the doubled class of
W_c and N of W_c'. Start at pure0-relative height H_R=−1,H_N=0.
The first block emits 0, then all first hits of R, then all second
hits. At every cut all nonzero letter heights differ by at most one,
and lie in [−2,0]; hence the constant metric's safety conditions
hold. At the end H_R=0,H_N=−1, so the complementary block is safe
by the same reasoning and restores the initial heights. Together
they emit every alphabet letter twice. This gives an elementary
balanced, safe block construction for odd-prime alphabets.

However it does **not** give an admissible difference Euler ordering.
Concatenating the center-aligned c and c' blocks substitutes the
cross edge (−c/2,c'/2) for closing edge (−c/2,c/2); labels are
no longer covered exactly. For p≡3 mod4, one could pair c and −c,
using the two corresponding loops as cross edges, but opposite
closing edges remain lost and different pairs are not connected.

More strongly, two center-aligned parabolic cycles of opposite square
classes cannot share any actual length-two context. A common context
requires equal current letter at a common current difference d.
The letter in slope c at that difference is

    (d−c/2)² / (2c).

Equality with the slope c' expression would imply that c'/c is a
square ratio, unless both numerators vanish. But c'/c is nonsquare,
and simultaneous vanishing would force c=c'. Thus no such direct
context splice is possible.

Any use of this algebraic block idea must allow different centers
with compensating count budgets, or additional bridging gadgets.
This is a concrete symbolic attempt and obstruction; it is not a
general construction or a negative result for optimal discrepancy.

### Stronger obstruction to whole slope-cycle concatenation

Any concatenation of whole nonzero-slope difference cycles preserving
their closing labels must use one common difference vertex d. Each
cycle integrates to a closed letter walk (sum of all d_t is zero),
so all cycles also start at one common actual letter. Normalize this
letter to 0. At slope c, its integrated walk is

    W_c(t)=d t + c t(t−1)/2.

The number of visits to letter a in this cycle is
1+χ((d−c/2)^2+2ca), where χ is the quadratic character (χ(0)=0).
The discriminant expression as a polynomial in c is

    c²/4 + (2a−d)c + d²,

with discriminant 4a(a−d). For a quadratic polynomial with nonzero
square leading coefficient the complete character sum is p−1
for zero discriminant, −1 otherwise. Elementary proof: after
completing the square, the nonzero case counts solutions of
y²=x²−Δ via (x−y)(x+y)=Δ, giving p−1 solutions and hence character
sum −1; the zero case follows directly.

Subtract the c=0 term to sum over all nonzero slopes. Consequently:

- d=0: letter 0 appears 2p−2 times, every other letter p−2.
- d≠0: letters 0 and d each appear 2p−3 times, every other letter
  p−3.

For p≥5, a letter count already exceeds the required total p,
even before adding the p remaining loop labels. Thus a scheme
that concatenates all whole nonzero-slope cycles at one common
context cannot give a balanced W, independent of prefix safety
or loop ordering. A viable algebraic construction would have
to split slope cycles and interleave their edges (or take a
different decomposition).

## 12. Obstruction to simple affine rectangular words

For odd prime p, another natural algebraic proposal is a p×p
row-major array with entries W_(i,j)=a_j i+b_j in F_p, allowing
arbitrary column-wise coefficients a_j,b_j. This entire class
cannot have every difference pair exactly once.

Let α_j=a_(j+1)−a_j cyclically, and let β_j denote the constant
term of the next difference, including the row-index increment at
the wrap column. At a fixed column j, varying row i makes the
difference-pair labels trace an affine line in F_p² of direction
(α_j, α_(j+1)). At the last column the constant term of the second
difference is β_0+α_0 instead of β_0, because the row increments.

If all p² difference pairs are distinct, these p affine lines
must be nondegenerate and pairwise disjoint, hence parallel.
If any α_j vanishes, the adjacent directions are respectively
horizontal and vertical (nondegenerate by assumption), impossible.
Thus all α_j≠0 and their cyclic ratios α_(j+1)/α_j have common
value r. The cyclic product gives r^p=1; in F_p, r^p=r, so r=1.
All α_j are the same nonzero α_0.

The lines therefore have slope one. Their intercepts (second
coordinate minus first) are β_(j+1)−β_j, with the extra α_0 at
the final column. The intercept sum is α_0≠0. But distinct
parallel slope-one lines would have every field intercept once,
whose sum in odd characteristic is zero. Contradiction.

Even without that final contradiction, the resulting a_j
arithmetic progression traverses all residues, including zero;
the constant column then prevents balanced letter counts.
Consequently genuinely nonlinear row rules or a different
decomposition are needed. This is another precise limitation of
a tempting algebraic construction, not a negative result for the
general conjecture.

A still-open nonlinear rectangular formulation is to choose k column
permutations f_j of the alphabet. Then W_(i,j)=f_j(i) is balanced.
Define transition permutations τ_j=f_(j+1)∘f_j^{-1}, with the wrap
transition including the row shift; the product is conjugate to a full
k-cycle. The difference-de Bruijn condition says that the k sets

    a ↦ (τ_j(a)−a, τ_(j+1)(τ_j(a))−τ_j(a))

partition all ordered pairs. If every τ_j is an orthomorphism
(τ_j(a)−a also a permutation), each set is the graph of a permutation
on differences and the k graphs must form a Latin square. This is
not possible for even cyclic alphabets under the orthomorphism
restriction: the sum of all τ_j(a)−a is 0 modulo k, whereas the
sum of all residues is k/2 modulo k for even k. For odd k it remains
an algebraic sufficient subproblem. One would also need a full-cycle
product, appropriate pure-triple/contact, and prefix safety; no
construction is known here.

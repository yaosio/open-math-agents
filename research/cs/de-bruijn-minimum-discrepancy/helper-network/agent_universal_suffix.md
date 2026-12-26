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

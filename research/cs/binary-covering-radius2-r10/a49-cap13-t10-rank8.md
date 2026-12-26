# A49 cap13 proximity: t=10 double fibres have full affine rank9

Assume A49 with all nontrivial ambient Walsh magnitudes≤13
(no 16/33 or17/32 cuts). The quotient norm filter and proof
that t=11 is impossible were supplied by root independently:
for t11,L33, |Dhat|11 impossible, isolated point in D11 full
rank9 gives |Dhat|9, R weight26. Annihilate R's remaining mass7
in its kernel with a second character. The two resulting neighboring
odd |Dhat| magnitudes cannot have R weights summing26 by the norm table.
This was independently checked.

Here t=m_g=10, quotient Q=F2^9 by g, double fibres D10, singleton
fibres S29, cross-capacity excess R mass L=54. The norm is

    W²−2X²=153−4j,

where X=Dhat, W is the full projected Ahat, j is R character-weight.
If a nonzero character annihilates the affine direction span of D,
then |X|10, so W13 and j46 are forced under cap13. If the annihilator
had dimension≥2, its average nonzero weights would be ≤(2/3)54=36,
contradicting46. Thus D has affine rank at least8.

## Rank8 excluded

Suppose D has rank8, translate it into H=affine direction span,
a hyperplane of quotient Q. Let λ be its unique nonzero annihilator.
The R-column weight j(λ)=46, so R has precisely eight occurrences
(counting multiplicity) inside H. Denote this weighted set by I.
For each nonzero restriction χ to H, its two extensions have the
same |X|, and their R weights sum 46+2·wt_I(χ).
The exact norm table gives allowed weights wt_I(χ):

    |X|=0: 0,2,3,4,5,6,8
    |X|=2: 1,2,4,5,6,7,8
    |X|=4: 1,2,3,5,7,8
    |X|=6: 2,3,6,8
    |X|=8: 5.

Any nontrivial annihilator of I has X=0; Parseval summing X² over
that annihilator says its cardinality divides10, so rank(I)≥7.
Therefore the evaluation code on I's eight positions has dimension8
(no linear dependence) or dimension7 (one dependence, support
size 2..8 because all directions nonzero).

D10 in affine rank8 has one affine dependence of even length
d∈{4,6,8,10}. If d=10, there are no isolatable points. The exact
cut histogram of D among 255 nontrivial chars is |X|6 at45,
|X|2 at210 (even-sized subsets of 10 basis labels, modulo complement;
weight2 cut implies |X|6 and weight4 cut implies |X|2).
The allowed I-weight histogram for |X|2 is {1,2,4,5,6,7,8}.
If rank(I)=8, the count of these weights among 255 nonzero messages
is 255−C(8,3)=199<210. If rank(I)=7 with one dependence of
length l=2..6, exact parity-constrained weight counts give at most
204 such messages (all <210). If l=7 or8, then I annihilator
contains a nonzero message (weight0), which is unattainable by
either |X|6 or|X|2. All eight cases fail.
Replay script `a49_cap13_t10_circuit.py` checks these small counts.

For d=4,6,8 there are l=10−d isolated points (outside the unique
affine dependence). Label each by its separating affine functional;
these give independent character rows in H*. Their I evaluation
rows have weight5 (|X|8). Two distinct isolated characters sum to
a cut separating two points, |X|6, so their sum I weight is even
and among {2,3,6,8}, necessarily2 or6 (a pair of weight5 binary
words in length8 has distance≤6). Thus their intersections have
size4 or2, both even; the l weight5 rows are pairwise orthogonal
over F2.

Normalize D to {0,e1,...,e8, e1+...+e_(d−2)}. For a character
of this basis let u on the d−2 circuit basis vertices and v on l
isolated vertices. Its cut size is wt(u)+(wt(u) mod2)+wt(v).
Therefore for every nonzero character the I row combination must
have weight in the table above for
|X|=|10−2(wt(u)+(wt(u) mod2)+wt(v))|.

The script `a49_cap13_t10_rank8_codes.py` enumerates this exact
small binary code constraint, not point sets:
- permute the eight I positions to put one isolated row at the
  first weight5 pattern; sort remaining isolated rows (permuting
  isolated basis vertices preserves all constraints);
- enumerate pairwise orthogonal weight5 cliques containing this
  first row: 108/245/25 for d=4/6/8;
- fill remaining d−2 circuit basis rows in nondecreasing order
  (permutation of those basis vertices also preserves all cut
  sizes), with each candidate an integer 8-bit word;
- for each newly assigned row, enforce table weights on every
  sum including that row and any combination of previous assigned
  rows, using precomputed exact 256-bit masks; reject prefix if
  rank deficit exceeds1 (final dimension must be at least7).

All cases exhausted: respectively 60, 36,925 and160,280
recursive nodes in ~2.2s. This rules out affine rank8 for D10.
Thus any t10 double-fibre quotient under cap13 must have
D10 of full affine rank9, hence D is an affine basis.

## Remaining full-rank case

`a49_cap13_t10_rank9.py` tests a small orbit moment relaxation:
identify quotient points as odd subsets of the 10 D vertices,
directions as even subsets, and fix projected centroid to an
odd subset of size1/3/5/7/9. Character orbit types are cut
intersection size with the centroid and its complement. Exact
linear moment equalities express signed full Walsh sums using
the singleton count orbit profile and R weights using its
even-subset direction orbit profile. All five centroid choices
admit integer abstract spectra; this does not certify realizability.
The full-rank case is open here.

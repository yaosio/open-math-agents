# The 18-point side of an 18/31 cut has local pair multiplicity ≤7

Assume an A49 difference basis with 18/31 split. Identify the two
halves B18,T31 in H=F2^9. Their cross sumset is H. Assume ambient
Walsh cap13 and pair multiplicity cap10 as established conditionally
by the other arguments. Then B and T have full affine rank9:
any nontrivial affine annihilator yields magnitude18 or31, whereas
max(|Bhat+That|,|Bhat−That|)≤13. Independent affine translations
and common linear change of coordinates preserve the necessary
coverage and internal pair multiplicities.

We prove m_B(g)≤7 for every g≠0, excluding both possible high
multiplicities (m_B≤9 trivially). Here m_B(g) counts unordered pairs
summing to g.

Use the classical exact domination result γ(Q8)=32, equivalently
the binary radius-one covering number K₂(8,1)=32.
Primary published source: Azarija et al., *Total Domination in
Prisms*, Electronic Journal of Combinatorics 24(1) (2017), #P1.19,
Table 1:
https://users.fmf.uni-lj.si/klavzar/preprints/Electronic_JC_Azarija_Henning_Klavzar_2017.pdf
They give integer-program verification of known small values.

## m_B(g)=9

B is periodic under g. Modulo <g>, B projects to a nine-point
full affine rank8 set in H/<g>=F2^8. It is affinely independent,
thus is equivalent to the radius-one Hamming ball. The projection
of T has ≤31 points, and covers H/<g> by translates of that ball.
This contradicts K₂(8,1)=32.

## m_B(g)=8

Now B has eight double cosets modulo <g>, and two singleton cosets.
Its ten-point support B' in H/<g> has full affine rank8 and thus
exactly one nonzero affine binary relation among its ten points.
T has k=m_T(g)≤2 double cosets, from ambient m≤10, and its projected
support size is31−k.

If a singleton label b belongs to the unique relation, deleting it
leaves nine affinely independent points, a translated/linear Hamming
ball. The remaining B'-support plus projected T still covers every
quotient position except possibly those q=b+t with t a double coset
label of T: a position covered only by b cannot receive both lifts
of H coverage unless its sole T partner coset is double.
There are at most k such positions. Add at most k centers to the
projected T to cover them using the nine-point ball, making a cover
of size≤(31−k)+k=31, contradiction.

Therefore neither singleton occurs in the unique relation; both
are affine-coloops. Translate and normalize so the eight double
labels D' form an affine rank6 set in V=F2^6, and the two singleton
labels are the two independent remaining quotient directions. In
H itself write coordinates (v,s,q) with v∈V, s∈F2(g), q∈F2².
The B doubles are D'×F2 at q=0, and by choosing the two external
basis vectors appropriately the singletons are the internal zero
points at q=1,2. This is possible because they are independent
modulo the affine span of D'. Normalize D' to zero, six independent
unit vectors and one extra vector of weight w∈{2,3,4,5,6}.

Let T_i be the four T layers of sizes n_i, indexed by q=i. For each
q=i, cross coverage of its128 positions receives 16*n_i pairs
from the double B layer, plus n_(i+1)+n_(i+2) from the singletons
(indices added by XOR). Hence n_i sum31 and
    16*n_i+n_(i+1)+n_(i+2) ≥ 128.
The small integer system has only profiles (7,8,8,8) and (7,8,9,7)
up to translating the quotient labels and swapping singleton axes;
exact replay in agent_a49_18_highmultiplicity.py.

Select a size7 layer T0 in either profile. The capacity at its
quotient label is128 or129, so projection of T0 into V has seven
distinct points A and D'+A is injective (any repeated projected sum
wastes at least two full H pairs, already exceeding slack1).
It covers56 of64 positions in V, leaving an eight-point set
Y=V\(D'+A). Both lifts of each Y position must be covered by the
two neighboring T layers. Their sizes are8+8 or8+9, so the
neighbor of size8 has at most one point outside Y×F2. Its projected
support C therefore lies in Y together with at most one extra point.

For that size8 layer's own quotient label, the two singleton
contributions total at most15 positions (7+8 in the first profile,
7+7 in the second). Every projected position not covered by D'+C
requires two of those singleton contributions. Therefore
    |D'+C| ≥ 64−floor(15/2)=57.

Enumerate all translation-normalized seven-point partial complements
A of D': choose seven points containing0 with pair differences
avoiding D(D'), using exact clique branching. For each of five
normalized D' shapes, counts are6,6,0,0,30; every corresponding
Y has |D'+Y| respectively26,26,–,–,29. These tiny exact checks
are also in agent_a49_18_highmultiplicity.py. Since C is contained
in Y plus at most one point, |D'+C|≤29+8=37. Contradiction.

Thus every direction has B internal pair multiplicity at most7.
This is not a complete exclusion of the 18/31 cut.

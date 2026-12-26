# All-order five-letter dense forced-orbit helper theorem

**Fully Lean verified**: ForcedChecksumReduction.dense_forced_has_helper.
Every nonfree five-letter increment-register orbit of order N>=2 whose
twisted-difference necklace contains more than six nonzero entries has
a representative whose head can be changed into a free orbit.

This composes the previous local polynomial no-head bound with an
actual all-orbit normalization. No finite testing of orders or
external axioms. Only propext, Classical.choice, Quot.sound.

Proof:
1. GenericRegister.forced_representative gives a representative over
   0,1,2. Lift its letters to the integers.
2. Integer twisted differences sum to -1. IntegerDelta.delta_rotate
   and IntegerLift.reduce_phase prove that integer register steps
   rotate the integer difference necklace and reduce to the actual
   modulo-five register steps. The integer and finite models agree.
3. CenteredChecksum.unique_phase chooses a rotation with weight
   checksum zero. BalancedChecksum.zero_checksum_means_integer
   forces the rotated word to have integral mean. As the rotated
   integer letters lie in [0,3], IntegerNormalize.mean_one translates
   them to mean one, retaining width <=3 and head in [-1,3].
4. BalancedTailTwisted.sparse_twisted now applies if every head edit
   is nonfree. The integer difference support is <=6; reducing modulo
   5 cannot increase the support, contradicting the assumed density.

Thus the orbits for which this specific, directly computable checksum
normalization yields no free head are restricted to a polynomial
family: at most sum_{j=0}^6 binomial(N,j)4^j difference necklaces
(up to overcount by rotations). This does NOT bound matching failures
or solve global terminal connectivity. The theorem supplies a genuine
all-order helper existence result, independent of the numerical
N6..13 experiments.

A second verified list lemma IntegerLiftUniqueness.second_cut_shape:
shifting the unique -3 lift of a ternary integer difference necklace to
a second centered 2 gives, up to common translation, the original
suffix followed by the original prefix minus 4. If both cuts give
ternary words of width <=2, the prefix was all 2 and suffix all 0.
This proves the combinatorial core of unique valid lift, except the
linear family of two-run binary patterns (the connection to the
centered lift representation is an ordinary argument).

Matching graph component census (exact, not universal):
N12: 177,142 forced types; only 1,670 sources share any helper;
176,223 connected source components; maximum component size 5.
All matching conflicts can therefore be solved separately in these
small components on this instance. At N8 maximum was 8; N9 7;
N10 6; N11/N12 5. The exact polynomial bound on colliding sources
and the all-order Hall classification are still open.

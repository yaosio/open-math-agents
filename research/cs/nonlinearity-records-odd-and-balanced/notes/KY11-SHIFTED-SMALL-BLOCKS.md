# Independent shifted 9-variable blocks (small odd modifications)

This is a separate construction attempt, not an unrestricted upper bound.

For any four 9-variable functions with Walsh coefficients W_y(u), the
11-variable concatenation has W11(u,v) equal to their four-component
Hadamard transform at each u. The maximum absolute transform component
is at least the sum of the absolute values of any two W_y(u): choose
two signed Hadamard rows aligning those two coordinates and cancelling
the other two, and average. Thus every pair must have magnitude sum
at most 54 to improve NL=996 to >=997.

In particular, four blocks affine-equivalent to any of the three
published KY9 242-nonlinearity seeds cannot improve: each has exactly
210 magnitude-28 peaks, and those four sets would have to be pairwise
disjoint in 512 frequencies, whereas 840>512. This holds for arbitrary
invertible linear changes of input, shifts, complements, and affine
output additions.

A different ansatz fixes one unchanged even KY9 block and uses three
odd blocks, each one or three truth-table flips from any of the three
published seeds, with independent spectral shifts (addition of linear
output forms). Spatial translations and output complementation do
not change magnitudes and are included in the necessary-condition
exclusion.

For an odd block with spectral shift a, let J be the overlap of its
old magnitude-28 frequencies with the even seed's magnitude-28 set
(translated by a). At every u in J, its modified magnitude must be <=26.

A one-flip modification must improve all peaks on J. Exact bitset
intersection across every seed pair, shift and bit gives zero such
pairs (minimum violating overlap counts: [[12,20,17],[14,18,18],[15,19,16]]).

For three flips, at most one may worsen each peak in J. The three
restricted bad-peak sets must therefore be pairwise disjoint. Build
a disjointness graph on the 512 candidate flip indices using inverted
bad-position bitmaps, then enumerate triangles with bitset intersections.
This avoids scanning its 22 million triples separately for every shift.

Across all nine seed pairs and 512 spectral shifts, precisely eight
three-flip candidates survive:

- even seed 1 / odd seed 1, shift 146: four 3-subsets of
  {30,240,365,387}.
- even seed 3 / odd seed 3, shift 511: four 3-subsets of
  {365,374,430,437}.

All pass the full pair magnitude bound against their corresponding
even reference, but every pair of odd candidates in each four-element
pool, including repeated candidates, violates the pair magnitude bound
at exactly 66 frequencies. Hence no triple of odd blocks can coexist.

The independent standard-library replay is
source/ky11_shifted_small_blocks.py (run from the nonlinearity folder).
The exhaustive check took approximately 39 seconds for all 4,608 shift
cases. No claim is made about five or more flips per block, arbitrary
linear transformations of the modified odd blocks, or all four blocks
being modified.

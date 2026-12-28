# Four independently shifted published 9-variable blocks

The following exclusion concerns blocks made from the three explicit
Kavut–Yücel 9-variable functions in arXiv:0808.0684, allowing independent
linear modulation, translation of input, and complement in each block.
It does not assume the four blocks are the same seed, but does not allow
arbitrary independent GL(9,2) input transformations or arbitrary truth-table edits.

For each frequency u, every block's Walsh magnitude is in {4,12,20,28}.
Across a 4-block concatenation, the four order-4 Walsh combinations
must have max magnitude ≤60 to achieve balanced NL≥994 (also necessary
for any unbalanced improvement over 996). If the four magnitudes are
(a,b,c,d), the least possible max across sign choices is
a+b+c+d−2 min(a,b,c,d), attained when the sign product is negative.
Thus the inequality on magnitudes is an unconditional necessary filter.

Sort the four block seed labels and take the first spectral shift as 0
(by translating the Walsh frequency globally). Sort the shifts among
blocks of the same seed. The global Walsh translation need not preserve
balance; the final exclusion below checks balance at *all* frequencies.
For each pair of shifts of blocks 2 and 3, and each of 512 frequencies,
compute the permitted subset of the four possible magnitudes of block 4.
Precomputed 512-bit masks give all shifts realizing that subset at the
frequency. Intersect them, stopping when empty. This avoids enumerating
up to 512 fourth shifts independently for every pair.

`source/ky11_block_shifts.cpp` checks all 15 multisets of four seed labels.
It produces precisely 3072 surviving profiles; every one consists of two
pairs with identical seed AND shift within each pair. The runtime was
0.46s, with exact integer masks. The spectra in `results/ky9_spectra.txt`
are independently computed from the original seed tables by FWHT.

For two such pairs of magnitudes (a,a,b,b), the sign product must be
negative at every u where 2(a+b)>60. More than 256 of the 512 frequencies
satisfy this (also follows because each seed has 436 frequencies with
magnitude≥20). Before independent input translations/complements, the
sign product is identically positive because each pair is identical.
Translations and complements multiply the product by an affine character.
An affine character nonconstant is negative at exactly 256 frequencies,
so the sign product must be identically negative. At no frequency can
any choice of two pairs of equal positive magnitudes with negative sign
product sum to zero: one pair cancels and the other does not. In particular
W(0) cannot be zero after any common modulation; the function is not balanced.

For the unbalanced threshold max≤54, any paired profile has at least one
frequency with max Walsh combination ≥2·28=56. So neither the n11
balanced nor the general record can be improved within this block family.

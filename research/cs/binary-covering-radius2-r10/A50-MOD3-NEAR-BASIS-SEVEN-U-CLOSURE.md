# Close all affine seven-flat residue repairs whose direction contains U
This is a scoped addition to the complete affine <=6-flat exclusion, not all rank7 flats.

Let V=F2^10/U (16 labels), where U is the original seed's six-dimensional span of high multiplicity directions. An affine rank7 flat containing U as a direction is the preimage of an affine line {a,b} in V. There are120 lines. If ternary excess residue changes only in that line's two fibres, the projected excess residue can change only by opposed increments at these two labels (total residue mass fixed). Exhaustively testing the three increments on each of the120 pairs against the ternary spectral restriction yields only zero change, all120. Therefore the same two population residue representatives as the U-case remain complete. Exact Walsh-cap and capacity enumeration (allow the five special directions of need80 to fall to64 only if affected) yields25,091 profiles in the relaxed pass; check internal coverage and exact line eligibility afterward. There are1600 distinct line/mass pairs.

The seed sign table g at all nonzero y is affine in z with slopes0 and the five special labels 2,3,5,9,13; the five special classes are complementary 3D character subspaces with seven nonzero characters each. At any line {a,b}, the only possible nonzero repair modes are those at y whose fibre slope equals a or b. The direct mode count is:
  45 pairs 0 modes (already impossible);
  50 pairs 14 modes;
  10 pairs 28 modes;
  10 pairs 56 modes;
  5 pairs 70 modes.

For a special label a in the affected line, its seed residue fibre is2 on an affine 3-flat of eight points, zero elsewhere, and its ternary Fourier support in the U characters is only the corresponding slope class plus trivial. Pick a special class not in {a,b}. Its seven nontrivial Fourier coefficients cannot change, and are all zero in this special fibre. Its projected residue onto the corresponding 8 cells must therefore equal 2 modulo3 in every cell (total mass mod3 is1, 8=2 mod3). Hence **actual excess mass at each affected special label is at least16**. Applying this to the population table leaves only (2,12) or (2,16) for every linear line containing label0, and (16,16) for every pair of two special labels.

* All15 linear lines: internal r mass in U exactly2. Across the 63 nonzero U directions, test all2016 such residue vectors against the fixed four or five nonconstant character groups (28 or35 coefficients). Every one fails. This closes the high56 and70-mode cases without subset enumeration.
* All10 special-special lines: both affected residue masses16. Their active character supports are two complementary 3-dimensional spaces, and each seed fibre residue is already supported spectrally in one of these. Thus any modified residue on U is an 8×8 matrix (row_function+column_function mod3). Enumerating the 45 row and45 column value-count distributions gives only the mass16 patterns. Expanding these counts with one row value fixed to zero produces136 distinct matrices. Among 18,496 pairs per line, 128 satisfy the ternary spectral condition; all 1280 are excluded by 2D projected residue marginals across all candidate centroids.
* All50 14-mode lines: exact Gray-code enumeration of819,150 nonempty alternatives. Residue lower masses and congruence against exact population caps exclude818,800; all350 remaining fail the original two-dimensional centroid-marginal certificates. No survivors.

Consequently all120 affine rank7 support flats whose direction contains original U are now excluded. This is not a substitute for the remaining arbitrary rank7 search. All ordinary exact scripts included; no Lean claim.

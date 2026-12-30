# Exact six-exchange closure of the 3,735-family library

Target: ternarycode-a3-7-3, a ternary length-seven minimum-distance-three
code of size 100. This is a partial exclusion, not a solution.

The earlier archived checkpoint `valid99-switch-closure-20261230/closed3735.chk.gz`
contains 3,735 isometry classes closed under all exchanges of up to three words.
For a k-for-k exchange between valid 99-word codes, irreducibility implies
strict Hall: any nonempty proper subset of additions has at least one more
distinct old blocker than its cardinality. Otherwise a smaller exchange (padding
deletions within the final removal set if needed) decomposes the move.
The blocker incidence graph is therefore connected. Enumerating compatible
connected addition sets under this condition and union budget k is complete
for irreducible trades. Every result canonicalizes to the existing library.

- k=4: specialized scan 3,590,158 candidate unions, 262,332 cells, zero trades;
  separate generic and connected DFS replay agree.
- k=5: specialized scan 2,750 irreducible trades, no new classes; independent
  connected DFS and tight-subset optimization both agree.
- k=6: full connected DFS 91,645,497 nodes, 3,118 irreducible trades, no new
  classes, 108.546s. The tighter DFS pilot was capped at 3,399 parent classes;
  it is not a complete independent replay and is slower despite fewer nodes.

All completed k=4,5,6 output checkpoints have identical SHA256:
b6dd05dc500402d6f52ea6fe276afc6878c21625000d266f614182531024d44c.
Compile the included C++ programs using g++ -O3 -std=c++17. See main
functions for arguments. The input is the decompressed earlier checkpoint.
The same exact layered canonicalization was independently checked in the
previous archive. New source includes corrected build issues.

Consequence: any hypothetical 100-word code shares at most 92 words with
any isometric image of any of these 3,735 classes. Were overlap >=93,
a 99-subcode would be within six exchanges of a library member and therefore
in the closed library, where a zero-blocker extension was never found.
This is universal for 100-codes *relative to this library*, not a bound on
the total number of 99-word code classes or proof of nonexistence.

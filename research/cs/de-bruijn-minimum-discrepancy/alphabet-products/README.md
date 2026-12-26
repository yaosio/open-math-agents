# Coprime alphabet products: exact de Bruijn lift

If gcd(a,b)=1 and U,V are cyclic de Bruijn words of order n on a and b symbols, their synchronized product W_t=(U_{t mod a^n},V_{t mod b^n}) is a de Bruijn word of order n on ab symbols. Every length-n pair-word occurs once by the Chinese remainder theorem. Relative phase is just a global cyclic rotation, not an independent improvement parameter. However, marginal discrepancy does not control all product-symbol discrepancies: these depend on correlations between the component symbols. A simple product of known optimal words need not be optimal.

## Exact finite test of the simplest product

Order two, alphabets 2 and 3: all anchored cyclic de Bruijn words (1 binary,
24 ternary) give products of discrepancy 4 or 6, never 2.

Order three: an exact DFS anchored at the unique pure-zero run, pruning
whenever a prefix pair-difference range exceeds 3, finds both optimal
binary necklaces and 300 optimal ternary necklaces. All 600 products
are valid 216-letter order-three de Bruijn cycles, but their discrepancy
histogram is {7:24, 8:288, 9:264, 10:24}. The entire exact restricted
test took under one second. This proves that combining optimal factors
by synchronized CRT alone does not solve even the 2×3 order-three case.
It is not an obstruction to products with different nonoptimal factors,
more flexible splicing, or arbitrary alphabet-six constructions.

## Stronger exact obstruction: unrestricted ternary factor at order three

We needn't require optimal component words. Anchor the ternary word at
its unique 000. Because 8 and 27 are coprime, each of the eight alignments
of the binary word with that ternary prefix occurs as a genuine contiguous
block in the full product. Thus the prefix difference range must be at
most three for *every* alignment. Prune immediately on any failure.

There are just two binary order-three cyclic words (independently
enumerated over the 32 tails after 000). For each, the search visits
496 partial ternary prefixes and rejects 650 extensions; no complete
locally feasible word exists. Runtime under 0.01 seconds for the test.
This is an exhaustive refutation of the synchronized coprime-factor
2×3 order-three product family, even with arbitrary component discrepancy.
It is not a negative result for unrestricted six-letter words.

# Exact recurring-path pruning for infinite word existence

General reusable technique: let F_k be an overapproximation (up to a finite alphabet symmetry group) of the length-k factors of at least one tail of a putative infinite word satisfying a factorial avoidance property. Begin with the empty word. Form eligible one-letter extensions and the directed graph whose edge for candidate w of length k+1 goes from canonical prefix of length k to canonical suffix of length k. An infinite word yields an infinite directed path in this finite graph. Its component sequence can leave any strongly connected component at most once, so a tail remains inside one cyclic strongly connected component. Retain exactly edges whose endpoints are in the same SCC. Discarded edges cannot be needed by every tail of any infinite solution. Repeat on the next length, reselecting a tail if necessary; no common tail across infinitely many levels is assumed. If any finite level is empty, infinite existence is impossible. This proof does not require the quotient graph to lift all cycles; all genuine paths project to it, which is the needed direction.

## Exact restricted exclusion: square-free ternary projection

Fix the merged pair {2,3}; permutation symmetry covers any merged pair. A four-letter shuffle-square-free word is in this subclass when replacing 3 by 2 produces an ordinary (contiguous) square-free ternary word. This is one natural approach to constructing an infinite four-letter word from a ternary square-free word.

At each step test projected ordinary-square suffixes, and literal shuffle-square suffixes by an exact FIFO recognizer with parity and subsequence feasibility pruning. This is sufficient since the parent avoids all such factors. Normalize under swaps 0↔1 and 2↔3. Apply SCC pruning at every level.

Results: the ordinary prefix enumeration has 50,350 valid canonical words at length62 and 45,070 at length70. The necessary recurrent population is just 312 at length62 (161× smaller) and 210 at length70 (214× smaller). It falls to 44 at length84, survives through87, then at length88 there are only 17 candidate edges and **zero edges in cyclic SCCs**. Thus no infinite four-letter shuffle-square-free word can have an ordinary square-free ternary projection obtained by merging any two letters. This is a restricted result; it does not settle general four-letter avoidability.

Independent exact replay: source/verify_projected_scc.cpp generates all four extensions then canonicalizes by explicit group action, rather than first-appearance pruning. Its shuffle-square test is a two-ended layer-by-layer exact queue meet rather than the first DFS. Its SCC algorithm is Tarjan rather than Kosaraju. Verified all checkpoint word sets at multiples of five and all counts through 88; independently reaches empty at 88. Replay logs in experiments. No Lean proof of this restricted result yet.

Build from this directory:
    g++ -O3 -march=native source/projected_scc.cpp -o /tmp/projected-scc
    /tmp/projected-scc 88
    g++ -O3 -march=native source/verify_projected_scc.cpp -o /tmp/projected-scc-verify
    /tmp/projected-scc-verify 88

The first executable saves checkpoint files into /tmp; the independent checker also works without them, or compares their exact word sets if present. Both use at most 128 bits for a pending queue; length88 is safe because any feasible pending queue has length at most44. For a different n>128, widen representation first. Source/projected_free.cpp is the baseline exact finite-prefix enumeration; it serves a different purpose (all finite prefixes, not just a necessary recurrent population).

Potential generalization: apply the same finite graph pruning in any symmetry-reduced factorial language or automaton-constrained word family, with the automaton state carried as part of each vertex. In particular the prefix Parikh parity walk on the 16-vertex cube can be constrained to a palette of visited states; ruling out palettes restricts any hypothetical infinite word. This is being investigated.

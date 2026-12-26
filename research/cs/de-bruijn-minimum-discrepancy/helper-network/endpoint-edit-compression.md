# Exact bounded-edit endpoint compression

## Theorem (all finite alphabets, word lengths, and substitution budgets)

Let w be a finite word over K symbols and d≥0. The endpoint signature of a word is the set of present symbols and relative order of their first and last occurrences (including coincidences when a letter occurs once). A property is *endpoint determined* if it depends only on this signature. Examples include the free-word predicate in incrementing-register de Bruijn research: each absent a must have a−1 before a+1, or any finite Boolean combination of statements that a symbol occurs and that one symbol occurs before another.

Construct c(w,d) as a subsequence:

1. Mark the first d+1 and the last d+1 occurrences of every symbol, or all its occurrences if fewer are available. Union these marks.
2. In each gap between consecutive marked positions, retain any min(d,gap length) positions. Delete all other unmarked positions.

For nonempty w, both endpoints are marked. If M is the number of marks, |c|≤M+d(M−1)≤2K(d+1)^2−d. For empty w take c empty. Then the set of **endpoint signatures reachable using at most d substitutions is exactly the same** for w and c(w,d). In particular a word is within d substitutions of any endpoint-determined property iff its compressed word is.

### Proof

An unmarked occurrence of a letter a has at least d+1 marked a occurrences strictly before it, and at least d+1 strictly after it. After ≤d substitutions at least one on each side remains a. Thus an unedited unmarked position cannot be the first or last occurrence of any letter after the edits. This holds both in the original word and in the compressed word because every mark survived compression. Consequently the entire endpoint signature can be computed using only marked positions (with their new values if edited), together with substituted unmarked positions. The latter are the only possibly relevant events inside gaps.

First take any ≤d edits of w. Retain every edit on a marked position. In each gap, list the substituted positions in increasing order and their replacement symbols. There are at most d such positions and no more than the gap's size. Map them in order onto the same number of retained positions in this gap; assign their replacement symbols to those positions. If a retained position already has the prescribed replacement symbol, the conceptual assignment is a no-op and costs no edit. The resulting compressed word uses at most d actual substitutions. All relevant events (marked positions and conceptual substituted gap positions) have precisely the same labels and relative order as in the original edited word. Every other retained unmarked occurrence is irrelevant to extrema by the preceding paragraph. Thus the endpoint signatures match.

Conversely, take any ≤d substitutions of the compressed word. Lift them to the very same retained positions in the original word. All additional unmarked positions skipped by compression are unedited and irrelevant to extrema, while the remaining relevant events have the same labels and relative order. Thus every compressed reachable signature is also original reachable. ∎

## Consequences

- For d=0, at most 2K positions preserve all endpoint properties exactly.
- For d=1, at most 8K−1 positions preserve both freeness and existence of a one-edit free neighbor. For K=6, any word of arbitrary length compresses to at most 47 positions. Since the orbit-edit graph's free predicate is F-invariant, the original isolation test (no free one-edit neighbor) can use this compressed representative for testing only; it does not assert that the compressed word has the same F-orbit or reservoir behavior.
- For N≥K, any word can become surjective using at most K−|support| substitutions: take one surplus occurrence for each missing letter. Thus minimum substitution distance to the free set can in principle be found by testing d up to K−1 on these short representatives. Linear preprocessing in N plus a function of K,d; no search over all length-N words. The compressed candidate count remains potentially large in K,d, so this is a parameterized reduction, not an efficient unrestricted algorithm or proof of the original conjecture.
- Naively testing one-edit candidates at K=6,N=1000 gives 5000 possible replacements, each requiring scanning the full original word if no incremental machinery. Compression reduces to at most 235 replacements on length≤47, with one linear pass. For d=2,K=6 the compressed length bound is 106 vs N=1000, limiting raw pairs of changed positions to 5565 instead of 499500. These are exact bounds on the compressed search, not measured software speedup. The exact reachable-set theorem is stronger than preserving feasibility of a single property.

## Verification

`endpoint_edit_compression.py` implements the compressor, exact endpoint signatures and an independent enumeration of all <=d edits for small words. The 240 deterministic random/block controls across K=2,3,4,6 and d=0,1,2 compared *entire sets* of reachable endpoint signatures, not just the free predicate; all passed. The theorem's proof is length-independent; these tests are falsification checks only. No Lean formalization yet.

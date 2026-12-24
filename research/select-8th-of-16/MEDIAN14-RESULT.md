# Reconstructed lower bound for selecting the seventh of fourteen

The established numerical result V_7(14) ≥ 25 was independently regenerated as a finite **unconditional ordinary computational proof**, without using any numeric lower-bound table in the final verifier. This is a verification of a published lower bound, not a new value and not a Lean proof.

The exact certificate has 55,752 chronological inference nodes: 30,385 projections, 25,365 comparison refutations, and two outcome-independent opening transfers. Its 6,688 terminal claims use only the proved combinatorial static lower bounds (6,661) or exact minimum/second-minimum bound (27). The independent verify_median_graph.py completed all nodes against the original Python analytical calculations, without consulting the search corpus or published numerical values. See verify-median-compact.log.

Reconstruct compressed graph from the numbered parts:

    cat median14-compact-graph.json.gz.part* > median14-compact-graph.json.gz
    sha256sum -c median14-compact-graph.sha256
    python verify_median_graph.py median14-compact-graph.json.gz

The 14-key lemma is one of the three remaining top-level inputs to the exact Fin16 lower-bound proof (RootThree.lean). The current computational certificate still needs a sufficiently efficient kernel-checked Lean implementation. The 16-key result is not being represented as a completed Lean proof or accepted LTS submission.

# Numerical-input-free ordinary proof of the depth-28 lower bound

The independent ordinary verifier completed the entire chronological graph: **747,621 inference nodes** (568,769 projections, 178,640 comparison refutations, 211 symmetric openings, one adjacent-median transfer), **18,981 analytic terminal claims** (18,940 static, 41 exact extreme). It reports root state the sixteen-key antichain, eighth rank, lower bound 29. Replay time 630.839 seconds. No published numerical lower-bound table is consulted; mathematical analytic bounds and projection/branch/transfer rules are the basis of the verifier. Combined with the independently reproduced published upper bound of 29, the ordinary computational evidence establishes V_8(16)=29.

**Not yet a completed Lean proof or accepted Left To Solve submission.** The complete kernel replay must still be made practical. The exact proposed statement PR #347952 is pending. No upstream solution PR has been submitted. The result is ordinary computation, not a claim that a 30-minute formal check has passed.

## Reproduction
See `verify-unconditional-root.log`, `verify_unconditional_root.py`, and the source dependencies in this directory. Reassemble the archive using the manifest in `root-unconditional-xz/`. It decodes to the JSON in `root-unconditional-candidate.json.gz` with SHA-256 b1a8b9bc27d03ca072c0ea2ba6b6d26ac713ca7a75ef43b160c5c3e48365b4e2. To replay, gzip the decoded JSON and run:

    python verify_unconditional_root.py root-unconditional-candidate.json.gz

Chronological references, poset validity, relation inclusion (explicitly validated candidate permutations), strict rank projection, twin-orbit coverage, analytic terminals, and the adjacent-median transfer are checked. In particular, the replay rejects any numerical terminal, including an otherwise known published exact lower bound. No source candidate's unproved numerical terminal is promoted to a fact. All lower dependencies have been reconstructed; the proof history is preserved in the earlier strata archives.

The four-input/three-input Lean bridge and individual semantic rules are kernel checked; the large instantiated graph is not. Do not confuse these levels of verification.

## Independently replayed grouped certificate

A second numerical-input-free representation, combining merged projections
and grouped comparison coverage, was independently replayed in **165.289
seconds**. It contains **187,273 nodes** (169,197 grouped branch proofs,
17,892 projections, 183 symmetric openings, one adjacent-median transfer)
and **12,588 analytic terminals** (12,551 static, 37 exact extreme).
Node count fell 74.95% from 747,621. The same root antichain requires 29
comparisons. The grouped verifier checks each stored permutation and
relation inclusion directly, checks each group's covered representatives,
and verifies exact twin-class coverage. No unproved numerical input or
fallback branch remains. See `verify-grouped-root.log` and
`verify_grouped_graph.py`. This compressed ordinary certificate is not
a full Lean proof. Generic group, packed permutation, wide-lane,
and union-coverage rules have separately passed the Lean kernel.

## Global grouped dominance compression

A third proof representation replaces dominated claims by explicitly
verified stronger claims, composes every grouped embedding, and
rebuilds chronology (no fallback cycles occurred). Independent replay
passed all **152,024 nodes** and **12,122 analytic terminal claims** in
**148.480 seconds**. The root remains the sixteen-key eighth rank with
lower bound 29. This is 79.67% fewer nodes than the first fully verified
747,621-node certificate. See `verify-grouped-dom.log` and
`compress_grouped_dominance.py`. Full kernel verification is still the
unresolved deliverable; do not confuse certificate compression with
a completed Lean proof.

## Regrouped proof with weighted reuse

A further exact regrouping over previously proved claims reduced the
graph to **145,298 nodes** and **2,788 analytic terminal claims**.
Independent replay passed in **86.458 seconds**, checking 132,885
grouped branch nodes, 12,306 projections, 106 openings and one
adjacent-median transfer. This is 80.57% fewer nodes than the first
unconditional certificate. The unweighted variant (145,878 nodes)
is also independently verified, in 84.517 seconds. The smaller graph
is an ordinary exact computational proof, not yet a full Lean proof.
See `verify-regrouped-weighted.log` and `verify-regrouped-root.log`.

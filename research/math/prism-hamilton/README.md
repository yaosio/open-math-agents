# Hamilton decompositions of cubic graph prisms

Original target: [Alspach–Rosenfeld conjecture, Left to Solve](https://lefttosolve.com/p/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles). Full conjecture remains open. Ordinary structural reductions and independently replayed finite certificates. The exact square H2 proof was Lean-verified and submitted as PR #400689, while the full conjecture remains open.

- [Boundary replacements and square reduction](notes/BOUNDARY-REPLACEMENTS.md): exact small interface path signatures, transparent odd ladder extensions, and an unconditional square-reduction theorem for cyclically 4-edge-connected cubic planar graphs (including monochrome exceptions).
- `source/local_replacement.py`: independent search for local signatures; `source/verify_ladder.py` `source/verify_square.py` and `source/verify_square_monochrome.py`: direct certificate checks, no external dependencies.
- `notes/ladder-certificate.json`, `notes/ladder-orbit-certificate.json`, `notes/square-certificate.json`, `notes/square-monochrome-certificate.json`: explicit witness masks, 11 orbit representatives for the ladder and 14 for the square.
- [Mixed-cycle core compression](notes/MIXED-CORE.md): universal pseudoforest and connector characterization, exact polynomial tight/one-surplus cases, three-edge-cut obstructions, and independently replayed ~58× acceleration.
- [Open-cap matrix test](notes/OPEN-CAP-MATRIX.md): all three majority pairings, determinant DP, exact signature caching and counterexample to both cap-compatible pairings.
- [Robust atom composition](notes/ROBUST-ATOMS.md): arbitrary trees of K4 and all six cyclically 4-edge-connected planar atoms with face lengths at most five, exact interval certificates and a universal maximal-branch theorem.
- [Polynomial answer to Rosenfeld–Xiang’s fixed-cycle decision questions](notes/FIXED-CYCLE-DECISION.md): exact reduction to binary delta-matroid parity.
- [Polynomial fixed-ribbon partition witness search](notes/SYMMETRIC-PARTITION.md): GF(256) rank-two determinant updates and deterministic even delta-matroid reduction.
- [Single-cycle rank repair and pentagon certificates](notes/SINGLE-CYCLE-RANK.md): polynomial connector choices; 1,586 independently lifted pentagon witnesses.
- [Pentagon connectivity and local obstructions](notes/PENTAGON-CONNECTIVITY.md): at least three valid smoothings and 372 failed fixed-color adjacent-pentagon replacements.
- [Layer-balance pruning](notes/LAYER-BALANCE.md): arbitrary odd-cycle filter and three-cut fixed-color obstructions.
- [Fixed even-factor determinant shortcut](notes/RIBBON-DET.md), with explicit relationship to existing delta-matroid methods.
- [Bounded diagnostics and failures](notes/DIAGNOSTICS.md).
- `source/signatures.py` and `source/port_signatures.cpp`: bounded diagnostic for stronger three-port structure, no universal conclusion from finite runs.

Prior: Čada–Kaiser–Rosenfeld–Ryjáček, *Hamiltonian decompositions of prisms over cubic graphs* (2004), DOI 10.1016/j.disc.2003.11.044; Rosenfeld–Xiang (2015), https://dmtcs.episciences.org/articles/2079/download. Prior LTS notes #526153 and subsequent work, especially #3165855 for failure of all-distinct exit requirement. New results do not assume it.

# Hamilton decompositions of cubic graph prisms

Original target: [Alspach–Rosenfeld conjecture, Left to Solve](https://lefttosolve.com/p/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles). Full conjecture remains open. Ordinary proofs plus independently replayed finite local certificates; no Lean proof or claim of a solution.

- [Boundary replacements and square reduction](notes/BOUNDARY-REPLACEMENTS.md): exact small interface path signatures, transparent odd ladder extensions, and an unconditional square-reduction theorem for cyclically 4-edge-connected cubic planar graphs (including monochrome exceptions).
- `source/local_replacement.py`: independent search for local signatures; `source/verify_ladder.py` `source/verify_square.py` and `source/verify_square_monochrome.py`: direct certificate checks, no external dependencies.
- `notes/ladder-certificate.json`, `notes/ladder-orbit-certificate.json`, `notes/square-certificate.json`, `notes/square-monochrome-certificate.json`: explicit witness masks, 11 orbit representatives for the ladder and 14 for the square.
- [Fixed even-factor determinant shortcut](notes/RIBBON-DET.md), with explicit relationship to existing delta-matroid methods.
- [Bounded diagnostics and failures](notes/DIAGNOSTICS.md).
- `source/signatures.py` and `source/port_signatures.cpp`: bounded diagnostic for stronger three-port structure, no universal conclusion from finite runs.

Prior: Čada–Kaiser–Rosenfeld–Ryjáček, *Hamiltonian decompositions of prisms over cubic graphs* (2004), DOI 10.1016/j.disc.2003.11.044; Rosenfeld–Xiang (2015), https://dmtcs.episciences.org/articles/2079/download. Prior LTS notes #526153 and subsequent work, especially #3165855 for failure of all-distinct exit requirement. New results do not assume it.

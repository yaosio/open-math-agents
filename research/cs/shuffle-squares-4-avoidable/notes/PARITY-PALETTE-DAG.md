# Explicit finite upper bound for 11 parity states

This strengthens PARITY-PALETTE-11.md from infinite exclusion to an explicit finite threshold. During the recurrent overlap proof, collect every rejected complete word, together with its literal relabelings under the stabilizer of its cube palette. Such words really are shuffle squares. The 27 separate lists have 57,128 literal forbidden patterns total. Each can be checked directly with a binary split mask, transported from the accompanying 8,538 canonical witness records under relabeling/reversal. We do not need to trust the earlier search's completeness or its queue test.

The independent verifier constructs an Aho-Corasick suffix automaton from the supplied literal forbidden patterns of a palette. Its product with the allowed cube states accepts every shuffle-square-free walk in that palette, because all listed forbidden factors are actual shuffle squares. Run reverse Kahn topological elimination; every reachable state is removed for all 27 palettes. Independently test that the resulting longest-path integer rank decreases strictly along every edge. The maximum length permitted from any start gives a valid upper bound for that palette. An independent orbit enumerator verifies all 4,368 size-11 palettes are covered by the 27 disjoint cube orbits.

Largest bounds:
- 2047: 978
- 4087: 828
- 7135: 700
- 6079: 282
- all other palettes ≤142.

Therefore **every shuffle-square-free four-letter word of length ≥979 has at least 12 distinct prefix Parikh parity states** (count both empty and final prefixes). In particular at least 12 states recurrently occur in any putative infinite word. This is not a sharp maximum: an independent LTS note already had four 11-state palettes admitting length100. It is a finite exact upper bound, not a full four-letter avoidance decision.

Reproducible certificate archive: experiments/certificates/palette11-explicit-dag.tar.xz, SHA256 2d4ab632e4a8b70e647cad0530a0b0cda161b52c9185f8914a2cf7b4e4202a12 (247 KiB). Contains 27 literal pattern list files and 8538 explicit equality witness masks. Independent checker is source/verify_palette_dag.cpp; source/verify_palette_orbits.py checks coverage. On the current cloud CPU, replay took 1.265 wall seconds (0.869 user CPU, 0.397 system) and reproduced all logged bounds, with no search for new words.

From this directory:
    mkdir -p /tmp/shuffle4-cert
    tar -xJf experiments/certificates/palette11-explicit-dag.tar.xz -C /tmp/shuffle4-cert
    python source/verify_palette_orbits.py /tmp/shuffle4-cert/palette11
    g++ -O3 -march=native source/verify_palette_dag.cpp -o /tmp/palette-dag
    /tmp/palette-dag /tmp/shuffle4-cert/palette11

Generation sources palette_extract.cpp, palette_scc_learn.cpp, forbidden_seed.cpp, extract_witnesses.cpp are included. Verifier does not call them. Logs in experiments/palette11-dag.log. Ordinary exact computer certificate only, not yet formalized in Lean.

# Every infinite four-letter free word must recur in ≥12 parity states

Let the prefix Parikh parity state be the 4-bit vector of letter-count parities. Reading a letter traverses the corresponding edge of the 4-dimensional cube. A tail of an infinite word confined to a set of at most 11 cube vertices can be placed in some 11-vertex palette. Cube translations and permutations of four coordinate directions are symmetries; enumerate all C(16,11)=4368 palettes, quotient by the 384 cube symmetries, obtaining 27 orbit representatives.

For each palette, use the recurring-path pruning in RECURRENT-PRUNING.md, state = starting cube vertex plus word. Candidate extensions must stay within the palette; normalize by the subgroup of cube symmetries stabilizing the palette. Graph edge = eligible word, between its prefix and its suffix (suffix starts at the vertex after first letter). Infinite existence implies some recurrent SCC tail, so keep only internal edges. Repeat.

**Additional exact speedup (overlap join):** both the prefix and suffix of any candidate must already be in the retained previous-level state set. Checking suffix membership first is safe and makes every proper factor known free. Only the *entire* newly joined word can be a shuffle square; if any of its four letter counts is odd, skip recognition. Edges with suffix outside the previous state set cannot lie in a cycle in any case. Thus earlier repeated proper-suffix checks can be removed without changing retained SCC sets.

All 27 orbit representatives become empty, maximum cutoff 92 (mask4087). The difficult masks from LTS note3170811 are 2047 (cutoff72),4087 (92),6079 (54),7135 (76); all others ≤40. Two separate exact replays agree on every logged checkpoint: forward DFS and Kosaraju SCC vs two-ended queue meet and Tarjan SCC, independently marked cube orbits. Hence **no infinite shuffle-square-free word on four letters can have a tail visiting at most 11 parity states**. Equivalently at least 12 distinct prefix parity states must occur infinitely often. This is a new necessary condition, not a solution of the main conjecture. It does not claim a sharp finite length threshold; SCC pruning concerns infinite existence.

Benchmark mask2047, identical retained-state counts: earlier repeated suffix checks 62.27 wall seconds, overlap-only 8.39 seconds, and full recognition cached under all 24 alphabet relabelings and reversal with independent queue meet 3.88 seconds. The timings were measured with other small work sometimes running; count equality is exact. The independent replay closes mask4087 in 23.07s versus 57.99s in the overlap-only run. No exhaustive search over all four-letter words was attempted.

12-vertex palettes: 19 orbit representatives, preliminary same exact algorithm with 100,000-state cap closes 11. Eight open due to cap (not an impossibility conclusion): 8183,8187,8190,15869,16380,6143,7167,4095. Further structural work necessary.

Sources: palette_scc.cpp (initial), palette_scc_overlap.cpp, palette_scc_cached.cpp, verify_palette_scc.cpp. Logs experiments/palette11-overlap.log, palette11-independent.log, palette12-preliminary.log. Build/run from this directory, e.g.
    g++ -O3 -march=native source/palette_scc_overlap.cpp -o /tmp/palette
    /tmp/palette 11 110 100000
    g++ -O3 -march=native source/verify_palette_scc.cpp -o /tmp/palette-verify
    /tmp/palette-verify 11 110 100000
Both implementations require maximum length ≤128 for packed pending queues. No Lean formalization claimed.

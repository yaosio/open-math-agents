# Sorrell7: asymmetric-error code, target 199

Problem: https://lefttosolve.com/cs/p/miplib-sorrell7
Record asks for at least 199 distinct 11-bit words with max directional Hamming difference >= 2 for every pair. The current published 198-word incumbent from MIPLIB is independently valid but not an improvement. The official words checker accepts only a larger code; no negative result is claimed.

Reference: https://miplib.zib.de/downloads/solutions/sorrell7/8/sorrell7.sol.gz
Independent literature/data: https://llm4mip.github.io/instances/details/sorrell7/source.md (reports no gain within a bounded neighborhood). Prior task notes report extensive heuristic and exact local work. We investigate structured reductions rather than repeat those searches.

## Progress (2026-12-25)

1. Split by a coordinate: for fixed two internally feasible half-codes, all cross conflicts form a bipartite graph. Maximum matching gives the exact largest independent combination. Found 112-word 10-bit seed halves quickly (first search 0.132 s). 100,000 pairings and coordinate relabels completed approximately 1.02 s; largest 11-bit code remains 198.
2. Layer-count relaxations are valid but weak (232, worse than known 210); do not use as a claimed improvement.
3. Exact primitive neutral trade exploration found 64 distinct incumbent-size codes organized as six independent switches. See PLATEAU-CUBE.md for general exact maximum-matching extension and core blocker-pair enumeration. A search of up to six outside words across the entire cube completes in 0.36 seconds, no improvement.
4. SAT experiments with up to 4,6,8,10,12 outsiders reached conflict budgets; UNKNOWN, not infeasible.

No 199-word witness or global bound yet. Search timing excludes preprocessing when explicitly stated. Codeword lists use 11-bit integers or binary words as documented in respective tools.

Update: direct connected search with core and toggle-block obligations avoids materializing candidate groups. Exact K=8 search 70.1 s -> 0.0884 s; K=13 now complete in 12.8 s. No gain. 1,000 independent small abstract graph brute-force tests agree (588 positive, 412 negative). Prior published local radius certificate is a solver result (COPT infeasible at 12 removals); its scope is different. See PLATEAU-CUBE.md.

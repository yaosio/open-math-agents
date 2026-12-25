# Deadline pruning and conditional prefix exhaustion

If a geodesic of length L begins with selected rules A and endpoint x at
depth t, define F(u)=distance_A(0,u) (infinity for unreachable).
At every subsequent position t+j the visited vertex u must satisfy
F(u)>=t+j: adding rules can only shorten distance. Therefore in the
allowed-rule supergraph, a BFS from x which discards vertices after
their deadlines still gives a superset of possible continuation vertices.
The earliest feasible arrival cannot be made worse by replacing it with a
later arrival, since prerequisites are already relaxed to the supergraph.

Independently, the cube is bipartite. A continuation must alternate
parities and cannot repeat a vertex. Relax the path into two independent
unit-job deadline schedules on the reachable vertices other than x.
Opposite parity slots are t+1,t+3,... and same parity slots t+2,t+4,...
Sorting vertices in nondecreasing deadline order, schedule a vertex if it
meets the next free slot, otherwise discard it. By the standard earliest
deadline exchange argument this maximizes the number schedulable on each
side. If these are O and S, at most min(2O,2S+1) moves are possible.
Likewise a path in any SCC uses at most min(size,2min(even,odd)+1)
vertices of that SCC, then can never return to it; the longest weighted
condensation path is an independent upper bound.

Validation: prefix_deadline.py checks 1,679 random BFS shortest prefixes,
and all prefixes of the known 50. Deadline-aware reachability further
cuts the paper prefix at length35 from 65 to 63, and alternating
capacity reduces that to 58. At depth45 prior reachability allows 52,
new upper bound is 50. At depth30 prior reachability is90, deadline
reachability89, alternating capacity74. No cut below real 50.
Random controls saw 37 additional alternating capacity cuts; deadline
reach had no further cuts on these short random profiles.

C++ deadline/SCC/parity beam finds 29 in 0.193 s wall. Exact
relabeling version uses invariant colors only to partition the search
and then lex-min of full graph encoding across unresolved permutations;
no hash-only equivalence. True twins can be exchanged without changing
key. 20,000 relabel controls passed. n5 relabel version 71,784 attempts
instead of 76,398; measured 0.113 s wall but CPU .108 versus .086 for
deadline variant, so no claim of a CPU speedup.

Known n6 optimum39: original prefix beam width50k found verified
39 in 125 s wall (18 rules). Width10k had best38. All three fresh n7
beams (plain width30k, parity width10k, deadline width15k) exhausted
retained beams with best47, below record50. These runs are HEURISTIC,
not global exclusions.

## Conditional exhaustive searches at the paper example
A known geodesic can have many equivalent action words (311,364
labelled shortest action paths in forward orientation) but at depth12
only three nondominated selected-rule/endpoint pairs; in reverse
orientation only two. Generate these pairs by DP along arcs on a shortest
path DAG, deduplicating the selected-rule set and current endpoint, and
dropping strict superset pairs at the same vertex. Reverse transition
graph by flipping effect and translating old goal to zero; self-guard
unconditional normalization handled separately.

Once seeded, if no beam truncation occurs, every extension that retains
the seed rules and admits a shortest path of length >=51 passing through
that seed endpoint at its original depth is tested: defer new rules until
the first needed move, ignore extraneous rules and preserve exact
prefix distance. Directed-distance cuts and upper bounds are sound.
Equal-endpoint subset dominance is safe by replaying the suffix with
only needed rules. All three forward and both reverse depth12 seed
searches exhausted without truncation (one initially truncated at
30k width, repeated at 50k; max 30,267 nondominated). Forward counts
96,513 + 959,532 + 584,594 attempts; reversed 74,996 + 165,840.
No extension in these restricted classes reaches 51. This is a
computational exclusion only for those seeds, NOT unrestricted 51
impossibility. The prefix agreement condition includes selected rules
and endpoint, not merely the first 12 flip labels. Width30k depth10
seed did truncate; cannot claim exhaustive there. All depth15 variants
also exhausted without truncation, but contained in depth12 case.
Sources and exact seed/log files included. 

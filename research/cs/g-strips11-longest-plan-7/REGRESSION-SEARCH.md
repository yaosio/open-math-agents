# Partial-goal regression, bidirectional search, goal-preserving saturation

Public LTS note #3114656 (brownjasonlee) independently suggested looking at backward tokens/holes. The following is our implementation and analysis of this perspective.

A partial goal R is a consistent set of literals. Regress an action p→e when e∈R: remove e, impose p, reject if p conflicts with a remaining required literal. Starting state satisfying this regressed conjunction can execute the action and satisfy R (possibly a no-op, so at most one move). Conversely in a shortest forward plan's last useful action, the effect is required; otherwise omit it. Induction proves exact shortest regression search. A rule either merges two required tokens (if p already required), relocates one to a free variable, or flips a token's sign with an unconditional rule; the number of specified bits never increases. Regressing the paper50 task found length50; source token-count dwell distribution 7:1,6:1,5:8,4:13,3:25,2:2. The hard middle concentrates around 3/4 specified bits, not one hole.

Subset dominance: if Q⊆R is reached by regression in <=d(R), any exact state matching R also matches Q; R needn't be expanded. For n7 known50, forward expanded104 states, backward raw133, backward with subset dominance128. On 200 random fully specified n7 tasks: forward5330 expansions/0.034s, regression dominated7724/0.100s (raw12558 expansions). On n10 fully specified: forward25052/0.453s, regression51209/2.375s. **Partial goals** n12 k=2, 80 tasks: forward9572 expansions/0.271s vs backward626/0.007s, all answers exact match (~39x this run); k=4, 80 tasks: forward18422/0.434s vs regression4288/0.020s. Authoritative baseline is independent ordinary BFS. These are measured test distributions, not universal performance claims.

Adaptive bidirectional meet: exact state s meets partial R iff s satisfies R. Expand either frontier layer; if depths a,b are complete, a meeting d<=a+b is optimal because any shorter solution splits at some prefix <=a and suffix <=b. Dominated backward requirements can be replaced by smaller requirements already reached. Use a mask-to-bits index, enumerate full matching states only when fewer than current forward dictionary. 460 random controls match both search methods. n12 k=4: bidirectional reduced expansions18422→1942 and time0.581→0.060s; simple regression0.083s in this comparison; for k2 pure backward fastest. Known50 bidirectional107 expansions vs104 forward, no advantage. General technique helps partial-goal settings, honest no speed win for current full-goal hard instance.

Symbolic regression prefix: impose guarded backward layers from full fixed goal, all regressed states at depth t require rank(s)>=L-t for every matching full state. n7 prefix depths1/2/3:14/92/357 theoretical partial states, grouped2394 links. Fixed controls paper50/51 pass, n5 fixed-goal calibration20s (not better than6s free-goal). 

Partial profile D_k(A): maximum over reachable k-literal conjunctions of shortest attainment length. Paper50 profile [7,19,27,41,49,50,50]; known49 seed [7,22,27,44,47,48,49]; reverse-equivalent seed [5,9,21,39,46,49,49]. The known49 graph has harder partial 2/4 goals than paper50. A promising intermediate target is D4>=45 rather than blind full-distance optimization. Exact rank partial-goal formulation requires rank>=L for all full states matching partial goal and one tight path terminating at a matching state. Retain full parity caps and correct subgroup symmetry (positive, negative, unspecified classes), no goal-reversal assumptions for partial goals. Fixed paper k4 target41 accepted, 42 refuted. New search partial goal mask15 bits3 threshold45; any actual full diameter>=51 saved as candidate, else new hard partial task can seed construction.

Goal-preserving saturation: for any computed shortest distances d and partial goal R attained at B, choose 1-Lipschitz H(s)=max(0,B+c*Hamming(s,R)), c∈{-1,0,1}, then potential r(s)=min(d(s),H(s)) (use infinity for unreachable states). It is 1-Lipschitz along original transitions and r=B at all matching states. All rules respecting this potential can be added simultaneously without lowering the partial-goal distance below B, potentially unlocking long unreachable completions. Deletion then saturation changes correlated rule groups rather than arbitrary individual edits. Tested published50/known49 seeds, one deletion and cap shape per best partial profile, 281 distinct saturated rule sets in2.17s; max50 (not new), 5 >=49. No exhaustive claim.

### New partial-profile objective (11:49 UTC)

Instead of maximizing full-state diameter alone, a constructive
quality-diversity portfolio directly optimizes hard partial goal
distances. A single ordinary 128-state BFS yields the full distance
table. Encode all 3^7 partial assignments by ternary digits (0/1
required, 2 free). For each free digit, its minimum attainment
distance is exactly min of the two children replacing it with 0
or1. A bottom-up transform therefore obtains all partial goal
distances in O(3^n) time and space, not a separate BFS for every
goal conjunction. Let D_k be the max finite attainment distance
of any k-literal partial goal from fixed start. Store categories
by D2,D3,D4, full diameter and reach count; select by D_k objective
and mutate edge rules or starting sign normalization.

New finite portfolios (200k attempts per k2/3/4) tested 140777,
142547,139675 unique graphs within each run respectively. No51.
The k3 portfolio produced a guide partial-profile-best-803.rules
with **independently verified profile [7,20,39,46,49,49,49]**,
80 reachable states from start0. Its hardest specified three-literal
target mask26 bits2 has distance39, versus paper50 profile D3=27;
four-literal mask113 bits80 takes46, full endpoint88 takes49.
This is a new hard-partial-goal guide, not a claimed world record
or a solution of longest shortest plan. New k-target profile
objective and ternary transform are reusable for other goal sets.
All recorded profiles independently replayed by straightforward
projection of every reachable full state to each partial goal.
Prior D2=22 guide remains harder than new k2=20; no false novelty
claim there.

Goal/endpoint-preserving multi-cone potential saturation of the new
D3 guide (random reach-preserving deletion, cap by max of partial
and full Hamming cones) only produced9 unique variants, max49.
No evidence of a 51 through that particular operation. Testing
exact arbitrary three-row neighborhoods and tightly scoped partial
D3>=40/D4>=47 SAT around the new guide next. Any actual global51
requires independent ordinary BFS and official checker replay.

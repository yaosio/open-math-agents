# Further exact search reductions (02:05-02:14 UTC)

## Time domains, required effects, local subcube bounds
Layered walk and matching relaxation domains can shrink by generalized
arc consistency of all-different. Given a full assignment matching
layers to states, construct directed alternating graph on rights:
matched right r -> each candidate v for r's assigned layer. Edge
r->v can belong to some full matching iff v reaches an unmatched
right or v reaches r (alternating cycle). Delete unsupported
candidate assignments. Repeat exact-layer walk reachability and
matching support filtering to fixed point. This is standard
all-different propagation specialized to hypercube time layers.
Narrow time domains (not necessarily singleton) also give upper
distance labels: if at time j true vertex is in set D, then any
guaranteed path from every member of D to u bounds actual distance
from start to u by j+max_{v in D} d_G(v,u); reverse analog. Use
these to forbid one-edge shortcuts. If a variable is forced to
opposite values at two successive fixed-value layers, a transition
with the later effect must occur in between. Collect all available
guards along compatible candidate edges in that interval as a
necessary OR clause. Any segment of a shortest path is shortest;
if all candidate states on an interval fix some coordinates, it
projects to a task on the remaining d variables. Segment length
cannot exceed M_d. At length M_d+1 every segment changes at least
d+1 coordinates. If just d+1 may vary, every such coordinate must
flip, and forced endpoint signs imply local required effect ORs.
Use known M5=29,M6=39 only if allused option requested; otherwise
the hypercube bound 2^d-1. Code edge_delete_domains/gac/interval/
subsegments.cpp. Added constraints reduce n6 witness nodes from7090
to5972 with subsegment variant, but CPU .114s vs .068 waypoint,
no across-the-board speed gain. 120 positive/negative small exact
controls passed domains/GAC/interval/subsegments/controller/guided.

Controller projection: if k variables have guaranteed unconditional
moves in both directions, project them away. Every projected action
needs at most one removed-variable literal; at most one extra move
before each action restores it, then at most k final moves. Hence
L<=2*M_{n-k}+k. More generally, a block with guaranteed ability to
set any one of its literals in <=c moves and connect any two block
assignments in <=D, holding exterior fixed, gives L<=(c+1)*M_{n-k}+D.
Test three-coordinate blocks by guaranteed reachability for every
outside/block assignment. No measured gain on easy n6 witness so far.

Two-optional-edge short path: in guaranteed graph use H/J distances
from start/to goal, take all available nonguaranteed edges from
H-reachable sources as multi-source seeds at arrival cost H+1,
propagate through guaranteed graph, then test second optional edge
and J suffix. Any resulting walk length<L forces one of those two
edges disabled even if an overall shortest walk contains many
optional edges. Strong opposite branch: if requiring an optional
edge's whole OR clause makes guaranteed graph contain short path,
that edge must be disabled without branching. Code edge_delete_twocut.
Calibration modest node reduction, no major speed claim yet.

## Guided exact branch order
Normalize published 50-plan graph by permuting a farthest available
goal of each weight to the canonical target; reverse orientation
also available. Prefer removing non-guide guards, preserving guide
until it becomes necessary to change it. This is purely branch
ordering, not an exclusion. Weight5 target31 reached 49 in 59 nodes;
unrestricted positive goal still not found. Code edge_delete_guided.
Exact canonical memoization hashes only color partitions; full
relabeled available rule masks and sorted clauses are equality.
Failure cache limited to 500k and guard counts20..55, no correctness
dependence. In n6 easy target test 6 cache hits over401 queries for
negative weight6, modest benefit only.

## Covering templates instead of enumerating rule subsets
Partition all 162 nonpaper effective unary rules into 41 groups
of four (last group smaller). For every unordered pair of groups,
including repeats, test the exact subgraph class of paper20 +
their union. Every graph containing at most two distinct nonpaper
rules lies in some tested template, and indeed every graph whose
nonpaper rules lie in <=2 groups (up to8 extra rules). These are
exact covers of whole subsets, including arbitrary paper deletions.
861 templates all exhausted, zero unresolved, total 955,956
recursive visits, 12.847s aggregate algorithm time (30-template
pilot plus 831-template continuation). No >=51. This supersedes
earlier partial two-extra heuristic tests and strengthens exact
one-extra result. Code edge_delete_cover.cpp. Triple cover using
12,341 group triples underway, exact only after all templates
finish. Group-size pilots 2,3,4 estimated size4 fastest total.
Learned exclusion in full search: if current available guard set
outside aligned paper guide occupies <=2 certified groups, branch
cannot contain 51. Relabel original group masks along same guide
permutation; group bound must only be enabled with matching proof.
Code edge_delete_guided_cover.cpp, guide-fw-*.groups.

No new 51. All exact negative statements above specify the
restricted class. Full all-ones goal class excluded earlier;
other three full classes remain active.

## Exact minimal path support
For exact length L, choose a geodesic and an inclusion-minimal subset
of its graph rules preserving every transition of that path. Removing
rules cannot shorten distance, so length remains exactly L. Every
retained rule must exclusively enable at least one transition of the
chosen path, otherwise it is removable. This WLOG restriction applies
to unrestricted rules or arbitrary-deletion templates, not families
with externally fixed rules. From layered domains, collect all possible
source states of each effect. A rule cannot be essential if none of
these sources matches its guard, or every matching source is already
guaranteed by clauses not containing that rule. Remove all such rules,
propagate clauses to fixed point. 120 small exact controls agree with
independent brute template BFS, 42 positive. n6 39 witness now 18
rules (previous variant 19), .123 CPU no clear speed win. Code
edge_delete_minimal.cpp.

## Guaranteed mutual-distance packing
Any set in mutual radius-r ball of the guaranteed graph has directed
diameter <=2r, whether or not the ball center is visited. Any exact
geodesic visits at most 2r+1 members (distance between first and last
must equal their index difference, but guaranteed path through center
has length <=2r). Greedily pack disjoint residual subsets of balls,
charge omissions |B|-2r-1; when corridor size minus omissions <=L,
no L-step simple geodesic. Complements/overlap removed still within
diameter bound. Code edge_delete_balls.cpp, experimental timing.

## Current measurements and source notes
Full seven-variable goal classes1/3/5 active. Exact n6 weight2 40
benchmark checkpoint active (initial window variant capped unknown).
Two-slot mask3 90M visits still active, no conclusion. Triple group
cover past halfway, all completed templates exact so far. No answer.
Guide-cover branch pruning tested on weight5, only 2 early exclusions
in first 1M nodes; interrupted redundant portfolio, no exact result.
All prior user updates use cautious comparison; LTS checker confirmed
again positive-only (tools/cs/more/records/g-strips11-longest-plan-7.json
blob35004179909df39cd2ff9463aee83e1bd7987684, README says non-existence
proofs not checked). 

### 02:22 UTC: full triple cover and resumable benchmark
All 12,341 group triples of the 41 groups of four completed, 45,027,073
recursion nodes, 484.649 s algorithm time; zero unresolved. Thus no
>=51 witness can be obtained by arbitrary deletion of paper rules
and adding rules confined to <=3 groups (in particular <=3 added
rules anywhere). Raw log SHA256
86917d8c0dc72bafa627f6aac8d581cb6547588fa1f33035b238fe12e927cdb8.
Compact per-template audit table and compressed logs saved separately.
This is only a restricted exclusion.

N6 exact L40 remaining goal weight2 first checkpoint batch reached
100M nodes in 969.268s, UNKNOWN, saved 59 pending disjoint states
in 7.2 KiB; not an exact negative result yet. Resume same frontier
with stronger combined algorithm (GAC, minimal support, interval
required effects/segment subcube, repeated domain filtering, two-edge
branches). It finds n6 39 in5865 visits, .138 CPU s (more per-visit work).
Checkpoint preserves previous search coverage, not a new cold run.
Fixed lift of both newly found n6 39-rule sets by adding arbitrary
incidents on 7th bit while retaining fixed exterior: excluded 51
across all odd goals, only 600 and133 nodes respectively. Arbitrary
deletions of original 6-switch rules + any new-bit incident rule
(68-rule templates) still under investigation. Edge-level CEGIS
(shortest path DAG clauses) n5 60s reached17 only; not promising.

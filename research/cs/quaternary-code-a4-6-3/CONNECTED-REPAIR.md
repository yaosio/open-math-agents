# Exact connected blocker-set repair for independent sets

General setting: graph G, independent incumbent C. For any candidate
vertex x outside C, B(x)=N(x) intersect C (the incumbent blockers).
A compatible candidate set X improves C iff |X|>|B(X)|, where
B(X)=union_{x in X} B(x). The new independent set is
(C minus B(X)) union X. This is standard augmenting-set reasoning;
see Andrade/Resende/Werneck, https://optimization-online.org/2008/01/1898/
and https://link.springer.com/article/10.1007/s00373-015-1660-0.
The following combined exact algorithm is our implementation and
analysis, not a claim of independently invented Hall theory.

For an inclusion-minimal improving X ( nonempty B unless direct gain):
1. |X|=|B(X)|+1. Otherwise remove one candidate and gain remains.
2. The bipartite incidence graph on X and B(X) is connected. A
   disconnected component would have positive gain on its own.
3. Each blocker has >=2 neighbors in X. A unique neighbor could be
   removed, releasing that blocker and preserving gain.
4. More generally, for every nonempty S subset B(X),
   |N_X(S)|>=|S|+1. To see this, the proper subset
   Y=X minus N_X(S) satisfies |Y|<=|B(Y)|<=|B(X)|-|S|;
   if Y empty the inequality is immediate. This is the dual strict
   Hall property. All of its neighbors must be pairwise compatible.

To exhaust improvements removing <=K incumbent vertices:
- Restrict candidates to <=K blockers. Iteratively peel any
  candidate that is the only potential neighbor of one of its
  blockers. Matching saturating all candidates proves no gain in
  any subset.
- Enumerate only connected unions of candidate blocker patterns,
  never all choose(M,K) deletion sets. Grow by intersecting patterns
  while size <=K; deduplicate. For each union U, collect eligible
  candidates with B(x) subset U. Count bound, blocker degree bound,
  and an exact clique search decide whether >|U| compatible words
  exist. A greedy coloring is a safe upper bound on compatibility
  clique size; recurse if necessary. Every minimal improvement's
  connected blocker union is covered.
- Strengthen by compatible pair support, not merely count degree:
  if blocker b in U lacks two compatible eligible candidates,
  any final minimal improving union R containing U must contain
  B(x) union B(y) for a compatible pair incident to b. Branch
  only on U union one such feasible support. If no pair fits
  budget, reject. A smaller support mask dominates its superset.
  Select the deficient b with smallest prospective list.
- Use verified automorphisms of the incumbent and full Hamming
  graph. Canonicalize each blocker union under the subgroup,
  including an orbit anchor. A minimal gain R containing U is
  carried along by the same automorphism, preserving compatibility
  and blocker incidence. No unverified symmetry assumptions.
- Precompute the minimal compatible-pair support unions per
  blocker orbit representative. It suffices even to start from
  such a support union, rather than every candidate pattern:
  every nontrivial minimal gain contains at least one pair support.
  When all U blockers have supports inside U, check capacity/clique;
  otherwise branch on required support. Only after a closed U
  fails improvement, extend by connected candidate patterns.
  On-demand Hall subset zeta-transform also provides valid
  necessary bounds, but was slower in tested cases; triple support
  variant likewise had little extra practical value.

For q-ary Hamming distance d, projection onto every n-d+1 coordinates
is a resource. Two codewords conflict iff they share one resource.
An incumbent occupies each resource at most once. Obtain blockers by
resource-owner lookup without generating dense pair conflict graph.
For (8,4), 57344 resources, vs tens of millions of conflicting pairs.
Packed symbols / BMI2 bit extraction make this fast.

## Measurements (Dec25, actual local exact neighborhood tests)

Published 352-word (8,4) code, search radius K=6:
SAT fixed six-removal step 23.13s (exact UNSAT); connected unions
ALL up to six 6898 groups/0.0709s; hybrid subset lookup0.0263s;
pair-support variant3132 groups/0.0113s. No gain.

Same baseline K=8: connected114478 groups/6.305s; pair support24492
groups/1.304s; verified group384 symmetry gives146 groups/0.0091s
(search phase only, symmetry preparation separate). K9 old 300k
cap UNKNOWN, pair support85063/10.03s exact, symmetry548/0.100s
exact. K10 symmetry1934/0.627s exact; K11 7268/4.238s exact.
Precomputed minimal support K12: 158780 candidate pair choices,
83279 raw masks,52206 minimal (all five blocker orbits), only
8070 representative unions,45 support-closed,31 actual clique
calls; 6.50 seconds INCLUDING pair precomputation. Fast variant
equivalent 5.85s. All no improvement within these radii. There
are 6,249,470,860,903,891,060,440 ways just to choose 12 deleted
words from 352; this algorithm does NOT visit all those sets.

Other baselines:
(7,4)128 additive/cyclic, translation group128; K11 exact140
symmetric union representatives, and precompute K12 exact1596
support unions, all rejected. (7,3)512 additive, translation
group512; K12 precomputed exact7749 support unions, all rejected.
(8,5)76 punctured published (9,6) code, automorphism subgroup24:
K9 exact31486 representative unions/7.78s; K10 exact247779/144.8s,
precompute alternative128521/68.8s; no gain. K11 cap/unfinished,
no blanket claim. 
Neutral balanced-swap pilots through ten found no neutral moves
for 352, 128, 512 baselines; 76 cap UNKNOWN. These look locally
stable, so diversify construction instead of unlimited radii.

## Controls and sources

180 independent small exhaustive delete/add controls (133 YES,
47 NO) match connected, hybrid, support, Hall and precompute
variants; 100 symmetric controls (69 YES,31 NO) independently
match translation and precompute symmetry solvers. 
Published 352/76 seeds: Laaksonen and Ostergard, 2017/2019,
https://www.cs.helsinki.fi/u/ahslaaks/codes/.
128 cyclic from Bogdanova et al. 2001. 512 recreated by seven
disjoint binary 2D graph subspaces in F2^5 (additive_7_seed.py).
All baseline records independently checked; no positive record
improvement as of 14:52 UTC. All timing examples are bounded
measured local scope, not global search projections.

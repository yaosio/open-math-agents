# A broader valid99 corpus and exact local augmentation scans

The separate 3735-family six-exchange-closed library is not representative of
all 99-word codes. Starting from 6681 distinct actual codes collected from
14 earlier research output files (included compressed input), exact
canonicalization appends 1270 classes outside the original library. Continue
single-exchange BFS twice, capped at 30000 and 100000 discovered classes;
the second run ends at 100006, 19697 visited, 251961 directed swaps. This is
NOT a complete closure or a global classification; multiple components may
exist. None of the visited codes had a zero-blocker extension.

Reproduce with g++ -O3 -std=c++17 and earlier closed3735.chk.gz input:
1. gunzip seed6681.txt.gz and the closed checkpoint.
2. global_valid99_append_corpus closed3735.chk corpus.chk < seed6681.txt
3. global_valid99_switch_graph_layered 30000 120 unused corpus.chk
4. global_valid99_switch_graph_layered 100000 120 unused corpus.chk
Resulting checkpoint SHA256:
92e9e0cb324d7dd367793499f5fa046ccd11c002de2d616569fbe2bd5e8041e8
(checkpoint includes all visited and discovered; zero-based indices 3735..100005
are the newly discovered classes). Cap by discovered count, not time.

Run each global_valid99_corpus_augment{2,3,4} corpus.chk 3735 in order.
All 96271 new classes have been checked for every possible net +1
augmentation which removes <=4 words. Each original code is validated.
No augmentation found. The previous <=6-exchange-closed library covers
the other 3735. Actual full ambient cube outsiders considered, no symmetry
or guessed construction assumption on extensions.

For minimal r-for-(r+1) augmentation, blockers of every proper subset are
at least its cardinality, and union of all blockers is exactly r. If
the incidence graph disconnects some component is already a smaller
augmentation. Thus at r=3 enumerate only actual triple masks and wedges
of overlapping pair masks; at r=4 actual quadruple masks, or a supported
triple plus intersecting mask adding one new blocker. Mask capacity bounds
enforce all proper Hall conditions. Independent helper reviewed concrete
C++ sources, confirmed completeness and indexing. Results:
- r<=2: 560433 pair tests, 1517107 triple tests, 6.876s.
- r=3: 25060293 supported triples (vs 15 billion naive), 7468189 pools,
  5564324 quadruple tests, 20.925s.
- r=4: 136057615 supported quadruples, 37531855 pools, 639683594 tests,
  136.83s.
Any hypothetical size100 code shares <=94 words with all 96271 screened
new families and their Hamming-isometry images; <=92 with earlier 3735.
No overall code-size upper bound follows.

A sample of high-fiber one-conflict near-100 sets from the much broader
corpus has 182 normalized phases outside earlier explicit forbidden masks
and overlap restrictions. Six representative seeds are included as
optional full-space solver hints; their feasibility is NOT asserted.

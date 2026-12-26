# Order n, alphabet 3: constructive proof plan and exact finite replays

Status: strong ordinary construction, not yet a complete kernel proof. The
small four-orbit super-root is credited to Cameron-Lyons (LTS note 3123154).
We independently reconstructed the missing switch table and boundary extension
proof. The note's seed strings are **difference arrays**, not words.

For n>=4, let D0=0^(n-1)2, D1=0^(n-2)11, D2=0^(n-3)122,
D3=0^(n-3)212. Difference array Delta(s) has Delta0=s_last-s0-1,
Delta_i=s_{i-1}-s_i modulo 3. A seed word is recovered by s0=0 and
s_i=s_{i-1}-Delta_i. Rotation register F shifts left, appends s0+1.
Delta(F s) is the left rotation of Delta(s); F^n translates all symbols by
1. Thus two words lie in the same F orbit exactly when their Delta arrays
are cyclic rotations. These four arrays have distinct rotation classes and
full period n for n>=4: each has one contiguous nonzero run bracketed by
zeros, with respective run 2,11,122,212. Hence each F orbit has size 3n.

Index the four core orbits (g,q,r), g=0..3,q=0..2,r=0..n-1, with word
F^(qn+r)(seed_g). The default successor N increments r with carry to q.
The actual successor G=N∘sigma, where sigma is a permutation of only 15
sources: for each q, rotate the three points with r=n-3 in g=0,3,2 in
that order; also swap the following three pairs:
- (0,0,n-2) and (1,0,n-2);
- (0,2,n-1) and (1,2,n-2);
- (1,0,n-1) and (2,0,n-2).
All other points have sigma identity. This produces the 15 switches
reconstructed by exact small MILP and checked symbolically by
ternary_template.py. Depth on g=1 is always 1; on g=0,2,3 it is
respectively 2+q,1+q,q modulo 3 when r<=n-3, and one greater when
r>=n-2. The pure words all lie in g=0 and have d(a^n)=a-1.

For a valid arc with head b, appended c and depths d_old,d_new, either
c=b+1 and depths equal, or c=d_old,d_new=b+1. The explicit core G
satisfies this; unchanged arcs preserve depths and the 15 special arcs
can be checked individually from the seed word formula. The compressed
switch sequence is:
  (0,0,n-3),(3,1,n-3),(2,2,n-3),(0,2,n-1),
  (1,0,n-2),(0,1,n-3),(3,2,n-3),(2,0,n-3),
  (0,0,n-2),(1,0,n-1),(2,1,n-3),(0,2,n-3),
  (3,0,n-3),(2,0,n-2),(1,2,n-2), returning to start.
Between listed switch states G follows the original register; each
remaining index reaches a switch by following its orbit. This proves
core cyclicity by 15 fixed links, independently of n. Formal arithmetic
proof of the switch links and arc validity remains to be written.

## Extending the core without search
Changing head of s by e changes Delta by subtracting e at location 0
and adding e at location 1. In original seed coordinates for F^r(s)
the pair is r,r+1 (cyclic). Write B(g,r,e) for Dg edited on that pair.
All core-neighbor orbits therefore have this form. The following direct
eligible classes have a witness phase q, where the original edge is
unmodified and the neighbor's head+1 matches the current depth:
- B(0,r,1), r<=n-4, q=0;
- B(1,r,1), r<=n-3, q=2;
- B(1,r,2), r<=n-3, q=1;
- B(1,n-1,1), q=1;
- B(3,r,2), r<=n-4 or r=n-1, q=0.

Every other boundary orbit is either a core orbit, another representation
of a direct eligible orbit, or exactly one extra adjacent transfer away
from a direct eligible orbit. The complete table of these choices is
ternary_boundary_certificate.py function rule. The bulk cases are simple
algebraic identities, e.g. D2 edited at n-3 by 1 equals D0, so
B(2,r,1) edited at n-3 by 1 equals B(0,r,1) because the two additions
commute. D2 edited at n-2 by 1 equals D1 rotated left 1, hence
B(2,r,2) takes one extra edit to B(1,r+1,2) after rotating right 1.
D3 edited at n-3 by 2 equals D0. B(0,r,2) takes another edit at r
by 2 to B(0,r,1). The remaining tail cases are finite explicit sparse
identities given in rule. Direct eligible targets are outside the core;
e.g. they have either at least four nonzero positions, two separated 1s,
or a different three-letter nonzero run. The table is validated for
n=4..200 by replay, not yet Lean-verified for all n.

Greedy extension: Let S be the union already joined, containing core.
For an unmodified edge u→F(u) in S, let v have the same tail as u and
head d(u)-1. If v is outside S, add its entire F orbit with constant depth
head(u)+1, then exchange the successors of u and v. Both new arcs are valid
by the depth identities. Each added orbit is merged into the growing cycle.
Outside the core, depths are constant per original orbit. All cyclic
translation phases of a parent are available, so *any* adjacent outside
orbit can be attached by choosing a parent phase whose depth matches the
partner head+1. If partner v is outside S, that edge is untouched; earlier
switches never affect the same desired pair twice. At maximal S, every
direct eligible boundary orbit belongs to S, and then every boundary orbit
belongs to S by the one-hop table. Every edge leaving S would have to come
from either the core or an ordinary attached orbit, both cases impossible.
The full graph of F orbits connected by head changes is connected because
successive register shifts append any desired letters, reaching any word
after n steps. Thus S is all ternary words.

For any valid arc define H'(s)=histogram(s)+e_{d(s)}. Then
H'_a(s)-H'_a(t)=[head(s)=a]-[head(s)=a-1]. Since no pure word
a^n has depth a, every H'_a(s) lies in [0,n]. Telescoping gives
absolute prefix-difference width <=n for adjacent letters; in a ternary
alphabet every distinct pair is adjacent in one direction. The permutation
G is a single cycle of shift-register arcs, hence a de Bruijn word;
discrepancy <=n, and >=n because each a^n appears. For n=3 use a finite
explicit word rather than this core template (the four orbit construction
applies n>=4).

This argument avoids enumerating the full exponential graph; the proof
obligation is a 15-switch seed and an explicit boundary class table.
Python independent construction verified n=4..11 (177147 windows for n11),
exact discrepancy n. H3 remains unsubmitted and formalization under way.

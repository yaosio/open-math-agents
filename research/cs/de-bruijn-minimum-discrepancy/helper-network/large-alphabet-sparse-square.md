# A sparse sole-zero square gadget for K=6, every N≥5

Ordinary exact construction for the sparse family x=(1,0,1,...,1) over six symbols. This addresses a specific obstruction from `large-alphabet-arbitrary-rich-core.md`: the auxiliary uniform forced word w=(2,0,1,...,1) has its sole 0 immediately after head2, so no one-edit free neighbor can insert the required missing middle marker4 between them. The new construction uses a q-dependent square of two-coordinate edits whose free orbit has nonconstant buffers, then exits to two free star orbits and a uniform free orbit. It does not address other sparse families or K≥7.

## 1. Why some natural same-tail repairs fail

If a head-variant cycle of length ℓ (distinct heads) shares one tail and swaps marked successors at every alphabet translate, and segment reservoirs Z_h are constant between consecutive marks, the transfer recurrence is

    Z_(next h) = R⁻¹ Z_h + e_(h+1) − e_(next h+1).

If Z at initial head h0 is uniform, unrolling the recurrence yields a cyclic multiset identity. Writing heads h_j, U_j=h_j+j, and M the multiset of U_0,...,U_(ℓ−1), its consequence is RM−M=e_(h0+ℓ)−e_(h0). For ℓ<K the unique nonnegative integer multiset of mass ℓ satisfying that identity is the cyclic interval h0,...,h0+ℓ−1. Thus ∑heads≡ℓh0 modulo K. This rules out a cycle of distinct heads chosen from {a,...,a+4}, including a and having uniform segment reservoir at h0=a+3, for K≥7: the sum of relative heads is negative with absolute value ≤6, and cannot be divisible by K. For K6 the only possible sum −6 would require exactly the four heads with offsets −3,−2,−1,0; but the multiset condition gives h_j=h0+π(j)−j, with π a permutation of 0,1,2,3 and π(0)=0, so no displacement ±3 is possible among j>0. Thus the obstruction holds also for K6. This is only a restriction on this same-tail single-mark constant-segment architecture.

A square of two edits is more promising. For general a=K−5, begin with w=(a+1,0,T), and choose two tail positions i<j with donor symbols d,e∈1,...,a; the variants change i to C=a+3, j to0, or both. The both-edited word is free when the original B symbols are retained: missing markers A=a+2 and D=a+4 have witnesses a+1 before C before the new later0. However, if all four pairwise square edges are swapped at both cuts for all translations, and U_(u,v) are pre-i segment colors, the recurrence gives

    R U_(1−u,1−v) = U_(u,v) + (−1)^u D_i + (−1)^v D_j,
    D_i = e_(d+1)−e_D, D_j=e_(e+1)−e_1.

Uniform U_(0,0) forces D_i+D_j=0 by applying the recurrence twice and comparing translated vectors. That is impossible with d,e≥1 and targets C,0. Small arithmetic tests for K6,...,12 over every possible fixed subset of the four switches also found no closed cycle containing both w00 and free11 with U00 uniform, already before safety. The construction below drops the unnecessary assumption that every translate uses the same switch decisions.

## 2. Exact four-orbit square

For K=6, N≥5 define tags

    W00 = (2,0,1,1, 1^(N−4)),     W01 = (2,0,1,0, 1^(N−4)),
    W10 = (2,0,4,1, 1^(N−4)),     W11 = (2,0,4,0, 1^(N−4)).

The edited positions are i=2,j=3, indexed from0. The four columns of the switch table below refer to the swaps W0v↔W1v at F^(qN+i) for v=0,1, then Wu0↔Wu1 at F^(qN+j) for u=0,1. A 1 means exchange their outgoing successors; their tails are identical at that phase, so every exchange remains a legal appended-letter transition.

    q    i/v0 i/v1 j/u0 j/u1
    0      1    0    0    0
    1      1    0    1    0
    2      0    1    0    0
    3      0    0    0    0
    4      0    0    0    1
    5      0    1    0    1

All unswapped successors are the default incrementing register. Since all four F-orbits are disjoint, this defines a permutation on their union. Start at W00 phase zero with uniform buffer, follow the single resulting permutation cycle, and determine each next buffer using the exact token-transfer recurrence. At N=5 the attached standalone checker `sparse-square-k6.py` verifies that this visits every one of the 120 square states once, returns to its initial buffer, and satisfies all singleton and cyclic interval safety inequalities. The W00 states at phases 0 and 3N both have uniform buffer; W11 at phase1 has buffer (0,1,1,1,2,1). No claim of constant buffers is made on the W11 orbit: its nonconstant buffers are the essential new feature of this repair.

## 3. Join the original isolated x orbit

Let X=(1,0,1^(N−2)), Y=(3,0,1^(N−2)). Use the standard paired two-head exchanges at every F^(qN) on X and Y. The constant post-mark segment reservoirs are Zx=ones−e3+e4 and Zy=ones+e3−e4, translated by q, as in the previous full-period pair construction. Since K=6 is even, this yields two cycles, containing marked X phases of opposite q parities. At each X marked phase the buffer is the q-translate of ones−e2+e3, so the equal-tail edit from X head1 to W00 head2 transfers exactly to uniform. Join at q=0 and q=3, where W00 is uniform as checked above. This merges both original pair cycles into the connected square cycle without changing any buffers. The exact checker additionally verifies the combined permutation and safety directly, without trusting the separate pair argument.

## 4. Exit to a uniform free orbit

At phase1 of W11, the word is s=(0,4,0,1^(N−4),3), with buffer (0,1,1,1,2,1). Change its head0 to3, obtaining

    V = (3,4,0,1^(N−4),3),    buffer star(anchor1,depth0).

The exact buffer transfer is +e1−e4. The missing symbols2 and5 have witnesses 1 before the final3 and 4 before0. Thus V is free, with constant safe star reservoir. Exchange the equal-tail successors to join its default orbit to the core.

Change the first 3 of V to2. The new free word is

    V1 = (2,4,0,1^(N−4),3),   buffer star(anchor1,depth5).

Only symbol5 is missing, with witness4 before0. Use the common translation +2 at the head edit: original head3 becomes5, new head2 becomes4, giving transfer +e0−e5. Finally change the last3 to5,

    U = (2,4,0,1^(N−4),5),    uniform buffer.

Missing symbol3 has witness2 before4. Rotate that edited last position to the head and translate both words by +1, giving transfer +e5−e1. The resulting U orbit has uniform reservoir throughout and is free; it is the external uniform free exit of this sparse core. The exact checker joins all three orbits sequentially and verifies one cycle on all nine F-orbits, full interval safety, and the prescribed constant V/V1/U colors.

## 5. Why the fixed certificate works for every N≥5

The nine orbit representatives have distinct primitive cyclic sequences of nonzero twisted differences (computed from predecessor minus current, with a −1 twist at the first coordinate):

    W00: (2,5,4)
    W01: (1,5,4,2,5)
    W10: (2,2,3,4)
    W11: (2,2,4,5,4)
    X:   (1,5,5)
    Y:   (3,3,5)
    V:   (4,5,4,5,5)
    V1:  (4,4,4,5)
    U:   (2,2,4,4,5)

Every sequence is primitive under cyclic rotation and no two are equal. Pumping the specified run of 1s only inserts zero differences, so these sequences remain unchanged. The full twisted-difference sequence must have primitive period N: any shorter period would rotate the cyclic nonzero-difference list nontrivially, which its primitivity forbids. The actual F-orbit period is then KN, since one N-step rotation translates letters by1. Hence all nine orbits are full and mutually disjoint for every N in scope.

All marked swap positions from the base construction lie outside the pumped run. This includes the i,j square cuts, qN x/y and x/W00 contacts, the W11 phase1 head edit, V first-head edit, and V1 last-letter edit. In each case the two equal-tail states pump their matching run by exactly the same amount. Thus the N>5 construction stretches only ordinary register edges along repeated copies of the run, inserts no extra swap and preserves the permutation cycle structure by edge subdivision. The old buffer is constant on each stretched ordinary-register segment. Every expanded histogram contains an old N=5 histogram plus the extra 1/2 copies (or their common translate), including intermediate cuts through the pumped run. Adding actual letters preserves every safety lower bound; their count is at most N−5, so the upper bounds and singleton caps remain safe as well. This proves the all-order safety and successor recurrence from the finite base certificate, rather than inferring them from the sample replays.

The standalone checker replays at any concrete N and verifies the whole nine-orbit connected subsystem. Sample N=5,6,7,8,10,30,100 all passed (up to5,400 states). For N=5 the certificate is just the fixed 24 switch bits, initial uniform buffer, and three fixed free exits; no search is used by the verifier. The switch pattern was found by a small exact path DFS that follows the single cycle with concrete buffers while assigning each swap once, pruning every unsafe phase. It found this pattern after 625 nodes, and exhaustively rejected the same four-orbit square with both w00 phase0 uniform and W11 **constant** star buffer after2,997 nodes at N=5. Neither negative finite result says larger gadgets or other alphabet sizes are impossible.

## 6. A second K6 sparse family: exactly one 1, all remaining 0

The opposite extreme X'=(1,0^(N−1)) also needs a special gadget: its uniform candidate W'=(2,0^(N−1)) has no one-edit free neighbor (adding 4 would require a 0 before the initial2 to witness missing1). An analogous q-dependent square, now editing original 0s at positions i=1,j=2 to 1 and4, succeeds for every N≥5. The tags are

    W'uv=(2, [1 if u=1 else 0], [4 if v=1 else 0], 0^(N−3)).

The switch table (same convention as Section2) is

    q    i/v0 i/v1 j/u0 j/u1
    0      1    0    1    0
    1      0    0    0    0
    2      0    1    0    1
    3      0    0    1    1
    4      0    1    0    1
    5      0    0    0    1

The standalone `sparse-square-k6-unique1.py` replays the N=5 base using the shared exact primitive functions of the preceding verifier. Starting W'00 phase zero uniform, it verifies one cycle covering all four orbits with safe buffers and exact recurrence. Both q=0 and q=1 marked W'00 phases are uniform. Join the two-head pair X'=(1,0^(N−1)),Y'=(3,0^(N−1)) by the usual K marked swaps, then attach its opposite parity cycles via these q=0,1 X'↔W'00 contacts.

A direct uniform free exit is available at tag01 phase 4N+3, where the word is s=(4^(N−3),1,5,3) and its buffer (1,2,1,1,1,0). Change head4→0 to obtain U'=(0,4^(N−4),1,5,3), uniform buffer (transfer +e5−e1), free because its lone missing2 has witness 1 before3. An equal-tail swap joins the default U' orbit. No intermediate free star bridge is needed for this second family.

The seven nonzero twisted-difference signatures with their intervening zero-run lengths are listed below (pairs are nonzero difference, number of zeros after it). They are primitive and distinct at every N≥5. In particular W'00 and Y' share the nonzero sequence (2,3), but place their positive zero-run N−2 at opposite positions, so cannot coincide. All other nonzero sequences differ also from the nine signatures of Section5; hence the two sparse constructions are mutually disjoint for all N in scope, though their uniform free exits still need connection via the larger free subsystem.

    W'00: ((2,N−2),(3,0))
    W'01: ((2,0),(2,0),(4,N−4),(3,0))
    W'10: ((1,0),(1,N−3),(3,0))
    W'11: ((1,0),(3,0),(4,N−4),(3,0))
    X':   ((1,N−2),(4,0))
    Y':   ((2,0),(3,N−2))
    U':   ((2,0),(2,0),(2,0),(2,N−5),(3,0))

The all-order proof uses precisely the same monotone edge subdivision and pumping as Section5, now adding 0s in the selected final block of the six forced/core templates and adding 4s in the uniform free exit. The same-tail contact at s→U' edits the first of the final pumped block's 4s, not the coordinate chosen to duplicate (the last such 4); their remaining equal tails align under pumping. The base N=5 has s=(4,4,1,5,3), so this distinction is concrete. All-other swap positions are outside the selected final pumped block. Full safety follows from the finite certificate and monotonic actual-count interpolation, as before. Exact sample replays N=5,6,7,8,10,30,100 each passed with one cycle on all 7KN states; separate coexistence checks N=5,6,7,8,10,30 found zero overlap with the previous 9-orbit family. The switch pattern was found by trying the small finite choice of two distinct tail edits, following an exact cycle-path DFS; successful variant needed2,851 nodes.

## 7. Overlap-free alternative for the sole-zero family

For global future integration, the first square (Section2) has a limitation: its W01 is itself an ordinary uniform-w template for a different binary x, but receives nonconstant colors here. The unique-one square likewise overlaps an ordinary template at W'10. These do not conflict with each other, but one must not blindly add every ordinary binary pair gadget. At N=5, checking all 64 possible marked x/y swap subsets and all safe initial reservoir compositions found no way to attach the separate x/y pair of either overlapping w template to the already fixed square via marked compatible contacts alone. Likewise the small exact four-orbit DFS found no solution with both w tags prescribed uniform at opposite-parity marked phases for these two fixed edit choices. These finite negatives concern restricted constructions only.

A better sole-zero square **avoids all ordinary binary marker overlaps** by editing both positions to exotic symbols. Let

    W''uv=(2, [4 if u=1 else 0], [5 if v=1 else 1], 1^(N−3)),

with switch cuts i=1, j=2. The both-edited tag is free (missing0,3 with witnesses5 before1 and2 before4). Use the switch table

    q    i/v0 i/v1 j/u0 j/u1
    0      1    0    0    0
    1      1    0    1    0
    2      0    1    0    1
    3      0    0    0    1
    4      0    0    0    1
    5      0    1    0    1

The exact base cycle is safe, and W''00 is uniform at marked phases q=0,3, so the original X,Y pair joins as before. At tag01 phase1 the word is s=(0,5,1^(N−3),3), buffer (1,0,1,2,1,1). Change its head0 to3 to obtain V=(3,5,1^(N−3),3), star anchor3, depth4. It is free: missing0,2,4 have witnesses5 before1, 1 before final3, and first3 before5. Three subsequent free edits give

    V1=(3,5,4,1^(N−4),3), star anchor3 depth1;
    V2=(2,5,4,1^(N−4),3), star anchor3 depth0;
    U =(2,5,4,1^(N−4),0), uniform.

The first edit replaces the first 1 by4 (delta +3), leaving at least one1; missing0,2 retain their witnesses. The second replaces first3 by2 (delta −1), leaving only missing0. The last replaces final3 by0 (delta −3), leaving only missing3 with witness2 before4. Exact equal-tail joins are obtained at cut2 with translation+2, head cut with translation+3, and last cut with translation+2 respectively, giving the indicated buffer transfers.

All auxiliary words (the three non-original square tags, V,V1,V2,U) have exactly three cyclic nonzero twisted differences outside {1,5}. Every ordinary binary x/y/w representative (h,T), h∈{1,2,3}, T binary, has at most two such differences because all internal tail differences lie in {0,1,5}; only the two head boundary differences can differ. This is invariant under F orbit and pumping. Thus the auxiliary orbits do not overlap any ordinary binary-marker orbit. Their nonzero signatures respectively are

    W''01=(1,4,4,2)
    W''10=(3,4,4)
    W''11=(4,4,4,5)
    V    =(4,4,4,5)
    V1   =(1,3,4,5,4)
    V2   =(1,3,4,3)
    U    =(1,3,1,3,3).

All are primitive. W''11 and V have the same nonzero sequence but distinct affine zero-run arrangements: canonical pairs are respectively ((4,0),(4,0),(5,0),(4,N−4)) and ((4,0),(4,N−4),(4,0),(5,0)); N−4>0. Hence all these auxiliary orbits are pairwise disjoint. Pump the selected final 1 coordinate in square/paired tags and corresponding 1 run in the free contacts; all swapped heads lie outside that coordinate, and the same elementary monotone safety/subdivision proof from Section5 applies. Standalone exact checker `sparse-square-k6-sole0-disjoint.py` passed N=5,6,7,8,10,30,100 (one cycle on10KN states) and uses no search. The fixed switch pattern was found after297 tiny exact DFS path nodes. This version is preferable for future whole-binary-family integration. The analogous overlap-free unique-one construction is not yet obtained.

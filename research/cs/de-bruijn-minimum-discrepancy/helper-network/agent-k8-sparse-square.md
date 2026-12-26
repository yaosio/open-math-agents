# All-length K=8 arbitrary sole-zero tail square gadgets

Partial constructions only; not a solution of every forced orbit or global extension of the rich core.

Set K=8, a=3, A=5, C=6, D=7. Take X=(3,0,T), where T is an arbitrary word over {1,2,3} containing each symbol and at least three 2s. Let Y=(5,0,T), W00=(4,0,T). In W10 change the first 2 of T to 6; in W01 change the second 2 to 0; W11 has both edits. Let i<j be the edited coordinate indices in the full word (thus i≥2). Retain one following 2, and one occurrence each of 1 and3.

## Fixed synchronized square
At phase qN+i, exchange the outgoing successors of tags W0v,W1v when the corresponding switch bit is1. At phase qN+j, similarly exchange tags Wu0,Wu1. The four columns are i/v0,i/v1,j/u0,j/u1.

    0  1 0 0 0
    1  1 1 0 0
    2  0 1 1 0
    3  0 1 1 1
    4  0 0 1 1
    5  0 0 1 1
    6  0 0 1 0
    7  0 1 0 1

Follow the resulting finite segment permutation from (q,t,b)=(0,0,0) with uniform reservoir. Here b=0 denotes the ordinary segment preceding the i swap at translate q (spans the previous j swap through i), and b=1 the ordinary segment preceding j. At each selected swap use the exact recurrence z' = z + e_(oldhead+1) - e_(newhead+1), with the edited symbols translated by q. Non-swapped F successors preserve the buffer.

The standalone verifier checks this visits all 64 segments once, returns to the initial buffer, and yields uniform W00 at q=0 and q=7 (both parities), and W11's before-i segment at q0 has z=ones+e_6-e_0.

## Exact all-order safety

It suffices to check mandatory retained positions, seven in total: head4, sole original0, edited first and second2, one retained third2 after both edits, and one each of 1 and3. All actual histograms contain such a mandatory histogram plus any other letters. If the latter is safe at length7, the full one is safe at length N: interval lower bounds can only grow; upper bounds and singleton caps grow by N-7, at least the additional count in any interval. Buffer sum remains 8.

At cuts qN+0 and qN+1, no tail coordinate has shifted. Before i, head and0 have shifted, donors and retained third2 have not. Between i and j, first donor has shifted but second donor and third2 have not. After j in the preceding translate, both donors have shifted, head and0 have shifted, while third2 may or may not have shifted. The retained 1 and3 can independently lie on either side of the cut unless at position0 or1. Enumerate all these mandatory choices (a conservative superset of actual histograms). Exact replay checks all 576 required histograms along the 64-segment cycle; none fail safety. Thus arbitrary donor positions, all remaining tail orders, and every N in the class are covered without a search or a finite length assumption.

## Full-period and disjointness certificate by finite automata

The nine chart languages (X,Y,W00,W01,W10,W11,V,V1,U) are regular. Write S={1,3}; the tail form is S* x S* y {1,2,3}* where x is the first donor replacement, y the second donor replacement; require at least one retained 2 after y and presence of both1 and3. For X/Y/W00 x=y=2. For W10 x=6, y=2; W01 x=2,y=0; W11 x=6,y=0. The free exits V,V1,U have x=6,y=0 but different head/end markers.

For each language a deterministic automaton tracks fixed prefix, stage before/between/after the two donors, retained-symbol mask, and optional fixed end marker. Each has exactly18 reachable states. To test whether two distinct chart representatives lie in one F orbit, write first x=P S at some cut, second y=translate_q(S) translate_(q+1)(P). Guess p=DFA_X state after P and r=DFA_Y state after translated S. A prefix P must reach an accepting pair from (X.start,r) to (p,Y.accept) in the synchronized alphabet product using translation q+1. Independently, suffix S must reach (X.accept,r) from (p,Y.start) in the product using translation q. Reachability in each finite DFA product is exact, and both parts must be nonempty for nonzero cuts. Zero-cut translations are tested separately; only literal equality at q=0 within the same family is excluded.

The verifier checks every ordered pair of the nine languages, every q from0 through7, and both cut types; zero nontrivial phase collisions. This certifies every chart word has full F-period 8N (a short period would supply a forbidden nonzero cut), and all nine orbit families are mutually disjoint for all arbitrary tails and lengths. The finite automata test does not enumerate possible T.

## Attach the original sparse pair and exit

Use the ordinary X/Y paired exchanges at qN, with post-mark segment stars ones-e_A+e_C on X and ones+e_A-e_C on Y, translated by q. The two parity cycles for even K attach to the square at uniform W00 q=0 and7 by swapping the outgoing edges of X and W00, exactly as the K6 construction.

At W11 phase1, the state has head0, then edited T (C before the new 0, all positive ordinary symbols preserved), then final A. Change head0 to A, giving V with star anchor1/depth0 by transfer +e1-e_C. Missing a+1 and D have ordered witnesses a before final A, and C before0. Next change V head A to a+1, giving free V1 with star anchor1/depth D; use common translation +2 to realize the required equal-tail transfer. Change last A of V1 to D (rotate it to head and translate +1), giving free U with uniform reservoir; its only missing letter A has head a+1 before C. Every free star is safe on the whole F orbit. The disjointness certificate above covers these exits and earlier gadgets. The actual compatible joins preserve one cycle.

## Independent checks

- agent_verify_k8_sparse_square.py: exact 64-segment/576-histogram finite check and 942 entire word-level replays (678,816 states), every successor and buffer safe, one cycle each.
- agent_square_orbit_automata.py: exact unbounded-language disjointness; uniformly validates K6 original square too.
- agent_generic_sparse_square.py: search for fixed switches using mandatory constraints, found K8 after 4,208 nodes. The fixed proof does not depend on DFS.

## Additional K8 mixed-donor family

Choose first3 and first1 as the two donors (in that order), each with at least a second copy retained. Required mixed tail restriction for simultaneous disjointness with the first family: T has one or two 2s, all before its first3; all other symbols arbitrary subject to first3 before first1 and ≥2 each3 and1. Replace donor3 by C and donor1 by0. The robust safety DFS found a different exact square pattern using the seven mandatory positions head,0,two donor positions,one retained3 after i,one retained1 after j,and one 2. Their possible shifts are conservatively modeled throughout the finite segments. The final V,V1,U exits are the same formulas and buffer colors.

The mixed regular languages alone are disjoint for unrestricted ordered first3/first1 donors, but combining them unrestricted with the β2 family creates genuine literal helper collisions across variants. The stated order/count restriction resolves this: agent_square_mixed_disjoint.py checks all eighteen language families together and finds zero nontrivial phase collisions. Its restriction is explicit and necessary for this particular combined catalogue; no claim is made that every such mixed tail must obey it or that another global coloring cannot do better. The second switch table is in agent-mixed-donor-sparse-square.json; its independent fixed verification follows.

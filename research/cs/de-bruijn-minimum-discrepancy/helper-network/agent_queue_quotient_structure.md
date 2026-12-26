# Queue interpretation and a prime-scaled block design

These are structural observations on the binary quotient automaton and a candidate construction that is eventually obstructed. No all-alphabet witness is claimed.

## 1. Exact queue interpretation

The bit automaton (agent_binary_quotient.py) is equivalent to taking items from an infinite periodic stream of integers with physical letters given by their indices modulo k. Maintain the least un-emitted index F. The available items are un-emitted indices in [F,F+k-1]. In canonical phase, bit i-1 for 1<=i<=k-1 records whether item F+i has already been emitted. The item at F itself is always un-emitted.

* Choosing relative a!=0 emits F+a, sets its previously unset bit, and leaves F unchanged.
* Choosing relative 0 emits F, then advances F past all consecutively marked items to the next un-emitted index. Its increment s is the first unset relative index, or k if the entire mask was set. Shifting the mask right s and changing the physical phase exactly reproduce step(mask,0,k).

Thus a quotient walk specifies a bounded-lookahead linear extension of the periodic stream: no item may precede another older item at distance at least k. The representation also accommodates arbitrary initial masks by treating marked items as already emitted and assigning each physical letter its next unseen occurrence (which lies in [F,F+2k-1]).

Any full permutation block emitted from mask 0 returns to mask 0 and advances the frontier by k, irrespective of the permutation. Extra emissions can be interspersed to create repeated triples.

## 2. Prime-field distinct-difference permutation blocks

For p prime, a normalized permutation P of F_p with first two entries 0,1 is called ratio-complete here if the p-2 ratios of successive nonzero differences are exactly F_p^* minus {-1}. Then the p-1 multiplicative scalings dP (one for each d!=0), each with arbitrary translation, cover exactly once every distinct difference pair (x,y) with x,y!=0 and x+y!=0 *within* their linear blocks. Indeed scaling preserves the ratio y/x, and at each ratio the p-1 scales cover every nonzero x.

A candidate cyclic permutation P=(0,1,1/2,...,1/(p-1)) has ratio i/(i+2) at triples starting with 1/i, 1<=i<=p-3, covering all nonzero ratios except {-1,1}. Its three exceptional cyclic ratios (starts 0,p-2,p-1) are -1/2,-2,1. Thus scaled circular permutations cover all distinct difference pairs, with one extra occurrence of each of the two special ratios (counted with multiplicity if they coincide). Linear rotations alone do not generally remove exactly those two extra ratios, since their start positions are not consecutive.

Small bounded diagnostic searches for a genuinely ratio-complete linear permutation were very easy in the tested primes, but do not prove a general theorem: p=3,5,7,11,13,17,19,23 succeeded with 2,6,21,54,123,102,838,733 backtracking nodes respectively (one fixed pseudorandom tie order). E.g. P=[0,1,4,3,2,5,6] works at p=7.

The product of all allowed ratios is 1, since the product of all nonzero field elements is -1 and the omitted ratio is -1. Telescoping the ratios shows that the last difference of a ratio-complete P is equal to its first difference 1. Write its last two entries U,V, so U=V-1 and V!=1.

## 3. An exact repeated-label boundary recipe

Suppose we use all p-1 affine-scaled copies of a ratio-complete P as permutation blocks. After each block insert one extra singleton, except one boundary with two extras. There are exactly p extra symbols, giving total length p^2. All distinct difference pairs are already covered within the permutation blocks, so every boundary triple must be repeated.

Write the current block's last two symbols as u,v, with difference d (its scale), and the next block's first two as w,z with difference e (its scale). Three useful legal-by-label boundary patterns are:

* A: insert x=v, next starts w=v-e,z=v. Cross difference labels are (d,0),(0,-e),(-e,e).
* C: insert x=v, next starts w=v,z=v+e. Labels are (d,0),(0,0),(0,e); this contains the pure triple.
* D2: insert x=v,y=v+e, next starts w=v,z=v+e. Labels are (d,0),(0,e),(e,-e),(-e,e).

Choose one C boundary whose next scale is e0, one D2 boundary whose next scale is -e0, and all other p-3 boundaries type A. Then all repeated difference labels (r,0),(0,r),(r,-r) for r!=0, plus (0,0), appear exactly once. To see this, pretend all boundaries were A; this would cover every nonzero one of the three repeated types exactly once. Switching to C removes opposite-pair label (-e0,e0), changes (0,-e0) to (0,e0), and adds (0,0). Switching to D2 at next scale -e0 adds exactly the removed opposite-pair label and changes (0,e0) back to (0,-e0).

If a block of scale d starts at t, its last symbol is v=t+dV. The next start is v-e in A and v in C/D2. Recursively choose translations by these formulas in any cyclic order of scales. They close after all blocks because sum of the nonzero scales is zero for odd p and the two translation corrections e0 and -e0 cancel.

Thus this is an exact difference-label construction (provided ratio-complete P exists), independent of balance and lookahead. Balance requires the inserted p symbols to be all distinct, because the p-1 full permutation blocks each contain every physical symbol once. In terminal values v_d, the recurrence is

    v_next - v = e(V-1)   at A,
    v_next - v = e V      at C and D2.

The first extra at every boundary is v, and the additional extra at D2 is v+e. These terminal-value constraints are nontrivial even before imposing queue legality.

## 4. Eventual queue obstruction to this particular boundary recipe

Suppose the inserted symbols really are all distinct, and some cyclic instance of the above recipe is accepted by the binary queue automaton, allowing an arbitrary initial mask. Cut at a block boundary before a full permutation. For each physical letter a let I_a be its actual next unseen stream index at this cut. The I_a are all distinct and lie in [F,F+2k-1]. After t complete permutation blocks, each physical letter's next unseen index is I_a+t k plus an extra k if its singleton extra has already been emitted. Before any particular singleton insertion, order the still-uninserted extra labels by increasing I_a.

At an A boundary, x=v is inserted, and the next permutation block emits w then x. Any still-uninserted label y with I_y<I_x has current item index I_y+t k less than the next x index minus k. To re-emit x legally in the queue (lookahead k), every such y must already have been emitted in that next block. Only w precedes x there. Hence x is first or second among the still-uninserted ranks. At C, x is re-emitted immediately, hence is first. At D2, insert x,y then begin the next block x,y. Neither of these first two block emissions can remove an older uninserted third label. Therefore {x,y} must be the first two uninserted extra ranks (in either order). This reasoning is unaffected by any additional older already-inserted item, which can only impose more restrictions.

Consequently the permutation of extra labels is generated by repeatedly choosing the first or second remaining rank in the sorted I list. Such a permutation is a concatenation of intervals

    [i+1,i+2,...,j,i]

(including singleton intervals): during any interval the smallest remaining rank i is postponed while successive second-smallest ranks are chosen, until i is finally chosen.

Each gap in the sorted I list is crossed at most three times by this extra sequence in linear order: forward within its own interval (if not first gap), backward when returning to i, and forward on departure to the next interval (the first internal gap can instead be crossed by the previous interval's arrival). A gap between intervals is crossed once. The total variation in actual indices is therefore at most three times their span, and including the cyclic closing gap adds at most one more span. Since span<2k, cyclic total variation is <8k.

If M distinct nonzero modular step values occur among consecutive extras, the total variation must be >=M^2/4: each modular value's absolute index difference is at least its shortest cyclic residue length, and at most two distinct values have any given shortest length. But the p-3 A-boundary steps e(V-1) are mutually distinct (the scales e are unique and V!=1), and each is a consecutive-extra step (there is no second insertion at an A boundary). With k=p this forces

    (p-3)^2 < 32p.

It fails for p>=38 (in particular every prime p>=41).

**Conclusion:** this exact-label affine primal block design cannot scale in its simplest all-A plus C/D2 form, even if its terminal values are balanced and an arbitrary initial mask is allowed. It does not rule out ratio-complete permutations, more intricate mixtures of boundary types, or other queue constructions.

### Generalization: arbitrary normal boundary choices in this block family

The same obstruction does not depend on choosing all other boundaries A. Suppose a balanced word consists of p-1 ratio-complete scaled permutation blocks, exactly one inserted singleton at each boundary except one boundary with two inserted symbols, and no insertion inside blocks. All p extras must be distinct. Since every distinct difference label is already covered by the interiors, every boundary triple must repeat a symbol.

For one extra x, the first boundary triple (u,v,x) forces x=u or v; the last (x,w,z) forces x=w or z. The middle (v,x,w) then gives just the A and C types above, or type B: x=u,w=u, with labels (d,-d),(-d,0),(0,e). The fourth nominal case x=u=z, v=w makes the first and last triples identical (u,v,u), and cannot occur in a difference-unique word. Thus every normal extra is repeated within the first two emissions of the next block.

For the double boundary with distinct extras x,y, the corresponding four triples (u,v,x),(v,x,y),(x,y,w),(y,w,z) allow only:
* D1: x=v,w=y (sequence u,v,v,y,y,z);
* D2 as above (u,v,v,y,v,y);
* D3: x=u,y=v,w=v (u,v,u,v,v,z).
The remaining alternating case u,v,u,v,u,v repeats a difference label and is excluded. In D1/D3 the last extra y is repeated immediately at the start of the next block, while the first extra x may not repeat until later; D2 repeats both within the first two. Thus at most one extra in the entire permutation can fail the first/second-uninserted-rank condition proved above.

Across any of the p-1 full blocks of scale e, the preceding boundary's last extra is its first or second symbol, and the following boundary's first extra is its penultimate or last symbol. Their modular difference (a step between consecutive extras) is therefore e times one of U,V,U-1,V-1. Since V-1=U, these are just three possible coefficients. For p>=5 U,V,U-1 are all nonzero (the first two positions 0,1 are distinct from the last two). With every scale e!=0 used once, each step value can occur at most three times across these blocks, so at least M=(p-1)/3 distinct nonzero modular steps occur.

Delete the at most one exceptional extra from the sequence and initial rank list. Every other choice of first/second remaining rank stays first/second after deletion, so the shortened cyclic sequence has total index variation <8p as above. Reinserting the exceptional extra increases this by at most twice the original span (<4p), giving total variation <12p. Hence M^2/4<12p, or

    (p-1)^2 < 432p.

This fails for integer p>=434. Therefore no construction of this exact scaled-permutation format with one extra per boundary and one double boundary can be queue-compatible for all primes, regardless of how the boundary types are mixed. The argument still permits moving extras inside permutation fragments or using some boundaries with no extras and others with longer fragments.

# Order-three structural reductions and balanced excursions

These are ordinary mathematical proofs, not Lean-checked results. The final section is a suggested near-core extension with an explicit caveat. No new unrestricted-alphabet existence theorem is claimed.

## 1. Ordered-token graph and exact exceptional count

In a totally ordered discrepancy-3 box, let the cyclic adjacent count gaps be y_i (indices modulo k), so y_i >= 0, sum y_i = 3, and emitting i moves one token from i to i+1. More explicitly, after choosing the linear order of letters, let y_i=c_{i-1}-c_i for i>0 and y_0=3+c_{k-1}-c_0. We use a future-context graph instead of the equivalent past-context graph: a triple w=(a,b,c) is an arc from inventory immediately before a, with context (a,b), to inventory immediately after a, with context (b,c). The arc exists exactly when all three consecutive moves a,b,c are possible in the starting inventory. To obtain a cyclic word, select exactly one arc per label, balance flow at every vertex, and require the selected support connected. An Euler tour reads the first character of successive arc labels; overlapping contexts guarantee those labels are its triples.

For each triple w and each i let

    p_i(w) = max_{0<=t<=3} (number of i in w[:t] - number of i-1 in w[:t]).

Then w is executable from y iff y_i >= p_i(w) for all i. To enumerate all lifted arcs over w, choose an arbitrary residual multiset of 3-sum(p_i) tokens and add it to p. This is equivalent to the preexisting min_tokens routine in ordered_tokens.py, with a cyclic shift of the inventory convention.

Call a label pinned if no chronological successor pair occurs in the triple: there are no positions s<t with w_t=w_s+1 mod k. A pinned label needs three distinct tokens (one may service only one of those moves), so its inventory is exactly the multiset of its labels and its arc is unique. Conversely a successor pair permits a token to service two moves, and a single token services all three iff the word is (a,a+1,a+2). For k>=3, inclusion-exclusion on the three possible chronological successor events gives:

* pinned labels: k^3 - 3k^2 + 3k;
* one-token labels: k, namely (a,a+1,a+2);
* two-token labels: 3k^2 - 4k.

The number of arcs is therefore the number of pinned labels plus k(3k^2-4k) + k * binom(k+1,2).

At any context (a,b) with b != a+1, the two future actions need distinct tokens, so the inventory contains both a,b with multiplicity, and the remaining token z uniquely identifies the vertex. Write this vertex as [a,b,z]. All off-canonical vertices have successor context (a,a+1).

## 2. Forced degree balance and an obstruction for k>=5 (proved)

The canonical incremented-register cycle cover uses for every triple (a,b,c) the arc

    [a,b,c] --> [b,c,a+1],

with inventory {a,b,c} before emitting a. This is always a feasible token transition, even if another inventory could also support the label. The mapping f(a,b,c)=(b,c,a+1) is a permutation of all triples, so the canonical cover itself balances flow at every vertex. Here "canonical" means this vertex convention, not a claim about a canonical-form search.

Fix a context (a,b) with a,b distinct and nonadjacent cyclically (b != a+1 and a != b+1). The only non-pinned outgoing labels at this context are

    (a,b,a+1), (a,b,b+1),

and the only non-pinned incoming labels are

    (a-1,a,b), (b-1,a,b).

They are two distinct labels in each case. In the canonical cover, their outgoing z positions are the multiset O0={a+1,b+1}, and their incoming z positions are I0={a,b}. All other labels in/out of this context are pinned and their arcs cannot change. Therefore any balanced exact-label selection must satisfy, as multisets over z,

    I + O0 = O + I0,

where I and O each contain exactly two z values (the chosen incoming and outgoing exceptional arcs).

Since I0 and O0 are disjoint two-element sets, I must supply each element of I0, and O must supply each element of O0. Hence I=I0 and O=O0. In particular, at a vertex [a,b,z] with z outside {a,b,a+1,b+1}, no optional arc can enter or leave, and the sole canonical incoming and outgoing arcs are pinned.

Now take k>=5 and the canonical orbit containing (0,2,4). Its consecutive triples under f, up to common addition mod k, are

    (0,2,4), (2,4,1), (4,1,3),

because f^3 adds one to every coordinate. Each has nonadjacent, distinct first two coordinates; each third coordinate lies outside the four forbidden z positions above. Thus every vertex on this orbit has its two canonical arcs forced and no other incident selected arcs. The orbit is a connected component by itself. It does not contain the pure triple (0,0,0), hence it cannot be the whole selected graph.

**Conclusion: for every k>=5, no order-three de Bruijn word with discrepancy 3 can have a fully ordered prefix metric.** This is a theorem about a restricted metric, not a negative solution to the unrestricted discrepancy conjecture. The proof makes no claim for k=3,4.

## 3. Stronger forced arcs at distant contexts (proved)

At the same nonadjacent context, the preceding multiset argument narrows the two exceptional outgoing labels to the two canonical z positions, possibly swapped.

If also b != a+2, the label (a,b,a+1) cannot use z=b+1: its head inventory would be {a+1,b,b+1} and its head context (b,a+1), which is again distinct and nonadjacent. There it would be an exceptional incoming arc at residual z=b+1, outside the mandatory set {b,a+1}, a contradiction. Thus (a,b,a+1) takes z=a+1, and the other outgoing label (a,b,b+1) must take z=b+1.

Consequently ALL outgoing arcs at contexts with b-a outside {-1,0,1,2} are fixed to the canonical register transition. There are only O(k) remaining context types as actual ordered pairs (at most 4k), compared with k^2 total contexts. This is stronger than counting pinned labels alone.

For an entirely pinned register orbit, its mandatory arcs contribute zero net degree imbalance at each vertex. It may be contracted for connectivity checks but NOT for flow balance: an optional arc entering one orbit vertex cannot balance another optional arc leaving a different orbit vertex.

A compact exact formulation can subtract all fixed arcs, assign every remaining label the positions of its one or two residual tokens, and impose multiset equality of chosen endpoint inventories plus fixed-arc imbalance at each context. The two-valued multiset equations above avoid expanding a Boolean variable for every lifted arc. Successor contexts have O(k) incoming/outgoing labels; their inventory tuples could be matched via a permutation/sorting network. This is a candidate implementation, not a measured runtime result.

## 4. Pure-triple excursions in 1/2 tournament metrics (proved)

Let 0 be the normalized reference letter, d_0a=0, d_a0=3, and for all pairs of nonzero symbols d_ab in {1,2}, d_ab+d_ba=3. Every tournament of this type satisfies the directed triangle inequalities. Deficits x_a=c_0-c_a must obey

    0<=x_a<=3, -d_ab<=x_b-x_a<=3-d_ab.

Emitting 0 increments every nonzero deficit; emitting a!=0 decrements x_a. Start at central state x_a=1 for all nonzero a.

For a!=0, let A={b!=0,a:d_ab=1} and B={b!=0,a:d_ab=2}. Emit

    perm(B) 0 perm(A) perm(B) 0 aaa perm(A) 0 perm(A union B).

Each perm denotes an arbitrary ordering of that set; the middle sweep MUST process all A before all B. This emits exactly three of each symbol, length 3k, and returns to center. Its deficit states, at the indicated boundaries, are:

| stage | x_a | x_A | x_B |
|---|---:|---:|---:|
| start | 1 | 1 | 1 |
| B | 1 | 1 | 0 |
| 0 | 2 | 2 | 1 |
| A | 2 | 1 | 1 |
| B | 2 | 1 | 0 |
| 0 | 3 | 2 | 1 |
| aaa | 0 | 2 | 1 |
| A | 0 | 1 | 1 |
| 0 | 1 | 2 | 2 |
| A union B | 1 | 1 | 1 |

Throughout, differences among non-special letters are at most one in absolute value (hence legal for every orientation). The only differences of magnitude two are between a and B before the pure run, or a and A after the run, precisely as permitted by their designated orientations. During the run a traverses 3 to 0; all intermediate states are legal by convexity of the pairwise inequalities.

For a=0, the excursion is

    perm(nonzero) 000 perm(nonzero) perm(nonzero).

It also has length 3k and returns to center (deficits descend to 0, rise to 3, and descend to 1 via full sweeps). These excursions show that all pure triples can be realized in this central-hub graph, not that all can be included once with all other triple labels.

## 5. Balanced pair excursions and permutation-block obstruction (proved)

At the same central state, for distinct nonzero a,b let E be the other nonzero symbols. Emit

    perm(E) 0 W 0 perm(E),

where W is any of abba, baab, abab, baba. Before W, x_a=x_b=2 and all E have deficit 1; afterwards x_a=x_b=0 and all E still have deficit 1. Each displayed W keeps a,b within one unit of each other and of all E. The excursion is legal for every 1/2 tournament, length 2k, two copies of each letter, and returns to center.

The three choices abba, baab, abab respectively cover abb/bba, baa/aab, and aba/bab. They cover all six non-pure repeated triples on this pair. Taking three such full excursions for each nonzero unordered pair would already cost 3k(k-1)(k-2) letters, asymptotic to 3k^3, larger than the final k^3 word. Thus they must share reset work in any successful construction based on these gadgets.

A global permutation of the k letters can always be emitted from center and returns to center: each deficit stays in {0,1,2}, and differences between nonzero deficits have magnitude at most one. Any repeated non-pure triple can appear across two such blocks: e.g. ...u a | a v... gives uaa,aav; ...a b | a b... gives aba,bab. But each permutation block supports only two boundary-crossing triples, so k^2 blocks give at most 2k^2 repeated triples, fewer than the required 3k(k-1)+k for k>=3. Pure-triple excursions above have only a constant number of sweep boundaries each, so replacing O(k) permutation blocks by such excursions adds only O(k) repeat coverage. A general decomposition needs local repeated-window gadgets with shared resets, not just permutation blocks.

## 6. Near-ordered core: proposed contractor, partially proved ingredients

Suppose there is one special block of r letters, all other letters forming an ordered chain, with all cross-block relations d=0/3. Collapse the core to one representative in a macro token cycle. If a macro inventory has no tokens at the representative or its next external letter, the representative and both neighboring external counts agree (cyclic interpretation at the boundary). Then all core letter counts are forced equal as well by their cross-block order inequalities. In particular, pinned external-only triple labels avoiding these slots have unique full lifted inventories, not merely a unique macro inventory.

For an external context a,b sufficiently distant from the core and its adjacent slots, the four canonical z values a,b,a+1,b+1 are also outside the core frontier. At those vertices the pinned incoming/outgoing arcs and their prescribed degree imbalances match the fully ordered case. A core-involving arc cannot hit such a vertex: starting there, its core count cannot increase without an available gap to the preceding external block, and reversing a core move requires a gap to the following external block. For a full future-context triple, also exclude context symbols whose own first two moves would create such a gap.

This suggests extending Sections 2 and 3 to all contexts sufficiently far from the core. At the four local vertices, the two fixed incoming/outgoing deficits would exhaust the ordinary optional labels; generic distant z would have no noncanonical incidence. One could then contract long forced paths between a frontier consisting of core-touching or core-near triples, plus the O(k) close-pair contexts.

**Caveat:** the exact handling of the representative's cyclic boundary, the possible extra states for near-core external labels, and the full frontier theorem have not been formalized or checked across all near-ordered metrics. The local uniqueness argument for an interior core with both neighboring external counts equal is proved; the proposed global contractor and complexity estimates should be independently proved before using them as sound pruning. Unlike the fully ordered obstruction, generic register orbits eventually reach the special block as f^3 increments globally, so the obstruction does not rule out these near-ordered boxes.

### Explicit safe-frontier version (proved under the single ordered-block metric hypothesis)

The caveat above can be narrowed by an explicit exclusion set. Assume the alphabet is partitioned into linearly ordered blocks, exactly one of which is a special block C, with all other blocks singleton and reference 0 a singleton. Every cross-block distance from an earlier to a later block is 0. Put a fixed representative at macro position h of C and number the macro cycle of length m. Let

    S = {macro positions} minus {h-2,h-1,h,h+1,h+2}  (mod m).

The construction below is vacuous if S is small. Allowing larger excluded sets only weakens the theorem.

**Core equality lemma.** A physical state whose macro inventory has y_h=y_{h+1}=0 has all core counts equal to its representative. For an interior core, this follows from c_(h-1)=c_h=c_(h+1) and the cross-block inequalities. If C is the last block, regard the following reference count as c_0-3; the lower bound c_j>=c_0-3 for every nonzero j follows from d_0j=0,d_j0=3, and the same sandwich argument applies. (C cannot be the first block, since reference 0 was assumed singleton.) Thus an inventory with support avoiding h,h+1 determines a unique full physical deficit state whenever the macro state is specified.

An external-only word with no chronological macro successor pair is pinned in the macro inventory; if its support avoids h,h+1, the core equality lemma makes it pinned in the original metric as well. The macro canonical vertex [a,b,z] with support avoiding h,h+1 therefore specifies a unique physical vertex, even in the full lifted graph.

Fix a,b in S, distinct and nonadjacent on the macro cycle. Consider demand vertices [a,b,a], [a,b,b], [a,b,a+1], [a,b,b+1]. They are all uniquely determined by the core equality lemma. No incoming arc at any of these vertices has its first symbol in C: reversing a nonrepresentative core move would put that symbol one below the following external count, while reversing the representative move would require a token at h+1; both contradict the local equality/zero gap. No outgoing arc at these vertices has its third symbol in C: neither a nor b moves a token into position h, nor changes the preceding external count (a,b != h-1), so a core increment is impossible after emitting a,b. These facts apply equally to any vertex [a,b,z] with z in S.

At [a,b,a] and [a,b,b], the outgoing canonical word is pinned in the full metric. Any incoming label must therefore be a noncore exceptional label: if it had no chronological macro successor pair it would require canonical macro inventory and, to arrive at residual z=a or b, its first symbol would have to be z-1, which does create a successor pair. Only the two exceptional incoming labels (a-1,a,b) and (b-1,a,b) exist among noncore labels at this context. Since the two demand vertices each require one incoming, both labels must be used there, and neither can enter any other vertex of context (a,b), even a near-core alternative state.

At [a,b,a+1] and [a,b,b+1], the incoming canonical word (a,a,b) or (b,a,b) is pinned in the full metric. Any outgoing noncore pinned label would require its third symbol to equal the residual z, which itself makes a successor pair. Thus each vertex demands a noncore exceptional outgoing label; the only two are (a,b,a+1),(a,b,b+1). Both must be used there and nowhere else at this context.

Finally if z is in S and outside {a,b,a+1,b+1}, the vertex [a,b,z] cannot have an incoming or outgoing core label, and the previous counts exhaust all its exceptional noncore labels. Its outgoing canonical label (a,b,z) is pinned in the full metric, as is its incoming canonical label (z-1,a,b): the support avoids h,h+1 since z is in S. Both arcs are forced and are its only selected incident arcs.

**Safe contractor theorem.** Every [a,b,z] with a,b,z in S, a,b distinct/nonadjacent, and z outside {a,b,a+1,b+1}, has exactly one mandatory incoming and one mandatory outgoing arc and cannot be incident to any other selected arc. Such internal vertices can be contracted into forced paths. This gives at least m^3-O(m^2) contractible vertices when the macro cycle grows with one fixed core. Connectivity through the remaining frontier must still be enforced, and any forced cycle with no remaining frontier is fatal unless it is the whole graph.

**Stronger local arc fixing.** For a,b in S as above, suppose also a+1 in S and b!=a+2. Then the swapped routing of (a,b,a+1) to z=b+1 would land at [b,a+1,b+1] with valid unique physical state by core equality. Its context is nonadjacent and belongs to S. But its residual z=b+1 is outside the only permitted two exceptional incoming positions {b,a+1} proved above, so the swap is impossible. Hence both ordinary exceptional outgoing labels use their canonical arcs as in the fully ordered theorem.

In particular the main earlier uncertainty is resolved for this precisely stated single-core metric class. Other near-ordered metrics (several special blocks, or nonzero cross-block distances) are not asserted to satisfy these safe-frontier hypotheses.

The safe sets can be sharpened directly in the proof: for the context use F={all positions} minus {h-1,h,h+1}; for the generic residual coordinate use Z={all positions} minus {h,h+1,h+2}. The demand vertices have support avoiding h,h+1 automatically for a,b in F. The generic predecessor's support avoids h,h+1 automatically for z in Z. None of the other arguments used the larger exclusions. Thus the contractor holds when a,b in F, z in Z with the same nonadjacency/outside-four conditions. The stronger local fixing additionally requires a+1 in F. This may improve practical coverage at smaller m.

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

## 7. Every fixed single-core metric eventually fails (proved)

This is an asymptotic obstruction, not a negative result for a specific small k. Assume the single-core ordered-block hypothesis from Section 6, with r physical core letters, k total physical letters, and reference 0 singleton. Then a discrepancy-3 order-three de Bruijn word is impossible whenever

    k > 6 r^2 + 36 r + 75.

The constants are loose; the important conclusion is that a fixed-size core cannot solve arbitrary alphabet sizes. Indeed a successful metric in this class needs r=Omega(sqrt(k)).

### Virtual ordered cycle on all k slots

At each prefix, sort the counts of the r core letters in nonincreasing order, placing them in r consecutive virtual slots. The rest of the ordered singleton slots are unchanged. The resulting virtual count vector is nonincreasing in the full block order, and its largest and smallest entries differ by at most 3. This is because cross-block distances are 0 in the ordered direction and every physical count difference has absolute value <=3. Hence the sorted virtual vector lies in a fully ordered three-token box on k slots.

A physical action on an external letter increments its corresponding virtual coordinate. A core action increases an integer count v to v+1; after re-sorting, exactly the first slot formerly equal to v increases by one, with all other sorted coordinates unchanged. Thus each physical action emits one virtual letter, moving one virtual token one step around the virtual k-cycle. No particular fixed correspondence between core letters and virtual slots is needed. When a full physical cyclic de Bruijn word is completed, every physical count increased by k^2, so the virtual sequence also repeats cyclically.

### Many generic virtual register orbits must be visited

Let D=r+4. Use cyclic distance dist_k between virtual positions (the smaller of the two residues around the cycle). Call a register orbit generic if every triple in the orbit has pairwise cyclic distances at least D. Every triple with all three pairwise distances at least D+1 belongs to a generic orbit: f and f^2 change relative positions by at most one, while f^3 adds one to every position. For each pair of positions in a triple, at most k^2(2D+1) triples have distance <=D, by choosing one position, then a nearby position, then the third. Therefore at least

    k^3 - 3(2D+1) k^2

triples qualify. Each register orbit has length at most 3k since f^(3k) is identity, so the number of distinct generic orbits is at least

    k^2/3 - (2D+1) k.

Assume k>3r. In every generic orbit one can choose a global shift f^(3j) for which all three labels are external: each coordinate excludes only r shifts, so at most 3r shifts are forbidden. The corresponding physical all-external triple must occur in any de Bruijn word. At that occurrence the virtual triple is identical, since sorting changes only core letters. Thus every generic orbit is visited by the virtual sequence.

### Each generic orbit requires a rare departure label

Take a consecutive occurrence of a virtual triple (a,b,c) in a generic orbit, followed by virtual letter d. Because all its pairwise distances are >=D, this triple has no chronological successor pair; its inventory is exactly {a,b,c} and each of its three moves uses a different token. Consequently d lies in {a+1,b+1,c+1}. The first possibility is the canonical successor f(a,b,c). To leave the orbit, the next triple (b,c,d) must have d=b+1 or d=c+1.

We show that its corresponding physical label is rare. First suppose b,c,d are virtual external positions and thus identical to physical external labels. Their cyclic successor pair (b,d) or (c,d) is also a successor pair in the macro cycle after collapsing the r core slots to one representative. Let h denote that representative's macro position. If b and c are both in macro F=all positions minus {h-1,h,h+1}, they are nonadjacent and distinct (collapsing r-1 slots decreases cyclic distance by at most r-1). At the vertex before b the virtual token inventory is {a+1,b,c}. The projected macro inventory is {z,b,c}, with z outside {b,c,b+1,c+1}: if the residual a+1 is external in the macro projection, its distance to b,c was at least D-1=r+3 and remains at least four after collapse. If the residual is in the virtual core gap interval (core slots plus the next external slot), its macro projection is one token at h or h+1; these are outside the four positions because b,c are in F. The projection assertion follows simply by summing the virtual core gaps from the preceding external to the following external; the actual representative splits that sum across macro gaps h,h+1. This holds also for a last-block core using c_0-3 as the following cyclic count.

The physical label (b,c,d) is then one of the two ordinary exceptional outgoing labels at context (b,c). Section 6's demand-vertex lemma forces both of these labels to be used only at residual positions b+1,c+1, exhausting both labels globally at that context, even when other core-state variants exist. The current residual z is neither. This is impossible. Thus an all-external departure label must have b or c among the two external macro neighbors of the core, positions h-1,h+1. There are at most 4k choices of the ordered pair b,c of that type and at most two choices for d, so at most 8k such physical labels.

Now suppose the departure label contains a core symbol. The virtual successor pair is either (b,d) or (c,d). If both coordinates in that successor pair are external, they form one of at most k prescribed ordered external successor pairs, and the remaining symbol must be one of r core letters. This gives at most 2rk labels. Otherwise at least one of the pair lies in the core; both virtual positions then belong to the core and its two neighboring external positions. The corresponding physical ordered pair has at most (r+2)^2 possibilities (irrespective of dynamic sorting); the remaining physical letter has at most k possibilities. This gives at most 2(r+2)^2 k further labels.

Thus every departure from a generic register orbit uses a physical label in a set of size at most

    C_r k,  C_r = 8 + 2r + 2(r+2)^2.

Every visited generic orbit must have a departure in the cyclic virtual sequence, since a physical pure triple on an external symbol maps to an identical virtual pure triple, not in a generic orbit. Distinct orbits have distinct departure occurrences (each previous virtual triple belongs to only one orbit), and the subsequent physical triple labels of all such occurrences are distinct by the de Bruijn property. Therefore the number of generic orbits cannot exceed C_r k.

Combining the lower and upper estimates,

    k^2/3 - (2D+1)k <= C_r k,
    k <= 3(C_r+2D+1) = 6r^2+36r+75.

This proves the claimed obstruction; if k exceeds that bound it also exceeds 3r as assumed.

### Implication for the construction search

The single-core contraction remains useful for fixed k, but simply inserting more and more isolated ordered letters while retaining a bounded flexible core is not a viable proof of H4 for arbitrary k. A construction must let the flexible core grow, use increasingly many separated exceptional blocks, or use a directed metric not of the ordered-block form. This obstruction uses only exact token counting and label uniqueness, not solver infeasibility.

### Several flexible blocks (same argument)

The proof extends to an ordered-block metric with reference 0 singleton and q non-singleton flexible blocks of sizes r_1,...,r_q, total R=sum r_i. Every pair of letters in different blocks has the corresponding ordered distance 0/3. Directly adjacent flexible blocks may be merged into one larger block (the hypotheses still hold), so assume each flexible block has a neighboring external singleton on either side in the macro cycle. Sort counts independently within each block.

Apply the demand-vertex lemma at external contexts that avoid every block representative and its two macro neighbors. All four demand vertices have zero macro gaps at every flexible block and its following singleton, so the equality lemma applies simultaneously, and no core action can touch them. Consequently the same exceptional-label exhaustion holds. A generic virtual orbit with distances >=D=R+4 has distinct external realizations after some global shift if k>3R. Collapsing all blocks removes at most R slots, still keeping generic positions nonadjacent. Any residual token in one block's virtual gap interval projects to that block's representative or following singleton; neither lies in the four demand positions for safe contexts.

The rare-label counts become:
* all-external departure with unsafe context: <=8qk;
* external successor pair and one flexible-block letter: <=2Rk;
* successor pair touching a flexible block: <=2k sum_i (r_i+2)^2 (for each relevant block, its virtual slots and adjacent external positions bound the physical ordered-pair choices).

The last bound uses that the blocks are separated by at least one external singleton; any successor pair touching a block is contained in that block plus its two neighbors, even if a neighboring external is shared by two blocks. Overcounting does no harm.

Thus the necessary inequality is

    k <= 3(8q + 4R + 9 + 2 sum_i (r_i+2)^2).

This is also automatic if k<=3R, so there is no additional size assumption in the displayed necessary inequality. If all flexible block sizes are bounded by a constant r_max, the right-hand side is O(R+1), since q<=R/2 and sum_i(r_i+2)^2=O(r_max R). Hence a successful metric in this ordered-block class with bounded block sizes requires a linear number of letters in flexible blocks as k grows. Sparse bounded local irregularities cannot suffice.

### General directed metrics: the block hypothesis is automatic

For any complementary directed metric in the discrepancy-3 problem, define the strict relation a<b iff a!=b and d_ab=0. Complementarity gives asymmetry and the triangle inequality gives transitivity (the nonnegative d_ac must be zero if d_ab=d_bc=0). Thus this is a strict partial order. Incomparability consists exactly of the pairs with distances 1/2.

Take connected components of the undirected incomparability graph. Two different components are comparable pairwise. A vertex outside a component must lie on the same side of both endpoints of each incomparability edge inside it: opposite sides would imply their comparability by transitivity. By connectedness it lies on the same side of every vertex of the component. Applying this from either component shows uniform orientation of every cross-component pair. Thus the components themselves are linearly ordered, and every directed metric has the ordered-block form. Reference 0 is a singleton because d_0a=0 for every a!=0.

Adjacent flexible components need not be merged in the preceding proof. If macro gaps y_h=y_(h+1)=0, a flexible block is sandwiched between its neighboring representatives regardless of whether those neighboring blocks are flexible; both neighboring representatives' counts equal its own. Thus all its physical counts equal the representative. At a safe external context avoiding every flexible representative and both its neighbors, the four demand vertices have zero gaps for every flexible block and satisfy this simultaneous equality. The impossibility of incident core labels follows by the same preceding/following representative inequalities. In a generic projection, a residual virtual token in the gap interval spanning any flexible block projects to its representative or following macro position; if two intervals touch at a boundary this assertion remains true for either block. Both positions are excluded from the four demand slots for safe contexts.

Moreover D can be chosen to be the constant 3, without depending on R. A generic orbit then has pair distances >=3, and after moving a first token the residual a+1 differs from both b,c and both of their immediate virtual successors. If b,c are safe external positions, their macro successors are exactly their physical external successors (neither b nor c precedes a flexible block). Two distinct nonadjacent external positions cannot become adjacent on the macro cycle: if a flexible block lies between them its representative remains between them. If the residual projects from an external gap unaffected by any flexible block, its macro slot is that same external symbol. Otherwise it lies in an interval spanning a flexible block and projects to its representative or following macro position, outside all four demand positions. The rest of the departure argument is unchanged. The generic-orbit lower bound now uses D=3 and is k^2/3-7k.

To count successor pairs touching flexible blocks, the number of possible ordered physical pairs is at most sum_i r_i^2 for successor slots inside a block, plus sum of products of the sizes of consecutive *distinct* blocks whenever at least one is flexible. A flexible-singleton boundary contributes r_i; each flexible block has at most two such boundaries, giving at most 2R. For flexible-flexible boundaries, summing r_i r_j <= (r_i^2+r_j^2)/2 over boundaries gives at most sum_i r_i^2 (each block has degree at most two on the cycle). Total physical pairs <=2 sum_i r_i^2+2R. The earlier other departure counts (8qk and 2Rk) remain valid. Therefore, for ANY complementary directed metric of an optimal order-three cyclic de Bruijn word, a necessary condition on its incomparability components is

    k <= 3(8q + 6R + 4 sum_i r_i^2 + 7),

where q is the number of non-singleton incomparability components, r_i their sizes, and R=sum_i r_i. (If k<=3R, the same inequality is automatic; otherwise all generic orbits have an external global shift as before.) Constants are not optimized.

A simple consequence in terms of the number s of intermediate-distance unordered pairs (d_ab,d_ba)=(1,2) or (2,1): each nontrivial component of r_i vertices has at least r_i-1 incomparability edges. Thus q<=s, R<=2s, and sum_i r_i^2 <=(s+1)^2. For the last inequality, put s_i>=1 equal to the number of edges in component i and use r_i<=s_i+1; repeatedly merging positive s_i,s_j increases (s_i+1)^2+(s_j+1)^2 to (s_i+s_j+1)^2. Substitution gives

    k <= 12s^2 + 84s + 33.

(In the case s=0 the bound is immediate from the displayed general inequality.) Thus every such metric must have at least Omega(sqrt(k)) intermediate-distance pairs. This is a universal obstruction to sparse perturbations of the totally ordered metric, not a claim that optimal words fail to exist.

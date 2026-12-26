# Independent audit of the rich maximal-head and short-period extensions

The broad rich chart and short-period prototype arguments appear sound as stated, including their limitations. The important omitted overlap with old v contacts is deliberate and necessary: the old P-chart/backbone can be constructed without its old x/y/w/v attachments.

## Maximal-head uniqueness needs much less than richness

For the original local x/y/w triple, it is sufficient that x=(a,T) contains every letter in B={0,...,a}, and a occurs at least twice. Duplicating a in x guarantees full B support remains in y and w after their head edits. The forbidden-letter proofs for h<a use existence of h+1. For the potentially delicate y cut h=a, q=2: every original a-1 must lie in the prefix because its unshifted translation would be missing a+1; but its shifted translation is A, duplicating the sole target marker. For w cut h=a, its original head a+1 lies in the prefix and is forbidden. Thus even if only one a remains in the tail, those alternative cuts cannot occur. No 8K lower bound on all counts is needed for orbit uniqueness. The safe local segment proof also depends only on the shifted marker and nonconstant words; full support and a duplicated a ensure those conditions. Thus the local x/y gadget plus uniform w attachment covers a broader sparse class **locally**, but w need not connect to free.

Tiny exact controls tested canonical local families for (K,N)=(6,10),(7,7),(8,6), counts 510,540,240, without a single x/y/w cross-orbit collision. This is only supplementary to the symbolic forbidden-head argument.

## A concrete infinite sparse obstruction to the current uniform-w bridge

Fix K>=6, a=K-5. Let x=(a,0,T), where T uses every symbol in {1,...,a} at least once and can have arbitrary length. Then w=(a+1,0,T) has sole a+1 at position 0, sole 0 at position 1, and misses the three consecutive symbols A=a+2,C=a+3,D=a+4. Its only possible one-coordinate edit to a free word would insert C (the middle missing symbol), since either alternative leaves two consecutive missing symbols. But then A and D remain missing, requiring the ordered witnesses a+1 before C and C before 0. The only a+1 and 0 are adjacent, so no such one-coordinate edit exists. Their loss would also violate the witnesses. Every one-edit neighbor of every F phase can be pulled back to an edit of w, and freeness is invariant; hence this entire uniform-w orbit is isolated from the free graph. This works for arbitrarily large N, not just small cases.

Finite probes of all full-support maximal-head x with duplicate a counted w-isolation in 1/510 local cases for K6,N10; 31/540 for K7,N7; and 46/240 for K8,N6. The displayed infinite family alone is sufficient to show that the rich bridge cannot simply be weakened to full support.

## Fixed padding does not supply exact coverage

Padding a sparse word with a fixed rich prefix changes N and its F orbit. Replacing surplus occurrences to meet richness at the same N also changes its orbit. Without an explicit safe connection or a contraction/lifting theorem for the entire successor permutation, neither operation establishes that the original orbit belongs to the connected terminal subsystem.

A useful *classification* reduction is to separate ordinary symbols with fewer than 8K occurrences: all such rare symbols together occupy at most (8K-1)(K-4) positions. The remaining frequent symbols form an effective smaller alphabet, with a bounded number of exceptional decorations. A new gadget may exploit this separation, but existing richness charts have missing-symbol and color constraints tied to the actual alphabet K, so naive renaming or padding is unsound.

## Rich chart and bridge disjointness audit

- h in B in the broad chart sends all occurrences of h to either head marker or A; total >=4K beats combined target capacity 3K+1.
- h=A duplicates the head marker. h=C or D sends four earlier zeros to D or C respectively, exceeding the target capacities 2 and 3.
- Broad chart vs old P chart: a cut beyond P duplicates its head symbol; a cut within P requires translated B1=B to supply every abundant ordinary letter, forcing translation -1. The only possible cut then is A, and the rare multiplicities are (A,C,D)=(0,2,0), i.e. the W stage only, not the edited bridge stages.
- Broad chart vs old backbone: at most one abundant symbol if cut before the giant run; two if inside, both translated to head/A outside B. Either contradicts |B|>=2 abundant ordinary symbols.
- Bridge W1..W4 versus rich v/v'/u: bridge C is late with exactly one zero afterward, whereas rich C was inserted into the sixth zero occurrence, leaving many zeros after it. Chart uniqueness gives disjoint orbits even when rare multiplicities match.
- Portal interiors C=1,D=1,A>=2 are disjoint from original u and bridge compensation stages (A=1), and from active regions C>=2; color depends on A multiplicity alone. Active ranges for A are disjoint across residues; swaps never violate four guard zeros or minimum ordinary counts.
- Short-period recurrence checked directly from marked segment advancement c and 1. The prototype safety extension is monotone in added actual column counts: interval lower bounds persist; singleton upper bound follows since additional letters can add at most N-r occurrences, and other upper interval bounds follow by complements. The linear consistency obstruction for marker b=a+2 is not an obstruction to other markers or multi-orbit gadgets.

Files agent_audit_rich_sparse.py and agent-rich-sparse-audit.log provide small independent numerical controls, including random chart words at extremal allowed rare counts. No full coverage or general sparse reduction is claimed.

## Infinite exact short-period prototype solutions

The seven successful finite arithmetic cases have a common explicit formula. Let c=r^(-1) mod K and b=a-c-1 mod K, and assume b lies outside B. Set

    Zx = ones + e_a - e_(a+1)
    Zy = ones + e_(a+1) - e_(a+1-c).

The marker identity b+1=a-c makes both transfer equations hold by direct coordinate cancellation. In F(X), shifted a+1 occurs, and the surplus letter a is absent. In each prototype Y phase after the first but before the last, the last original progression symbol a+1-c (using rc=1) remains, providing the actual count needed at Zy’s deficit. In the final Y phase, that symbol is shifted away, but its predecessor b+1=a-c (the shifted first marker) and successor a+2-c (the shifted last progression symbol) are both present. Every cyclic interval of length >=2 containing the deficit contains at least one of these neighbors, so the interval lower bounds persist. Singleton upper bounds hold: the surplus letter a+1 is absent throughout Y phases; the other prototype letters are distinct (see below) and r>=2. Complementation gives upper bounds.

More concretely b outside B iff c=K-d with d in {2,3,4,5}. The progression from a=K-5 consists of repeated decrements by d. Any wrap before the r-th step would land in {K-d,...,K-1}; for d<=4 all those symbols are outside B, while for d=5 the only in-B landing is a itself, impossible before r because c is a unit and r<K. Thus no early wrap; rd=K-1 because rd≡-1 mod K and rd<=a+d<=K. This further forces d>=4, since the last unwrapped position a-(r-1)d=d-4 lies in B. Conversely for d=4 or5, K≡1 mod d and r=(K-1)/d>=2 give an admissible progression, and b=K+d-6 is outside B. The two infinite families are:

- d=4, K≡1 mod4, r=(K-1)/4, b=K-2.
- d=5, K≡1 mod5, r=(K-1)/5, b=K-1.

In these progressions successive original symbols are spaced by d, so shifted and unshifted copies cannot coincide, since d>=4; the shifted marker b+1 lies outside the unshifted progression and its shifted copy. Hence prototype counts are at most one and singleton safety as above. This explains all seven positive arithmetic controls through K24. No necessity claim for other marker choices or prototype solutions is made, although the finite controls found no others. Full y-orbit disjointness and external contacts for each paired component are still needed.

The exact independent solver in agent_audit_short_pairs.py reproduces all seven earlier positive triples, with one solution per triple.

## Full-period and pairwise-disjoint y markers for each fixed short repetition class

Let r>1, p=N/r, gcd(r,K)=1. Work with cyclic twisted-difference words (sum -1 mod K). An original X is p-periodic, and replacing a fixed head a by fixed marker b changes its cyclic difference word by the same nonzero perturbation vector δ, supported on adjacent indices {0,1}.

Suppose two marked Y words coincide after a cyclic rotation q. Their original p-periodic X words, with the corresponding rotation, differ in at most four positions, since each differs from its Y only on two adjacent positions. If two p-periodic words of total sum -1 differ in just one residue class modulo p, their total sums differ by r times one nonzero residue, impossible because r is a unit mod K. Thus any nonzero mismatch has at least 2r positions. For r>=3 this exceeds four, forcing original words equal after rotation. For r=2 a nonzero mismatch would have exactly four positions {0,1,q,q+1} (disjoint adjacent pairs) invariant under shift p=N/2. For p>=2, the images p,p+1 of 0,1 must belong to the other pair, forcing q=p. But the periodic original difference then has opposite values -δ and +δ at paired positions, which would require 2δ=0. This is impossible because K is odd (r=2 a unit) and δ nonzero. If p=1, original difference is constant and determined by r being a unit; all X of this class are the same orbit.

Consequently marked-word coincidence implies original-orbit coincidence. Also if the *same* marked Y had a nonzero rotational period q, the same argument gives equality of original words after q and hence δ=rot_q δ. A vector supported on two adjacent positions cannot have nonzero rotational period when N>2; when N=2 such a period would require 2δ=0, again impossible for odd K. Therefore each Y has full twisted-difference period N, i.e. F period KN, and distinct original short orbits in a fixed repetition class produce disjoint Y orbits. They also cannot collide with any short X (their periods differ). This proves the internal pairwise disjointness for each fixed r and marker, while retaining the limitations for different r classes, collisions with existing full-period gadgets, and external connectivity.

## Uniform contacts and cross-class disjointness for the explicit short families

At each y_q marked phase, its incoming buffer is R^(q-1) Zy, with surplus a+q and deficit a-c+q. Its old head b+q equals a-c-1+q. Replacing that head by a-1+q yields exactly the uniform buffer. Thus the full-period word w=(a-1, original tail x) is a common uniform contact. The one-head perturbation is now δ_w=-1 rather than δ_y=b-a (3 or4). The preceding fixed-r proof still works for w; y/w cross collisions could only occur when originals match after rotation and their perturbations match, or for r=2 when the perturbations are negatives at shift p. Both are impossible since δ_y is 3 or4, not ±1 modulo K>=9. Therefore all x/y/w triples within each repetition class are disjoint. The paired component count is g=gcd(K,c+1); choose one y_q contact for every q modulo g to merge all components to their common w orbit. This does not connect w to free: w itself is B-supported, so it is isolated from the free graph.

If both explicit repetition classes occur at the same alphabet K and length N, write K-1=20t and N=20tm. Then their primitive cyclic-difference periods are p4=4m and p5=5m. Compare originals separately for each residue modulo m. One period gives an array of length4 and the other an array of length5. By CRT every pair of array positions occurs once in every 20-coordinate comparison block for that residue, repeated t times. If the 4-array is nonconstant its largest symbol multiplicity is at most3, yielding at most15 matching pairs and at least5 mismatches. If it is constant, unequal arrays have at least4 mismatches, all from any discrepant entry of the 5-array. Originals cannot coincide, since their primitive periods differ. Hence for t>=2 their distance is at least8, impossible for equality of marked words that perturb only two positions each. For t=1, distance<=4 requires exactly one discrepant 5-array entry against a constant 4-array, producing four positions spaced 5m. A union of two adjacent pairs cannot contain those four positions. Thus the two explicit short classes are disjoint even after either head marking, all positive short prototype families may be combined locally, and every such pair attaches to a common uniform w. Collisions with other full-period gadgets and eventual connectivity remain unresolved.

The uniform w contact is safe: it contains a-1 at head and last block first letter a+1-c=d-4. Their positive difference K-d-2 is at least3 and at most K-3 (r>=2,d=4/5), so the two symbols are not cyclically consecutive. Every phase of a constant word contains only one or two cyclically consecutive symbols. Hence w has no constant F phase and the uniform reservoir singleton upper bound holds.

The original short representatives in these two positive classes are additionally rigid. Each first-block letter h must have all h,h-d,...,h-(r-1)d in B; a wrap would leave B (or return a before r when d=5), hence h>=d(r-1) and h<=a=dr-4. For d=4 this forces h=a everywhere: a single rigid block word a^p (a-4)^p ... 0^p. For d=5 each first-block letter is one of a-1,a, giving an arbitrary binary first block and its translated repeats.

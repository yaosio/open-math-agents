# BWT/rank-phase route for the difference lift

Source: Fici and Gabory, *Generalized De Bruijn Words, Invertible Necklaces, and the Burrows–Wheeler Transform*, MFCS 2025, DOI 10.4230/LIPIcs.MFCS.2025.48, https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.48/LIPIcs.MFCS.2025.48.html (especially Lemma 8, Theorem 9, Lemma 18). The deductions below are our own. No all-k queue solution is claimed.

## 1. What the BWT characterization gives (and does not)

At length k^2, an alphabet-permutation-power BWT is exactly the characterization of an ordinary order-two de Bruijn necklace. Therefore applying this condition directly to the integrated word W is impossible: W must contain a pure triple aaa (because D(W) contains difference pair (0,0)), and hence repeats the bigram aa. Applying it to D is valid but gives no additional restriction beyond the existing difference condition.

Concretely the inverse standard permutation of the BWT labels a Hamiltonian cycle on pair states (a,b), with transition

    f(a,b)=(b,pi_b(a)),

where each pi_b is an arbitrary permutation of the alphabet. The single-cycle condition is exactly the requirement that D is order-two de Bruijn. Neither balanced integration nor the queue restriction follows. For k=3, e.g. D=001021122 has all nine difference pairs exactly once, so its BWT is a permutation power. Its integral W=000110121 has physical counts (4,4,1), not balanced.

The invertible-necklace part of the paper is not directly applicable to D or W at prime alphabet p and length p^2 either: both are balanced in the desired construction, so each has weight 0 mod p. The BWT matrix rows are rotations with weight 0, and the all-ones vector is a nonzero kernel vector over F_p. This also follows from the paper's invertibility trace condition (Lemma 18). Its enumeration theorem relates generalized words to shorter invertible necklaces, but not to a queue-constrained inverse-BWT image.

## 2. Exact rank condition for the integrated word

The temporal inverse standard permutation of W itself (not inverse BWT of D) can encode the queue directly. Assign occurrence rank r of physical letter a the stream item index rk+a (with an appropriate cyclic rank offset at the initial cut). Let T_(a,r) be that occurrence's emission time, extended bi-infinitely by period k^2; each letter has k occurrences per period. The queue condition is exactly that if j-i>=k then item i must be emitted before item j. For item indices rk+a and sk+b, the premise holds iff s>=r+2 or s=r+1 with b>=a. By monotonicity within each letter's occurrences, this reduces to

    T_(b,r+1) > max_{a<=b} T_(a,r)
    min_b T_(b,r+2) > max_a T_(a,r)

for every r (and every b in the first inequality). These are O(k^2) rank inequalities for one period. Necessity is the queue lookahead bound. Conversely if these inequalities hold, no emitted item can be k or more positions ahead of the least un-emitted item, so it is a legal queue action; the frontier/mask evolves exactly as in the binary automaton. They encode compatibility but do not construct a cycle.

## 3. Phase array reformulation

Let Phi(a,b) be W's physical phase at the unique occurrence of difference pair (a,b). Then in the Hamiltonian BWT cycle, phase must satisfy

    Phi(b,pi_b(a)) = Phi(a,b)+a mod k.

Consequently a necessary and sufficient condition for local row permutations pi_b to exist is the multiset condition for each b:

    {Phi(b,c): all c} = {Phi(a,b)+a: all a}.

Equivalently, use arcs indexed by all difference pairs (a,b) from augmented vertex (a,Phi(a,b)) to (b,Phi(a,b)+a). The multiset condition is precisely degree balance. If this augmented graph is connected after removing isolated vertices, its Euler tour gives an order-two difference word D and an integrated W consistent with Phi. W is balanced iff each phase occurs k times in the full Phi array. This separates balance, phase-compatible connectivity and queue rank constraints.

### Obstructions to natural symmetric phase designs

* Row 0 of Phi cannot be injective: at pair (0,0) the successor is (0,c) with c!=0 (otherwise the Hamiltonian cycle is fixed there), and the phase stays the same. Thus Latin-square phase arrays are impossible.
* For prime p, a globally balanced homogeneous phase array Phi(da,db)=d Phi(a,b) for all nonzero d cannot work. If Phi(0,1)!=0, row 0 is injective, just ruled out. Otherwise row 0 consists entirely of zeros (also Phi(0,0)=0 under homogeneity or choose phase origin). It exhausts the p available zeros in the balanced phase array. But for any b!=0, the incoming arc with a=0 has phase 0 and increments by 0, forcing a zero in row b by the multiset balance condition, impossible.
* A uniform affine recurrence f(a,b)=(b,lambda a+mu b+nu) over F_p cannot itself be a Hamiltonian cycle of order p^2 for odd p. Its permutation is an affine map on F_p^2, represented by a 3x3 matrix over F_p with last row (0,0,1). If it had order p^2, it would be unipotent (its minimal polynomial divides X^(p^2)-1=(X-1)^(p^2)), so (A-I)^3=0. For p>=3, A^p=I+(A-I)^p=I, contradiction. More general nonlinear row permutations remain possible.

## 4. Positive construction for a relaxed phase problem on some primes

The phase-array approach does give a constructive balanced W whose differences are order-two de Bruijn, omitting the queue requirement, for primes p>=11 with p congruent to 2 mod 3 and 2 a primitive root. This is not a discrepancy proof. It explains some of the balancing freedom beyond symmetric BWT cycles.

Partition difference-pair states by the permutation f_3(a,b)=(b,-a-b) over F_p. Apart from (0,0), its orbits are all three-cycles (since p!=3). Each orbit represents a cyclic list of differences (a,b,c) with a+b+c=0 and can be integrated to a closed physical triangle with phases (x,x+a,x+a+b). Its augmented states are (a,x),(b,x+a),(c,x+a+b). Scaling by nonzero field elements acts on triangle cycles. When p=2 mod3 this action is free (a nontrivial scale stabilizing a triangle would rotate it and have order 3, impossible). There are (p+1)/3 scaling classes.

Define phase assignments by classes initially:
* Zero-difference class: triangles (0,b,-b), b!=0, use phases (b,b,2b). Across this class each nonzero phase occurs three times.
* Arithmetic-progression class: triangles (s,s,-2s), s!=0, use phases (0,s,2s). Across this class zero occurs p-1 times and each nonzero twice.
* Every other scaling class has nonzero differences (a,b,c). Choose its orientation with b/a!=-2 and then use phases (a,2a,2a+b), scaling the whole assignment across the class. Such orientation always exists: all three cyclic ratios being -2 would give (-2)^3=1, impossible for p>=11. Its phases are all nonzero, so each nonzero phase occurs three times per class.

Give fixed (0,0) loop phase 0. There are (p-5)/3 classes in the third category, so each nonzero phase occurs 3+2+(p-5)=p times and zero p times.

Now make three local phase shifts, preserving these counts. Choose A!=0. Change the zero-difference triangle b=A from (A,A,2A) to (0,0,A), a count change +2 zeros, -1 A, -1 2A. In the AP class, shift triangle s=A/3 and triangle s=2A/3 from (0,s,2s) to (s,2s,3s). This replaces their zeros by A and 2A, balancing the trade exactly. These two AP scales are distinct and neither equals A for p>=11.

For connectivity, define hub vertices (a,a) for all nonzero a. Every unmodified zero-difference triangle meets the hub at its difference b with phase b. Every AP triangle meets the hub at its first or second occurrence of s, including the two shifted ones. Every triangle in the third category meets its hub at (a,a). In particular, the scaling class of (a,2a,-3a) with phases (a,2a,4a) (a!=0) belongs to the third category (distinct from the AP and zero classes for p>=11), and can be oriented this way. It connects hub vertex (a,a) to (2a,2a); since 2 is primitive, all hubs lie in one connected component.

Finally, the modified zero-difference triangle has (0,0), connecting the fixed loop, and (A,0), connecting the unmodified AP triangle s=A. Thus all cycles of the augmented graph are connected and balanced. Euler splicing yields a W with phase counts p each and distinct difference pairs exactly once, constructively. No assertion is made that an Euler order of this phase graph satisfies the substantially stronger bounded-lookahead queue or compatible-contact requirement.

A simpler local phase trade (not needed in this construction): for primes with ord_p(-2) odd choose an orbit R of multiplication by -2, disjoint from -R. In the zero-difference triangles starting with phases (-b,-b,0), set x_b=0 for b in R, x_b=b for b in -R, x_b=-b otherwise. The phase multiset is unchanged: each positive R phase gets one singleton from R and -R, each other nonzero phase one doubled occurrence, and the zero count p-1 is unchanged. This creates a contact with fixed00 but does not by itself connect that component to the rest.

## 5. BWT bigram-defect constraint

Let N_xy count physical bigram xy in a balanced W with order-two de Bruijn difference word D. Every row and column of N sums to k (W balance). Every cyclic difference diagonal y-x=d also sums to k (D balance). Put E=N-J where J is the all-ones matrix. E is an integer array with all these three types of margins zero, and is nonzero because pure aaa duplicates aa.

A nonzero such trade needs at least three units of positive entries and three of negative entries. Row/column balance would force any trade with only two positive and two negative units to be a rectangle with plus opposite corners and minus the others (the minimal nontrivial bipartite circulation). But in a rectangle with distinct rows/columns, a plus-corner difference cannot equal either minus-corner difference (one shares its row, one its column). Thus difference-diagonal margins cannot cancel.

Three positive/three negative units are feasible at the level of these margins: choose distinct nonzero b,c and take plus cells (0,0),(b,b-c),(c,b), minus cells (0,b-c),(b,b),(c,0). Both difference multisets are {0,-c,b-c}, and row/column margins match. This is an algebraic trade, not a claim it realizes the difference order or queue. In BWT(W), each block of k rows sorted by a common first letter carries predecessor-letter multiplicities corresponding to one column of N; thus a single duplicated pair is not the right perturbation of the permutation-power BWT condition.

### All sufficiently large primes for the relaxed phase problem

The preceding relaxed construction extends to every prime p>5000 by replacing the ratio-1 hub cycle with a primitive-root hub and adding a constant number of bridge classes. This remains a statement about balanced integrated differences, not queue-compatible words.

When p=1 mod3, there are two special scaling classes of triangle cycles, with differences (a,omega a,omega^2 a) for either primitive cube root omega. Each class contains (p-1)/3 cycles because multiplication by omega rotates the triangle. Give this class phases

    (r_omega a, r_omega omega a, r_omega omega^2 a),
    r_omega = 1/(omega-1).

These integrate correctly and are consistent under rotation/scaling. All its vertices have ratio phase/difference equal to r_omega, and across the class each nonzero phase occurs exactly once. Every other nonzero triangle scaling class is free, of size p-1. If p=2 mod3 there are (p+1)/3 free classes and no special ones; if p=1 mod3 there are (p-1)/3 free classes and two special ones.

Keep the zero-difference and AP classes and the three local phase shifts from Section 4. Let g be a primitive root modulo p, and define r0=1/(g-1). A hub vertex of difference a is now (a,r0 a). Use the generic scaling class with differences (a,g a,-(g+1)a), starting phase r0 a; its next phase is g r0 a, so its vertices connect hubs a and g a. All three phases are nonzero (the third is g^2 a/(g-1)). Thus these class cycles connect every hub, since g generates F_p^*.

The zero-difference and AP classes still attach to ratio-1 vertices, and the special classes attach to their own ratios. For each r in {1}, plus the two r_omega values when p=1 mod3, use a generic bridge class with differences

    (a,t_r a,-(1+t_r)a), t_r=(r+1)(g-1),

starting phase r a. Its second vertex is ratio r0, since that phase is (r+1)a, and its first vertex is ratio r. All its phases are nonzero (the third phase is g(r+1)a). Scaling across the class connects every ratio-r vertex to the hub component. This uses only one class per required ratio.

Choose g so that all these hub/bridge classes are free and distinct from one another and from the zero-difference/AP/special classes. There are at most 47 forbidden g values, as follows: rotating a normalized nonzero-difference triple of ratio t changes it to psi(t)=-(t+1)/t or psi^2(t)=-1/(t+1). The primitive g cannot equal 0,1,-1 or a cube root, and only two further exclusions are needed to keep its class off the AP orbit {1,-2,-1/2}. For each of at most three bridge ratios r, exclude t_r=-1, the three AP ratios, and the two cube roots (at most six roots; t_r=0 already excluded by g!=1). Exclude equality t_r=g,psi(g),psi^2(g), yielding at most 1+2+2 additional roots of nonzero polynomials per r. Between different bridge ratios r,s the t_r,t_s are automatically distinct for p>7, since their coefficients r+1 differ; exclude t_r=psi(t_s),psi^2(t_s), at most four further roots per unordered pair. Denominators in these expressions are nonzero after the previous exclusions. Each polynomial is genuinely nonzero because the relevant affine t has nonzero slope and the fractional transformations have nonconstant inverse terms. The total is at most 2+3(6+5)+3*4=47. There are phi(p-1)>=sqrt((p-1)/2)>47 primitive roots for p>5000, by the elementary multiplicative prime-power estimate phi(n)^2/n>=1/2. Hence some valid g exists.

Give every remaining free class phases starting at x=r0 a, choosing a cyclic orientation where b/a != -r0-1; this avoids a zero third phase. Such an orientation exists: if every cyclic ratio were equal to the bad value, the three ratios would form a cube root of unity (and hence this would be a special class, or all differences equal, impossible for nonzero differences when p!=3). It touches a hub and contributes each nonzero phase three times across the free class.

The phase count is unchanged: for p=2 mod3 the free class contributions are 3+2+3((p+1)/3-2)=p at each nonzero phase; for p=1 mod3 they are 3+2+3((p-1)/3-2)=p-2, and the two special classes add one each. Zero count p comes from AP and the fixed loop; the same three local shifts preserve every count. The modified zero-difference triangle connects fixed00 to unmodified AP scale A at (A,0), as before. Thus all augmented cycles lie in one connected component via the hub and bridge classes.

This proves an explicit, finite-field construction of a balanced cyclic W of length p^2 with difference order two for all sufficiently large primes. Constructibility is ordinary algebraic enumeration and Euler splicing, not a large search. **The queue requirement is not proved.** In particular, the count-state vertices for uniform contact are much finer than the phase vertices used in this construction; balance and phase-compatible contacts are only necessary intermediate conditions.

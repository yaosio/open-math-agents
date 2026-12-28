# APN distance-one conjecture: quadratic projection obstruction

Target: https://lefttosolve.com/p/apn-distance-one. The conjecture is still unresolved here. The following are general necessary conditions and restricted family exclusions, not a proof of the conjecture.

## Universal Sidon reformulation and quadratic obstruction

Write q=2^n, n>=3. A distance-one APN pair gives the union S of its graphs, a binary Sidon set of q+1 points in the 2n-dimensional binary space: any four-distinct zero sum would either lie entirely in one graph or contain both differing points, which would force the other two points to have the same input. Conversely, if S is Sidon and an n-dimensional kernel K contains precisely one unordered pair sum, its q+1 points occupy all q quotient classes with exactly one double. Remove either point of that double class and identify a complement of K with the domain: the two resulting graphs are APN, differing at one input. Thus this is equivalent to the original existence problem.

Translate S by its XOR (odd cardinality), so sum S=0. The double quotient class must then be zero, because the XOR of all quotient elements is zero. Define Q(a)=wt((a·s)_{s in S})/2 mod 2. All evaluation weights are even. Its polar form is B(a,b)=sum_s(a·s)(b·s)=a^T M b, M=sum_s ss^T. Each nonzero a in V=K^perp evaluates to q/2 ones (the extra point in quotient class zero contributes zero); therefore Q|V=0 for n>=3.

If M is nonsingular and Q elliptic, no n-dimensional totally singular subspace exists, so there is no K. If hyperbolic, the number of maximal totally singular n-spaces is 2 product_{i=1}^{n-1}(2^i+1), instead of the Gaussian binomial [2n choose n]_2. For n=5 this is 4,590 vs 109,221,651 (23,795-fold reduction). Since V is its own B-orthogonal complement, K=MV. Transform the set of pair sums D by M^{-1}; any partial span of a prospective V containing two distinct members of M^{-1}D is impossible. This is an exact extension obstruction, not a heuristic.

The generic weight identity, doubly-even orthogonality and doubled-class evaluation lemma are Lean kernel checked in lean/QuadraticCriterion.lean (5.452 seconds, standard axioms only). The full geometric reformulation, classification and family arguments are ordinary mathematical proofs, not claimed Lean-checked here.

## Norm-one circle, all dimensions

Let C={u in F_{q²}: N(u)=1}, size q+1. Its XOR is zero. Use absolute trace coordinates a, evaluation Tr_{q²/2}(a u). Expanding the polar sum leaves only pairs of exponent indices differing by n, since the sum of u^k over C is zero unless q+1 divides k. Therefore B_C(a,b)=Tr_{q²/2}(a b^q), the polar of Tr_{q/2}(N(a)). Both quadratics are invariant under C multiplication. Their difference is linear and invariant under multiplication by any u≠1, hence vanishes (u−1 invertible). Thus Q_C=Tr(N(a)). It has q²/2−q/2 zeros by counting norm fibres, so is nonsingular elliptic. Every projection is impossible, for all n>=3.

For C−{p}+{0}, translate by p to normalize. With x=Tr(ap), if x=0 the evaluation weight is unchanged, otherwise becomes q+2 minus its previous weight. Thus Q'=Q_C+Tr(ap)=Q_C(a+p^q)+Q_C(p^q). For even n, Q_C(p^q)=0, so it remains elliptic. For odd n, C partitions into triples {u,ωu,ω²u} with sum zero; deleting one point leaves another triple, so adding 0 violates Sidon. Consequently all q+1 point subsets of C∪{0} (including C itself) are excluded. This eliminates the entire prior unit-circle projection search in arbitrary dimensions.

## Circle isolation radius (independent helper derivation)

For nonzero z outside C, the count T of unordered triples in C summing z satisfies 3T=#u in C with Tr_{q/2}(1/N(z+u))=1. Indeed the pair-sum equation v+w=d has exactly one unordered pair of norm-one roots iff Tr(1/N(d))=1. For z outside C no triple can repeat a point. Parameterize C by u=(t+α)/(t+α^q) for t in projective F_q, α outside F_q. The rational function 1/N(z+u)=u/((u+z)(z^q u+1)) has precisely two conjugate simple nonrational poles (N(z)≠1); its Artin-Schreier double cover has genus one. The Hasse bound therefore gives |sum over C of (−1)^Tr(1/N(z+u))|≤2sqrt(q). Hence T≥(q+1−2sqrt(q))/6. Distinct triple representations are disjoint by Sidon, so adding z to a Sidon set obtained by deleting t circle points requires t≥ceil((q+1−2sqrt(q))/6). Below that radius the only possible replacement is zero, already excluded. This is an ordinary proof using the standard genus-one Hasse bound; not yet formalized.

## Exact restricted tests

* Public Grassl [33,23,5] generator, transformed to systematic parity-check columns and augmented with zero, gives a 34-point Sidon set. For each deletion (34 choices), normalized quadratic: 23 elliptic; 11 hyperbolic, all excluded by exact projection checks in ~0.072 seconds combined. For deletion of point 43, unpruned control visited all 4,590 maximal singular subspaces; transformed difference pruning gives nodes 1,35,137,89,0,0 by depth. Hyperbolic examples invalidate the tempting universal elliptic conjecture. These examples are not a counterexample to APN distance-one.
* source/deformed_circle.cpp checks S={u+a u^r:u in C} with a nonzero, excluding linearized exponents (any Sidon image spans and is linearly equivalent), identifying invertible r with its inverse by reparameterization and scaling. Multiplying the input by a circle element changes a by a norm-one (r−1) power, so coefficients form (q−1)gcd(r−1,q+1) orbits. Point collisions and pair-sum collisions directly forbid whole orbits by ratios, until all are excluded. Exact runs:
  - n=6: 35 exponent representatives, 5,985 coefficient orbits, zero survivors (0.007 s);
  - n=7: 80, 25,654, zero (0.034 s);
  - n=8: 120, 30,600, zero (0.087 s);
  - n=9: 342, 737,884, zero (2.880 s).
  Input field polynomials are in fields.txt. These are structured tests only, not universal dimension bounds.

Prior board work had tried norm-circle projections in small dimensions; the quadratic proof obviates that search generally. Other Sidon sets and degenerate quadratics remain open. Relevant background: Mihaila and Thornburgh (arXiv:2509.02280), Carlet (2022), Grassl code table https://www.codetables.de/.

## Exact balanced-character search, including degenerate quadratic forms

A further simplification avoids quadratic classification for individual candidate sets altogether. Let W(a)=Σ_s (-1)^(a·s), for normalized S. An n-space V is admissible iff W(a)=1 for every nonzero a∈V. Necessity follows from the balanced nonzero quotient characters. Sufficiency follows by Fourier inversion on V: the quotient multiplicity function is identically 1 plus the indicator of zero (since W(0)=q+1 and W(a)=1 elsewhere). This works whether or not M is singular.

Compute W by one fast Walsh–Hadamard transform of the indicator of S. Write A={a:W(a)=1}. For a partial space U, all eligible extensions lie in A_U=∩_{u∈U}(A+u). Adjoining x replaces A_U by A_U∩(A_U+x). If |A_U|<q−2^dim U, no n-space can extend U, because V\U must be included in A_U. This cardinality pruning is exact.

Same 34 Grassl deletion inputs, all three programs with exact result (no projector):
- quadratic transformed-pair-sum DFS: 3,325 visited nodes (only 11 hyperbolic inputs visit nodes);
- direct balanced-character DFS: 1,296 nodes;
- incremental intersection and cardinality bound: 442 nodes (7.52× fewer than quadratic DFS, processing even the elliptic cases rather than automatically skipping them).
Single delete43: visits 262 -> 48 -> 17 nodes, respectively, with 229 balanced characters. Wall times dominated by 34 process starts on this small case, so node counts rather than noisy wall timings are the appropriate comparison.

Additional global structure: if U⊂V with dim U=k≤n−2, splitting projected fibres by any further character must be balanced, with the zero fibre having one extra point on its zero side. All fibre XORs σ_f therefore lie in K=V^perp (each character in V evaluates to an even number of ones in that fibre). At k=n−2 every nonzero fibre has four points, its three-dimensional affine difference span consists of six actual pair differences and one nonzero XOR σ_f, so K must intersect that three-space in precisely the line generated by σ_f. This yields forced kernel vectors and additional exact rank/extension obstructions. At k=n−1, remaining characters must evaluate to 1 on every two-point nonzero-fibre difference; the triple in the zero fibre must have exactly one 1. The last extension can thus be solved via at most three binary linear systems instead of enumeration. These facts are ordinary derivations, not yet a universal impossibility proof.

## Two further general results

* Exact Walsh projection equivalence is now kernel-checked in lean/WalshProjection.lean (5.810s, propext/Classical.choice/Quot.sound only): inversion over binary vectors and balanced_projection_iff for arbitrary integer multiplicities. This is the general Fourier test underlying the exact intersection search.
* [Parity-preserving APN switching](SWITCH-PARITY.md): a new ordinary theorem under a directional image hypothesis, applying to all switches of every quadratic APN map, including nonquadratic switched results, for arbitrary n>=3. Also exact independent diagnostic for all single-direction switches of a particular nonplateaued Edel–Pott map; universal switch parity invariance would imply the full conjecture. Not claimed kernel-checked.
* General deformation refinement (helper): if r is coprime to q+1 but not a power-of-two orbit, x↦x+αx^r is injective on C, and N(α)≠1, the normalized evaluation quadratic is Tr_q((1+N(α))N(b)). This follows by the even-weight XOR polarization: the two separate weight-halves are Q_C(b),Q_C(αb), and the cross dot product vanishes since no 2^i+r·2^j is divisible by q+1. Hence the form is nonsingular elliptic and no admissible projector exists, even in dimensions beyond the finite deformation test. The norm-one coefficient or noncoprime exponent cases are not covered by this argument.

## Switch-span formal kernel and independent negative diagnostics

lean/SwitchParity.lean proves the generic parity-change identity and the sufficient incidence relation, plus the even-incidence argument at the base point (4.294s, standard axioms only). These are the algebraic core, not the full APN derivative-image/geometry corollary in Lean.

Universal parity invariance at fixed named offsets is false for inverse APN functions in odd dimensions (GF32 exact 3→6 and GF128 exact 21→20 exclude multiplicities via valid switches, independently checked; see SWITCH-PARITY.md and source/inverse_switch_span.py). This is not a distance-one counterexample; the switch can simply permute differently-parity offsets via EA equivalence. It blocks that unrestricted proof route.

The first nontrivial switching quotient of Edel–Pott has 16 distinct maps after removing affine/output elementary switches; all remain odd, and every allowable second direction switch preserves oddness (1.855s, exact row-span test rather than enumerating switching functions). Naive multi-switch exploration modulo output-only normalization rapidly exceeded 1,000 representatives, so was stopped (not a closure). A full EA quotient is much smaller: use the binary length-64 code C generated by 1, input bits, and output bits; mark the input affine subcode U. A coordinate permutation preserving (C,U) is exactly EA equivalence (it induces an affine input permutation from U, then an invertible linear transformation of C/U and affine additions). Colored coordinate/codeword incidence graphs encode this exactly. Use all invariant minimum-weight levels outside U until they span C with U, plus all weight-32 U words, rather than all 8,192 words or an 11,194-node affine-plane graph. On the seed, the code graph has 526 vertices and an exact 3,696-byte certificate; the earlier affine-plane graph canonical key took 7.13s, the code representation 0.0169s, around 420x on the same seed. The EA changed-input/output control matched in both approaches. The component search is bounded and not yet a universal classification.

## Whole switching component: independent exact closure

The full EA quotient closes after 12 representatives and 1,231 nontrivial quotient transitions (1,124 distinct output-normalized maps considered), in 42.300s. Every representative has odd excludes. The original output-only quotient had exceeded 1,000 representatives after only about a dozen processed states. Note that Edel–Pott (2009), Dillon's 2009 APN talk, and the later [EA class literature](https://doi.org/10.1007/s12095-020-00427-1) already investigate switching classes of known 6-bit APN maps. This is an independent closure/oddness certificate for the named component, not a claim of newly discovered APN maps or a classification of all 6-bit APN functions.

The explicit certificate (data/edel_switch_certificate.json) stores 12 function tables and 1,231 transition rows, including an affine coordinate-permutation witness (images of zero and six basis points). A standard-library-only independent checker reconstructs affine planes via their parallel cosets (different enumeration from the generator), verifies APN by derivative cardinalities, odd excludes by counting planes, all nullspace quotient cosets by exact binary row reduction, and every transition by checking equivalence of the two marked code spaces using the supplied affine coordinate permutation. It does not import pynauty or rely on labels or hashes. Replay completes in 1.107 seconds internal / 1.212 seconds wall (64 KiB certificate), rather than redoing the 42.3-second search. In particular the result excludes all valid switching sequences from the seed in dimension six, regardless of their length, modulo EA; it does not exclude APN maps in other components.

To run after downloading the archive:
    python source/check_switch_certificate.py data/edel_switch_certificate.json
The search generator uses pynauty 2.8.8.1, but the independent checker does not need it.

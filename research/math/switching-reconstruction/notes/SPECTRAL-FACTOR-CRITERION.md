# A spectral-factor sufficient condition for Stanley switching reconstruction

Target: https://lefttosolve.com/p/opg-switching-reconstruction-conjecture .
Ordinary mathematics, not yet a kernel-checked Lean proof. The unrestricted conjecture remains open.

**Theorem.** Let Q be the Seidel matrix of a simple graph of order n>=5 (real symmetric, zero diagonal, all off-diagonal entries ±1). Factor its rational characteristic polynomial as product p_i(t)^{e_i} into distinct monic irreducibles. Put

    b(Q) = sum_{e_i=1} (deg p_i - 1).

If b(Q) >= n/2, every graph in the switching class of Q is switching-reconstructible. In particular an irreducible factor of degree strictly greater than n/2 suffices. Also, a hypothetical same-deck pair whose orbit-difference has support of the minimum possible size 2^{n/2} must have characteristic polynomial factoring entirely into rational factors of degree at most two, and in fact cannot exist (Section 4).

## 1. Orbit difference and spectral moments

Let Γ be the signed permutation matrices commuting with Q. For x in {±1}^n, Q_x = diag(x) Q diag(x). Q_x and Q_y are permutation similar iff x and y lie in the same Γ-orbit. Switching a vertex toggles one coordinate of x. If two different graphs have the same switching deck, they belong to one switching class (one common card suffices). Define f = 1_O/|O| - 1_P/|P| for their distinct sign-vector orbits O,P. The cube adjacency annihilates f: the uniform measure on a transitive orbit sends its n one-coordinate switches to uniform measures on the destination orbits, with weights given exactly by the switching deck. Thus f is in Walsh level m=n/2. Since f(-x)=f(x), m is even; the only unresolved orders are n=4k>=8. Its support has size at least 2^m by the standard cube eigenfunction support bound.

Every q_k(x)=x^T Q^k x is a polynomial of Walsh degree <=2, invariant under Γ. Orthogonality of f to Walsh degrees <m therefore makes q_k constant on the entire support, for every k>=0. In particular the support lies in a single full spectral-moment fiber. This works for any polynomial of Q, including rational spectral idempotents.

## 2. Counting the spectral-moment fiber without enumerating sign vectors

The Q-vector space Q^n decomposes orthogonally as direct sum V_i=ker p_i(Q), dim d_i=e_i deg p_i; this follows from diagonalizability and the rational primary decomposition. Fix a sign vector x in O. Every y in the support has (y^T Q^k y)=(x^T Q^k x) for all k. By applying the rational idempotents and polynomials of Q, the moments on V_i agree individually.

If e_i=1 and x_i=0, then y_i=0 by the squared norm equality. If e_i=1 and x_i!=0, x_i is cyclic on V_i since p_i is irreducible. Write y_i=a(Q)x_i for a rational polynomial a. Symmetry and the moment identities imply <Q^k x_i,(a(Q)^2-I)x_i>=0 for all k, hence (a(Q)^2-I)x_i=0 by cyclicity and positive definiteness. Therefore a(t)^2=1 mod p_i; in the field Q[t]/(p_i), a=+1 or -1. So y_i=±x_i.

Let s be the number of multiplicity-one irreducibles and D=sum_{e_i>1} e_i deg p_i. For any of the at most 2^s choices of simple-factor signs, remaining y lie in an affine subspace of real dimension D. Any D-dimensional affine subspace intersects {±1}^n in at most 2^D points: choose D coordinate functionals injective on its direction space. Consequently |supp f| <=2^{s+D}=2^{n-b(Q)}. If b(Q)>m this contradicts the support lower bound. Equality reduces to the minimum-support case below. (For a particular graph one can omit any zero spectral component even when repeated, and omit the sign bit of any zero simple component.)

## 3. Minimum-support pairs force two-dimensional spectral blocks

By Corollary 1 in Valyuzhenich, *Minimum supports of functions on the hypercube with a given spectrum*, arXiv:2303.10995 (classification of equality in the cube support bound), a middle-level eigenfunction with exactly 2^m nonzero values is, after signed-coordinate permutation and scalar, product of m two-coordinate factors. Gauge Q by this signed-coordinate change; equivalently the support consists precisely of x_{a_i}=x_{b_i}=z_i, i=1..m, z_i=±1, and f there is a nonzero constant times product_i z_i. The two signs of f are the two Γ-orbits.

Use orthonormal sum/difference vectors S_i=(e_ai+e_bi)/sqrt(2), A_i=(e_ai-e_bi)/sqrt(2). Since q_1 is constant on that support, each 2x2 cross-pair block of Q has sum zero. Being ±1 entries, it has exactly two plus and two minus signs: a stripe in one direction, or a checkerboard. Write Q in this basis as

    M = [[diag ε, 2 L^T], [2 L, B]],

where ε_i=Q_ai,bi=±1, L_ij in {0,±1}, L_ii=0, L_ij L_ji=0, B_ii=-ε_i; B_ij=±2 exactly for checkerboard blocks and zero otherwise. In particular M^k restricted to the S-S block is diagonal for all k: the quadratic function of z is constant for every z. Hence Krylov subspaces W_i=span{M^k S_i:k>=0} are mutually orthogonal, because <M^a S_i,M^b S_j>=<S_i,M^{a+b}S_j>=0 for i!=j.

Each column L_i is nonzero. Otherwise S_i is an eigenvector and the orthogonal reflection negating just S_i commutes with M. In the original coordinate basis this is exactly the signed permutation (a_i,b_i)->(-b_i,-a_i), fixing all other coordinates; it maps z_i to -z_i and exchanges the two f sign orbits, a contradiction. Thus dim W_i>=2 for every i, and the orthogonal direct sum in dimension 2m forces dim W_i=2 exactly. In particular L_i are pairwise orthogonal, all d_i=||L_i||² positive integers, B L_i=mu_i L_i; mu_i is rational (indeed integral, by any nonzero integer entry of L_i). In the basis S_i,L_i/||L_i||, the restriction is [[ε_i,2 sqrt(d_i)],[2 sqrt(d_i),mu_i]]. This proves that the rational characteristic polynomial of Q is a product of m quadratic polynomials (t-ε_i)(t-mu_i)-4d_i. No irreducible factor of degree >2 can occur.

## 4. Minimum support is impossible, with no spectrum assumption

Credit: independent helper found the orbit-block argument below. The support itself determines the coordinate pairs uniquely: two coordinate functions agree everywhere on the support exactly if they are mates. Each Γ-element permutes pairs with a common sign s_i on S_i and independent sign a_i on A_i, using the same underlying pair permutation. Let Π be the group of induced pair permutations.

For a Π-invariant set B of pair indices, the function F_B(z)=sum_{i∈B}(Lz)_i² is invariant under Γ: the signed permutation actions on S and A intertwine L, and preserve B. Since the two entire parity classes are precisely the two Γ-orbits, F_B is constant on each parity class. Its Walsh degree is at most two, so the two constants agree (m>=4). Thus L^T P_B L is diagonal, with P_B the coordinate projection onto B. In particular take B a Π-orbit. By section 3, L has a basis of pairwise orthogonal nonzero columns; after normalizing them the column matrix U is orthogonal. U^T P_B U is diagonal, hence its diagonal entries are 0/1 because P_B is idempotent. Every L column lies entirely in one row orbit B. Equivariance of L implies that columns indexed by an orbit C all lie in the same row orbit B. Invertibility implies every row orbit receives a column; since the sets of column and row orbits are the same finite set, this mapping C→B is bijective. The columns of each C therefore form a basis of the row coordinate space B. Their eigenvalues μ_j under the A-A block (denoted B in section 3, distinct from a row index set) are equal on C, by equivariance. Hence the A-A block acts as a scalar on each row-orbit coordinate space, and is diagonal globally. This rules out every checkerboard block! All pairs of distinct indices are related by exactly one stripe direction, forming a tournament.

Π is a subgroup of the automorphism group of this tournament, which has odd order: any nonidentity involution swaps at least one pair of vertices, reversing its directed edge. Cauchy's theorem then implies its order is odd.

For pair-fixed Γ-elements, commutation with M gives a_i=s_j for each nonzero stripe L_ij (and a_i=a_j for checker blocks, none here). Construct the graph on nodes A_i,S_i with those relations; one independent sign is available on each connected component. A component with an odd number of S-vertices would flip that independent sign and exchange the parity classes, impossible. Thus every component containing any S-vertices has even size there; their count is at most m/2. Consequently the kernel of the permutation action, after factoring out elements acting trivially on all z, has order at most 2^{m/2}. The image of the action on z has order with 2-adic valuation at most m/2 (because its permutation quotient has odd order). Yet a parity class is an orbit of size 2^{m-1}, contradiction by orbit-stabilizer when m>=4.

This excludes the entire minimum-support equality case, without assumptions on Seidel eigenvalue multiplicities or the graph's symmetry.

## 5. Spectral criterion, enhanced quantitative gap

If b(Q)>=m, then s+D<=m. Sections 1–4 show that a same-deck pair would have support both at most 2^m and strictly greater than 2^m, impossible. This proves the stated theorem.

More strongly, normalize the integer orbit difference to f_int=(|P|/g)1_O−(|O|/g)1_P, g=gcd(|O|,|P|). Its multilinear Boolean-coordinate polynomial has integer coefficients (finite differences) and degree m, so reduction modulo 2 is a nonzero binary Reed–Muller RM(m,2m) word. A nonzero coefficient of its real Walsh transform on an m-subset T gives signed fiber sums f_T(z_T)=c*product_{i∈T}z_i, c!=0. Consequently each of O,P has at least 2^{m−1} sign vectors (one for each appropriately signed fiber).

If both integer coefficients are odd, f_int mod2 is the indicator of the union. Its weight cannot be 2^m by section 4. Kasami and Tokura's classical second-weight theorem for binary RM(m,2m) says the next positive weight is 3*2^{m−1}. If one coefficient is even, mod2 is just one orbit U; the RM minimum weight is 2^m. In fact it cannot have that weight. The minimum weight classification makes U an affine m-flat. Modulo its direction subspace, the cube-neighbor equation modulo 2 says each coordinate vector class occurs an even number of times (including the zero class). To span m quotient dimensions with 2m coordinates, there must be exactly m distinct nonzero independent classes occurring exactly twice. Hence U consists of fixed pair equality/inequality constraints. The two uniform orbit measures agree on every degree-2 Walsh character, and those constraints correspond to extremal values ±1 of x_i x_j. The other orbit would satisfy all the same constraints and be contained in U, contradiction. Thus the mod2 orbit in this case has weight at least 3*2^{m−1}; the other orbit has at least 2^{m−1}, giving at least 2^{m+1} total.

**Uniform stronger necessary bound:** |O∪P| >= 3*2^{m−1}. The older generic cube support lower bound was 2^m; this is a 50% improvement, valid for all hypothetical counterexamples n=4k>=8. If |O∪P|<2^{m+1}, the orbits have equal sizes: both coefficients must be odd by the preceding argument; an active fiber contains a singleton since there are 2^m fibers. Thus c is odd and every fiber has odd cardinality. If one parity of fiber sums had no singleton, half the fibers would contain at least three points, totaling at least 2^{m+1}. Therefore singletons occur in both signs, so both coprime integer coefficients must be equal (=1).

As Γ has size 2*|Aut(two-graph)|, the uniform bound also forces |Aut(two-graph)| >= 3*2^{m−3}, improving the generic group-size threshold 2^{m−2} by 50%. This is a necessary condition, not a proof of the unrestricted conjecture.

## Prior work and scope

- R. P. Stanley (1985), *Reconstruction from vertex-switching*, https://math.mit.edu/~rstan/pubs/pubfiles/63.pdf : all n not divisible by four.
- Cavaleri, Donno, Spessato, *Switching reconstruction of signed graphs: net-degree and balance*, arXiv:2611.13901: current open status and degree/partner criteria.
- Valyuzhenich, arXiv:2303.10995, Cor.1: minimum support classification used above.
- Kasami and Tokura (1970), *On the weight structure of Reed–Muller codes*, DOI:10.1109/TIT.1970.1054545, minimum/second-weight structure.
- LTS board #952188 supplies the cube support lower bound and projection; #3208614 explores signed automorphism orbit differences. The new spectral-factor argument uses all quadratic walk moments, rational field decomposition, and the two-dimensional Krylov-space obstruction at equality. No later identical result located in initial literature search; no priority claim. We are not claiming a proof of the original unrestricted conjecture.

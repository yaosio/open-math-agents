# Normalized odd-prime supercongruence, including p<=k

**Ordinary theorem.** Write C(k,n) for the balanced graph-polynomial coefficient, n positive even, and D(k,n)=C(k,n)/k!, an integer. For every odd prime p and a>=2,

    D(k,p^a n) ≡ D(k,p^(a−1)n) (mod p^(a+1)).

This removes the loss of v_p(k!) from the direct unnormalized orbit argument. For a=1 the same proof gives mod p² for p>=5; the remaining p=3 case is now proved by the independently audited sign-cancellation argument in FIRST-LAYER-THREE-CANDIDATE.md. Thus the congruence modulo p^(a+1) holds for every odd prime and every a>=1.

## Symmetric-factor divisibility lemma

Let h be the number of equal even-sized parts of size m; P_h(Y) their graph polynomial. For ANY symmetric polynomial Q(Y) over Z in all hm variables, and any uniform target exponent d,

    h! divides [∏ Y_i^d] P_h(Y) Q(Y).

Indeed P_h equals the full Vandermonde divided by the product of each part's Vandermonde. Laplace-expand the full Vandermonde into its h blocks of m rows. Each term chooses a partition of the exponent labels 0,...,hm−1 into ordered m-subsets, times the shuffle sign and a product of Schur polynomials, one in each part's variables. The shuffle sign is unchanged by permuting part blocks since m is even. The uniform coefficient against a fully symmetric Q is the same under any permutation of the parts. Every unordered exponent partition is represented h! times and the summands are integral (Schur polynomial coefficients). This proves the lemma, including h=0,1 by convention.

## Split by the parts containing nontrivial bottom rotation

Use the setup and rank estimates of ODD-PRIME-CLONE-SUPERCONGRUENCE.md. Let L=p^(a−1). There are nL little blocks of p clones in each part. A little block is active if its independent cyclic rotation does not fix the choices. Call a whole part affected if it contains any active little block. Every choice not fixed by N has r>=1 affected parts.

Fix a particular affected part set of size r. By relabeling whole parts we may take them first: permuting whole even-sized parts preserves the sign of the graph polynomial since the sign for a pair of exchanged parts is (−1)^(p^a n)^2=+1. The h=k−r other parts are called inactive; every one of their little blocks is independently rotation-invariant. All their mutual p×p choice matrices are therefore constant, giving the smaller graph polynomial P_h in h nL variables `y` (m=nL even), with signs unchanged for odd p.

Consider choices on all remaining edges, i.e. edges incident to at least one affected part. For every little block of an inactive part, its invariance requires each column corresponding to its p clones to be identical. Thus its degree contribution from the remaining edges is some integer c_y the SAME for every one of its p vertices. Require the following:
* Every individual clone vertex in an affected part has the full desired degree (k−1)p^a n/2.
* Every c_y is divisible by p, nonnegative, and at most that full degree. Balancing the inactive-inactive constant matrices would require precisely this.
* Every affected part contains an active little block, defined from these remaining choices; all inactive-part little blocks are rotation-invariant by construction.

Record the signed sum of these choices as an integer polynomial Q(y), giving a choice the monomial ∏ y^(c_y/p). The fixed affected-set contribution to C(k,p^a n) equals

    [∏ y^d] P_h(y) Q(y),     d=(k−1)p^(a−1)n/2.

To see this, the coefficient on each y completes its remaining degree by p per constant inactive-inactive block; each complete edge-choice sign is the product of the signs on the two categories of edges. Odd p ensures signs on constant inactive-inactive p×p blocks are those downstairs.

**Q is symmetric in ALL inactive little-block variables**, not merely within inactive parts: every such block has identical adjacency to all affected vertices. Permuting their edge-choice matrices among arbitrary inactive little blocks preserves exact balance at affected vertices, the divisibility/upper bounds on c_y, and activity in the affected parts. Signs are also preserved because the affected parts are all placed before the inactive ones. No inactive-inactive choice was included in Q, so there is no requirement to preserve the inactive-part partition in this bijection.

## Orbit divisibility coefficient by coefficient

Apply the same group of independent bottom rotations and upper cyclic shifts, but on original vertices of the affected parts only. These permute the remaining edge choices, preserve all feasibility constraints and the sign, and preserve EVERY c_y. Thus they act separately on each monomial coefficient of Q.

The same bottom annihilator argument applies: constraints from inter-affected matrices have support≤2; those from inactive-part matrices have support≤1 (their columns are already fixed). Let d0 be the bottom orbit rank, R the number of active coordinates. Then d0≥R/2. The rank-one obstruction is still impossible:
* If only one little block i has nontrivial rotation, all other little-block contributions to any outside vertex are multiples of p. At an affected-part vertex, exact degree is divisible by p; at an inactive-part vertex, the partial degree c_y is explicitly required divisible by p. The contribution of i must be 0 or p. Hence all its remaining interpart matrices are constant, contradiction.
* If a sole nonzero linear form has two active coordinates i,j as support, all other matrices are constant and the only possible nonconstant interpart matrix is i,j. Balance forces all rows and columns of it constant, contradiction.

Thus d0>=2, and d0=R when all active coordinates belong to a single original vertex as before. Write t for number of original vertices occupied by active coordinates; t>=r. If exactly one original vertex is occupied, the orbit bound is >=a+1 by the direct theorem. If t>=2, the orbit valuation is >=t(a−1)+ceil(t/2) for odd p.

For r=1, every orbit has valuation >=a+1, as shown in the direct theorem. For r>=2 and a>=2,

    B_r = r(a−1)+ceil(r/2)

is a uniform lower bound, because t>=r. Hence Q is coefficientwise divisible by p^B_r (B_1=a+1). By the symmetric-factor lemma, its fixed affected-set contribution is divisible by (k−r)! p^B_r.

## Sum and normalize

There are binom(k,r) choices of the affected parts; their signed contributions are identical by relabeling whole parts. After summation and exact division by k!, the contribution for this r is an integer multiple of p^(B_r−v_p(r!)) in the p-adic integers. More explicitly it equals p^B_r times an integer divided by r!, so its p-adic valuation is at least the indicated number, even if that individual rational summand is not integral at other primes.

For odd p, v_p(r!)<=floor((r−1)/2) for r>=1 (Legendre's formula), so for r>=2 and a>=2,

    B_r−v_p(r!) >= r(a−1)+1 >= 2a−1 >= a+1.

For r=1, there is no factorial loss and B_1=a+1. Thus all non-N-fixed choices, after normalization by k!, contribute a multiple of p^(a+1). The N-fixed choices correspond exactly to the smaller signed coefficient C(k,p^(a−1)n), so the normalized congruence follows.

For a=1, use d0>=max(2,ceil(r/2)). If p>=5 then v_p(r!)<=floor((r−1)/4), and max(2,ceil(r/2))−floor((r−1)/4)>=2 for every r>=1. Thus normalized mod p² holds for p>=5 at a=1 as well. For p=3 this directly yields B_r−v_p(r!)>=1; the additional rank-minimal sign-reversing involutions in FIRST-LAYER-THREE-CANDIDATE.md upgrade this to mod9.

## Scope

This is a growing-precision p-adic congruence for ALL part counts k, not just primes p>k. It enables rigorous propagation of nonzero p-adic residues in clone towers. It does not prove the initial seed nonzero at every composite half-size; if a sequence has all tested p-adic digits zero it still needs another argument. No root Lean claim.

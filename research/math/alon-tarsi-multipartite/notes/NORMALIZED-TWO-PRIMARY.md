# Normalized two-primary clone supercongruence

For k>=2 and positive even n, put C_a=C(k,2^a n), U_a=the unsigned count of balanced endpoint choices, and D_a=C_a/k!. Then for every a>=3,

    D_a ≡ D_(a−1) (mod 2^a).

Unlike the direct two-primary argument, this does not lose v_2(k!). The missing a=1,2 cases are now proved in FIRST-LAYER-TWO.md, giving modulus 2^max(a,2) for all a>=1.

## Free Sylow-2 action on part labels

Consider h equal even-sized graph parts and their signed or unsigned graph polynomial P(Y), with an arbitrary fully symmetric Q(Y) over Z. The uniform coefficient of P Q is divisible by 2^v2(h!). Indeed the Sylow 2-subgroup of S_h permutes whole parts, preserving the sign for signed P because each part has even size. Act on endpoint choices of the graph factor and on the monomials of Q. The coefficient weights are preserved by symmetry of Q. A stabilizer of any endpoint choice is trivial inside this 2-group: any nontrivial finite 2-group contains an involution, and every nonidentity involution on the parts swaps two parts. The edge between two vertices with the same within-part label in those swapped parts is then fixed as an unordered edge but its chosen endpoint is swapped. So it cannot stabilize any choice. Every orbit of contributing pairs (endpoint choice, monomial of Q) is therefore of full size 2^v2(h!). This proof works for unsigned P as well as signed P. In particular U_a/k! is a 2-adic integer (rational with odd denominator after cancellation).

## Affected parts and orbit rank

Use the notation/setup of NORMALIZED-CLONE-SUPERCONGRUENCE.md, with p=2. Partition choices by the r>=1 parts containing active bottom 2-clone blocks, after relabeling those parts first. Because each inactive-inactive little-block choice is constant on its 2×2 edges, it has positive sign. The remaining polynomial in inactive block variables is therefore the UNSIGNED graph polynomial P^+ on k-r equal parts of size nL, L=2^(a−1). The active-edge polynomials Q^+,Q^- record respectively the unsigned and signed contributions with affected clone vertices fully balanced and each inactive block's per-clone active contribution a multiple of2. They are symmetric in all inactive variables, by the same incidence-permutation bijection as the odd-prime normalization proof. The difference Q^+−Q^- counts negative choices twice.

For the group of bottom and upper rotations of the affected parts, the identical bottom rank bounds hold: d>=2 for any nonfixed choice, d>=R/2 where R is the number of active little blocks, and d=R if all active little blocks lie under one original vertex. These follow from support-two annihilator forms and balance/divisibility at affected and inactive vertices. An orbit has valuation at least

    d + t(a−1) − ∑_{i:r_i>0}v_2(r_i),

where r_i number of active little blocks below original vertex i and t is #occupied original vertices, t>=r.

For a>=3, when t=1, d=R=r_i>=2 and r_i−v2(r_i)>=1, so valuation at least a. If t>=2, r_i/2−v2(r_i)>=0, yielding valuation at least t(a−1). Therefore for r=1 we have B>=a (also if t>=2), and for r>=2 choose B=r(a−1).

Every active-choice orbit preserves signs and monomial exponents. Thus Q^+ and Q^- coefficients divisible by 2^B, and Q^+−Q^- by 2^(B+1). Divide out that power first, then apply the free Sylow-2 lemma to the residual inactive coefficient. Summing the binom(k,r) affected-part sets and dividing by k! loses only v2(r!), just as in the odd-prime normalization proof. For r>=2,

    B−v2(r!) >= r(a−2)+1 >= 2a−3 >= a.

Thus at a>=3, normalized nonfixed signed and unsigned contributions are multiples of 2^a. Their difference is a multiple of 2^(a+1).

## The a=2 boundary needed for a=3

At a=2, L=2 and each positive r_i is 1 or2. If t=1, rank d=R>=2 and orbit valuation >=2. If t>=2, then

    d−∑ v2(r_i) >= 1.

To verify this, if some r_i=1 the inequality follows from d>=R/2 and integrality. Otherwise all r_i=2, so R=2t and the sum of valuations equals t. Suppose d=t=R/2. Choose a basis of the bottom annihilator among generating support-at-most-two forms. Since its support union has R coordinates, all basis vectors must have disjoint two-element supports. Every generating form supported on at most two coordinates is then a multiple of exactly one basis vector. In particular no singleton form occurs, and a nonconstant interpart choice matrix can occur only for a pair of coordinates forming one of those disjoint supports. Each active little block would have a single nonconstant incident matrix; all other contributions per clone are multiples of2. Balance modulo2 at each endpoint forces both row and column sums of that matrix to be0 or2, hence it is constant, contradiction. This argument also covers the restricted active-edge setup since inactive-variable contributions are explicitly required divisible by2.

Consequently for t>=2 the orbit bound at a=2 is >=t+1>=r+1. After losing v2(r!)<=r−1, precision is at least2. The r=1,t=1 case also gives precision2. The same symmetric-Q argument therefore proves normalized nonfixed contributions divisible by4 and their unsigned-minus-signed difference by8.

## Finish

For every a>=2, bottom-fixed choices are in bijection with smaller unsigned balanced endpoint choices; their signs are all positive. The preceding argument proves

    U_a/k! ≡ U_(a−1)/k! (mod 2^a),
    C_a/k! ≡ U_(a−1)/k! (mod 2^a),
    (U_a−C_a)/k! ≡ 0 (mod 2^(a+1)).

Apply the final congruence at a−1>=2 to compare signed and unsigned lower-level counts. For a>=3 this proves D_a≡D_(a−1) (mod 2^a).

This is an ordinary global residue theorem, not proof of nonvanishing. The known exact parity classification says every non-power-of-two half-size has an even normalized coefficient. Growing precision may preserve a higher nonzero 2-adic digit in clone towers despite that obstruction.

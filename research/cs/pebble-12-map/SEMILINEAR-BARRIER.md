# Halting starts are dense in every congruence cone; no semilinear nonhalting invariant

Ordinary proof, not yet a Lean formalization, and **not a decision about the initial pair (3,1)**.

## 1. Explicit pure-A halting lines in every residue class

For stop offset ε∈{0,1}, k iterations of A pull back to
  c_k u−v−E_k=0,
where c_k=(4^{k+1}−1)/3, E_k=ε+(4^{k+1}−4−3k)/9.
This comes from c_{k+1}=4c_k+1 and E_{k+1}=E_k+c_k. For sufficiently large positive u, the line v=c_k u−E_k produces k valid A steps and then u=v+ε, because the inverse of A preserves positivity and enforces the strict A guard. (Equivalently verify the explicit recurrence by induction.) We show for every modulus m and residues u0,v0, ε and k can be chosen with L(k)=c_k u0−v0−E_k ≡0 modulo m. Then take arbitrarily large u≡u0 and set v=c_k u−E_k.

**Power of 2.** For every 2^s, once k≥s, c_k≡−1/3 modulo 2^s is fixed odd. Since E_{k+1}=E_k+c_k, choose k in a suitable residue modulo 2^s for any ε. Thereafter the constraint is periodic in k with period 2^s (above threshold).

**Power of 3.** Choose ε first if 3 divides m. Modulo 3, L(k)≡(k+1)u0−v0−ε−k(k+1)/2; k=0,1,2 gives v0+ε in {u0,2u0−1,0}, respectively. At least one ε yields a root k not congruent to u0 modulo 3: for u0=0,1,2 the attainable values from nonsingular roots are {2,0}, {1,0}, {2,0}, respectively. Any pair {v0,v0+1} meets those sets. Choose k mod3 after the 2-power condition by CRT. Write S_N=(4^N−1)/3. For 3^j|N, j≥1, binomial expansion gives S_N≡N and (S_N−N)/3≡−N modulo 3^{j+1}: the first additional two terms are binom(N,2) and 3 binom(N,3), both congruent to N, and subsequent terms vanish modulo 3^{j+1}. (For term binom(N,i) use v3≥j−v3(i), so i≥4 has valuation at least j+1 after multiplication by 3^{i−2}.) The difference
  L(k+N)−L(k)=((3c_k+1)u0−c_k)S_N−(S_N−N)/3
is consequently N(u0−k) mod 3^{j+1}, since c_k≡k+1 mod3. The coefficient u0−k is a unit, so changing k by L*3^j*t, where L is the existing 2-power period and t∈{0,1,2}, lifts to any desired 3-power while preserving the earlier condition.

**Odd primes p≥5 in increasing order.** Incorporate ord_p(4) into the period L of earlier constraints, which is coprime to p because earlier primes r<p and ord_r(4)|r−1. Mod p,
  L(k)=((3u0−1)4^{k+1}+4−3u0+3k)/9−v0−ε.
Along k=k0+L*t the exponential term is constant, while the linear term has nonzero slope L/3, so choose t mod p. For the lift mod p^{j+1}, a change N=L*p^j*t has 4^N−1 divisible by p^{j+1} (binomial expansion of 4^L≡1 modp), and hence ΔL≡N/3. This is a unit-slope lift. The resulting condition stays fixed on adding L*p^e, retaining all earlier moduli. Induct over prime factors of m. Thus every residue class contains an entire unbounded pure-A halting ray.

## 2. Angular density with arbitrary prefix

For a pullback word of A/B, its terminal equation c u−a v=E has positive coefficients a,c with gcd(a,c)=1. Indeed the dual update replaces one coefficient by four times itself plus the other; both coefficients are odd, so coprimality is preserved.

Given a desired starting residue (u0,v0) mod m and any fixed prefix P, evaluate P on this residue without guards. By Section 1, append A^k so the composite pullback line c u−a v=E has a modular solution at (u0,v0). Because gcd(a,c)=1, solve cX−aY=(E−c u0+a v0)/m in integers, and then
  (u,v)=(u0+m(X+a t),v0+m(Y+c t))
gives infinitely many positive pairs in the desired residue class. For sufficiently large t, the affine terminal point and every inverse predecessor are positive (the inverse coefficient matrices have nonnegative entries and positive diagonal); inverse A enforces A's guard, inverse B enforces B's guard if its successor first coordinate ≥2, which holds for large t. Hence these are actual halting states following P then A^k, not spurious modular solutions.

Normalize the homogeneous slope to θ=u/(u+v). The two inverse branches are
  g_A(θ)=θ/(4−2θ),   g_B(θ)=(1+3θ)/(2+2θ).
They partition [0,1] into [0,1/2] and [1/2,1], and each two-letter composition has derivative at most 4/9 (direct substitution; e.g. cross composition derivative 16/(8−2θ)^2). Their cylinders shrink uniformly. Choose P such that its homogeneous cylinder lies strictly inside any given open slope interval I⊂(0,1). The actual affine halting rays from the preceding construction approach the homogeneous ratio for P then A^k, inside that cylinder. Thus for any m, residue class, and open angular interval, there are arbitrarily large actual halting states in that intersection.

## 3. No semilinear inductive nonhalting invariant

A semilinear subset of N² is a finite union of linear sets b+Σ_i N v_i. Any linear set with two linearly independent generators contains a full unbounded modular cone in its interior: choose m a multiple of the determinant of those two vectors; then every sufficiently large integer point in a closed smaller interior cone with residue b mod m belongs, by solving for positive integer coefficients. Section 2 guarantees such a set contains a halting state, so it cannot be an invariant avoiding all halt states. Every remaining linear set has rank ≤1, hence a finite union of rational affine rays and isolated points.

Suppose such a set were forward invariant, contained a positive start, and avoided terminal states. Because sum strictly increases, an orbit in it is infinite and unbounded. Eventually it stays away from intersections of different affine rays (only finitely many pairwise intersection points except collinear overlaps), and any transition observed infinitely often between two rays must map the full supporting line to the other's line (affine map, infinitely many points). For sufficiently large coordinates each ray has a fixed branch choice: the inequality comparing u and v is linear in its ray parameter, unless that difference is constant, in which case the choice is constant as well. There are only finitely many supporting rays, so the eventual sequence of ray lines must become cyclic. Along the cycle the homogeneous leading slopes are positive rational directions, unless one is an axis. A primitive homogeneous forward step either preserves coprime opposite parity and increases the sum, or, when both odd, divides gcd 4 and decreases the primitive sum or divides gcd 2 and enters the opposite-parity regime. Hence no rational positive homogeneous periodic slope exists. At equality a homogeneous step goes to an axis; axes remain axes under valid leading guards. A cycle on an axis would keep the bounded other coordinate constant after the cycle, but each actual A on the u-bounded axis or B on the v-bounded axis strictly increases that coordinate, contradiction. Thus no such semilinear set exists.

This is a limitation on a broad class of proof methods (including finite unions of modular-polyhedral regions), not a proof of nontermination of the specified initial state. It leaves non-semilinear sparse orbit certificates and parameter-dependent constructions open.

## 4. No ultimately periodic forward branch itinerary

The sharper two-step growth bound 3 S_{t+2}≤8 S_t+12 (S=u+v) is kernel checked as Growth.two_step_weight's result, printed theorem PebbleDual.two_step_weight. It follows by the four branch combinations; the additive error also handles boundary arithmetic. Consequently any positive infinite orbit has coordinate sum O((sqrt(8/3))^t), strictly below the 2^t rate.

If a nonempty forward word of length k repeated forever after a prefix, its macro is an integer affine transformation F(x)=M x+b with det M=4^k. The positive orbit is unbounded by strict sum growth yet grows at most O((sqrt(8/3))^{km}). If 1 is not an eigenvalue, subtract the rational fixed point (I−M)^{-1}b. Complex eigenvalues would both have magnitude 2^k, incompatible with the growth bound unless the shifted point is zero. Otherwise at most one real eigenvalue can have magnitude ≤(sqrt(8/3))^k; the coefficient along the faster eigenspace must vanish. Unbounded positive iterates imply the slower eigenvalue is >1 and its eigendirection is nonnegative. If it is irrational, a nonzero rational vector cannot belong to its eigenspace (a nonzero coordinate of Mv=λv would make λ rational). If it is rational, its eigendirection is rational; positive rational homogeneous periodic slopes are impossible by the parity/gcd descent proof, and a homogeneous axis cannot scale by >1 under any compatible word. Both contradict.

If 1 is an eigenvalue, the other eigenvalue is 4^k, and growth forces its affine coordinate to be fixed. The remaining coordinate either stays constant or translates in a rational eigendirection; a nonzero translation produces a fixed-word rational-ray macro, excluded above. Thus any actual infinite valid trajectory has an aperiodic branch itinerary. This is an ordinary argument using the checked two-step estimate and does not decide which starts actually have infinite trajectories.

# Exponential lower bound on the nonconstant reservoir core for K ≥ 6

This is a structural obstruction to one particular register/reservoir architecture, **not** a negative result about the de Bruijn minimum-discrepancy conjecture. It also does not imply that exponentially many objects must be explicitly enumerated: a uniformly parametrized exceptional core could represent exponentially many orbits compactly.

## Premises

Use an alphabet Z/KZ, K ≥ 6, and word length N ≥ 2. Let F be the incrementing register permutation

    F(x₀ x₁ ... xₙ₋₁) = x₁ ... xₙ₋₁ (x₀+1).

A word is free if, for every missing symbol a, it has an occurrence of a−1 before an occurrence of a+1. Freeness is invariant under F and common symbol translations (the latter are F^N). Call an F-orbit **isolated nonfree** if it is nonfree and every orbit that contains a one-coordinate edit of one of its words is also nonfree. This is only isolation from the free subsystem; it is not isolation in the full one-edit graph.

A safe reservoir attaches a vector z(x) of nonnegative integers with sum K to each word x. Writing H_a(x) = count_a(x)+z_a(x), safety requires H_a(x)+H_(a+1)(x) ≥ 2, among the other usual interval inequalities. A terminal subsystem consists of an F-stable subset S containing all nonfree orbits and at least one free orbit, and a permutation p that is a single cycle on S. At every x in S assume p(x) is formed by dropping the first letter x₀, appending c, and

    z(p(x)) = z(x) + e_(x₀+1) − e_c.

These are precisely the register, safety and successor conditions used by the generic terminal assembly framework. Let E denote the set of F-orbits in S on which z is nonconstant. No assumption is made on z outside S.

## 1. Many isolated nonfree orbits

Let B={0,1,...,K−5}, which has size K−4. Every word over B is nonfree since its support omits consecutive symbols. Every F-phase of such a word, after a common translation, has the form "suffix of the original word, then incremented prefix." Thus it has support contained in {0,...,K−4}, with every occurrence of 0 before every occurrence of K−4: the former can only arise in the suffix, and the latter only in the incremented prefix.

In particular the three consecutive symbols K−3,K−2,K−1 are all absent. A free word cannot omit two cyclically adjacent symbols, since either missing symbol needs the other present to serve as a witness. The only possible one-coordinate edit that removes both adjacent missing pairs is insertion of the middle letter K−2. With that edit the other two missing letters still demand

    (K−4) before (K−2), and (K−2) before 0,

respectively. There is exactly one occurrence of K−2, so these demands imply some K−4 precedes some 0. But all 0 occurrences precede all K−4 occurrences; editing one coordinate to K−2 cannot reverse their relative order. This is impossible even if one of the extreme symbols is absent. Therefore every one-edit neighbor is nonfree. Every orbit meeting B^N is isolated nonfree.

Since F^N translates by 1, F^(KN) is the identity and every F-orbit contains at most KN words. The (K−4)^N distinct words over B thus yield at least

    I ≥ ceil((K−4)^N/(KN))

isolated nonfree orbits, irrespective of accidental shorter periods.

## 2. Constant reservoirs on nonfree orbits

For a nonfree word x, there is a missing symbol a lacking a witness a−1 before a+1. Consequently every occurrence of a+1 precedes every occurrence of a−1, allowing some cut to put all occurrences of a+1 in the incremented prefix and all occurrences of a−1 in the unshifted suffix. At that F-phase both a and a+1 are absent: no original a exists; no a−1 is shifted into a; and no a+1 remains unshifted. This includes vacuous cases where either neighbor is absent.

Suppose the safe reservoir z is constant on this orbit. Translating the missing pair through all K letters via F^N forces z_i+z_(i+1) ≥ 2 for every i. Summing the inequalities gives equality because the total reservoir mass is K. Hence z_i+z_(i+1)=2 for every i. For odd K this forces z to be all ones; for even K it forces an alternating vector a,2−a (for integer reservoirs a∈{0,1,2}).

For any K≥6, the difference between two such constant forced reservoirs is either zero or nonzero at every coordinate. A transition of p whose endpoints are both on constant nonfree orbits instead changes the reservoir at at most two coordinates. Consequently the difference must be zero. The recurrence then gives c=x₀+1 and p(x)=F(x). In particular no transition between distinct constant nonfree orbits is possible.

## 3. Counting nonconstant orbits

Take an isolated nonfree orbit O not in E. Since O lies in S and p is a cycle on S that also contains a free orbit, some x ∈ O has p(x)=y outside O. Let v=F⁻¹(y). Because p(x) appends c after the tail of x, the word v has exactly that tail and first letter c−1. It is therefore a one-coordinate edit of x (and differs there, since otherwise y=F(x)∈O). The F-orbit of v equals the F-orbit of y and is nonfree by isolation of O. It must lie in E, for otherwise Section 2 would force p(x)=F(x). Every isolated nonfree orbit consequently belongs to E or has a one-edit neighbor in E.

For an arbitrary F-orbit, all one-edit-neighbor orbits are represented by edits of one fixed representative: applying F to a coordinate replacement rotates its position, incrementing its old and new symbol if it wraps, and hence sends the edit to an edit of the next phase. There are at most N(K−1) edits of any representative. Each member of E can account for at most 1+N(K−1) isolated nonfree orbits (itself and its neighbors). Therefore

    |E| ≥ ceil(ceil((K−4)^N/(KN)) / (1+N(K−1)))
        ≥ (K−4)^N / [KN(1+N(K−1))].

For fixed K≥6 this is exponential in N. In particular no fixed-size or polynomial-size exceptional core of *actual F-orbits* can suffice if all remaining nonfree F-orbits are given constant reservoirs. This obstruction explains a fundamental difference from K=5, where the same argument starts from a one-letter alphabet and gives no exponential bound. It does not prohibit a core described using finitely many parametric families containing exponentially many actual orbits, nor other discrepancy constructions outside this framework.

## 4. A compact family of exponentially many disjoint nonconstant gadgets

The preceding lower bound concerns the number of actual orbits, not description length. Here is one constructive result showing why this distinction matters. It does not attach all these gadgets to a connected terminal subsystem.

Fix K≥6, L=K−4, a=L−1, B={0,...,a}, b=a+2. For any N≥2L+2 take an arbitrary middle word T over B of length N−2L−2, and two representatives

    x = (a,a,0,1,...,a) · T · (a,a−1,...,0),
    y = (b,a,0,1,...,a) · T · (a,a−1,...,0).

The F-orbits of all the x and y representatives are full-length KN and pairwise disjoint. To see this, consider phase j with 0≤j<N, disregarding common translations:

* For x, if 1≤j≤N−L the unshifted suffix contains the final copy of B, while the incremented first letter is a+1. If N−L<j<N the incremented prefix contains B+1, while the last letter 0 remains unshifted. Thus every nonzero cut has at least L+1 distinct letters, but phase zero has exactly B. Its proper contiguous alphabet interval has no nontrivial translation symmetry. Consequently no x orbit can have a short period or contain a distinct x template.
* For y, every cut with 2≤j≤N−L contains B in the suffix, a+1 from shifting the second letter, and b+1 from shifting the marker. For N−L<j<N the prefix contains B+1 and the shifted marker b+1, while the suffix has 0. These phases have at least L+2 symbols. Phase zero has support B∪{b}, and phase one B∪{b+1}. Their oriented cyclic gap sequences are respectively 1^(L−1),2,3 and 1^(L−1),3,2. These are not cyclic rotations because L≥2; the phase-zero sequence also has no nontrivial rotational symmetry. This excludes short periods and distinct y template coincidences.
* Every y phase has at least L+1 symbols; the x orbits have phases with L. Thus the two types never share an orbit.

On each pair of F-orbits define a permutation with ordinary register successors except that the two outgoing successors from F^(qN)(x) and F^(qN)(y) are exchanged for every q=0,...,K−1. They share their tails, so every successor remains a legal shifted word. Define reservoirs on the segment F^j(x) for 1≤j≤N by

    ZX = ones − e_(a+2) + e_(a+3),

and on F^j(y) by

    ZY = ones + e_(a+2) − e_(a+3).

For the translates F^(qN+j), use the q-fold symbol shift R^q of the corresponding vector. This assigns exactly one reservoir to each state; in particular the marked phase-zero states belong to the previous segment, not the next one. The two transition identities at the exchanged edges are

    ZY = R⁻¹ ZX + e_(a+1) − e_(a+3),
    ZX = R⁻¹ ZY + e_(a+3) − e_(a+1).

They hold coordinatewise, and all other edges retain the register recurrence with unchanged reservoir. Therefore the modified permutation obeys the required successor-buffer law.

For safety, every segment word F^j(x), 1≤j≤N, contains a+1 from its first original letter and never contains a+3. The only nonuniform interval lower bounds that could fail are intervals containing deficit a+2 but not surplus a+3. A cyclic interval of size at least two meeting that condition necessarily contains a+1, restoring the lower bound by the actual count. The singleton with reservoir 2 is absent; all other singleton counts are at most N−1 because each segment word is nonconstant. The latter holds because an unshifted suffix (when nonempty) lacks a+1 while the shifted prefix contains it, and the all-shifted word is itself nonconstant. For F^j(y), the shifted marker a+3 is present, while a+2 is absent. The possible interval deficit is precisely at a+3, so that marker restores every deficient lower bound. The singleton with reservoir 2 is absent and all other singleton counts are at most N−1 by the distinct shifted marker and ordinary tail symbols. Complementation, with total augmented mass N+K, proves all upper interval bounds from the corresponding lower bounds. This verifies full generic reservoir safety, not merely its adjacent-pair part.

The modified permutation alternates between the two orbit tags whenever crossing a marked phase, while cyclically advancing the translate. It has one cycle for odd K and two for even K, since its induced permutation on the 2K segment blocks is (q,tag)→(q+1,1−tag). Thus a family of (K−4)^(N−2(K−4)−2) disjoint pairs, with exact nonconstant safe reservoirs, is specified by a single short parametric formula. For odd K each pair is one safe core component; for even K each pair contributes two components. This resolves neither their external connectivity nor coverage of all nonfree orbits, so it is a partial constructive result only. It demonstrates that the exponential obstruction is not an exponential *certificate-size* lower bound for families of local core gadgets.

### 5. Uniform intermediate contacts and free seeds

Each of the above pairs also has an explicit compatible contact to a separate uniform forced orbit, represented by w=(a+1,tail), where tail is the common tail of x and y. All its states have support at least L+1. Phase zero has contiguous support B∪{a+1}; phase one has B∪{a+2}, and every other nonzero cut has at least L+2 symbols by the same prefix/suffix argument as for y. Consequently all w representatives have full periods, their orbits are pairwise disjoint, and no such orbit equals an x orbit. The only possible matching-support phase comparison with a y orbit is phase one of w against phase zero of y: phase one of y has the reversed gap sequence, and its other phases have too many distinct symbols. The common support in this one possible comparison is B∪{a+2}, with unique gap orientation and hence no nontrivial translation stabilizer. But F(w) has its marker a+2 last while y has the marker first. So the w and y orbits also are disjoint. All w states are nonconstant, so uniform buffers are safe (and w is nonfree, as it omits at least three consecutive symbols at phase zero).

At marked x phase zero the buffer is R⁻¹ZX=ones−e_(a+1)+e_(a+2). The equal-tail change from head a to a+1 therefore transfers exactly to the uniform buffer at w. By translation the same holds for x and w at phase qN. For odd K use the q=0 contact to merge the one gadget cycle with its w orbit. For even K, the two gadget components contain marked x phases of opposite q parities; use q=0 and q=1 contacts to merge both with their common w orbit. These two contacts are distinct vertices and the exact recurrence is preserved by every swap, including sequential swaps.

At phase j=N−L of w, the unshifted suffix is (a,a−1,…,0) and the shifted prefix contains all of B+1, as well as the marker a+2. The support is exactly {0,...,a+2}, missing a+3 and a+4. Edit the first letter a of that suffix to a+3. A separate a survives in B+1 since a≥1, and a+3 now precedes the suffix's final0. The new word v is free: the sole missing a+4 has the ordered witness a+3 before0. This is an equal-tail contact from the uniform w reservoir to the constant star reservoir ones+e_(a+1)−e_(a+4) on the F-orbit of v. Such a star is safe on all phases of a free orbit by the generic free-safety theorem. Every T uses exactly the same constant star, so if different v contacts meet the same free orbit their color assignments agree. All free orbits are disjoint from the nonfree gadget and w orbits. This permits consistent simultaneous assignment of all buffers and attachment of each gadget component to a free orbit (or to a component that already contains that free orbit). It does **not** yet prove that these many free seeds can be joined into a single global subsystem with compatible fixed colors, or that the remaining forced orbits are covered.

### 6. Uniform surjective seeds without collisions with the star contacts

The preceding family can be taken with one additional fixed symbol 1 in the first complete B block of x and y and w. This requires N≥2L+3 and leaves N−2L−3 arbitrary middle symbols. The support and all contact arguments are unchanged; the shifted prefix of v now has at least two occurrences of 2 (one from the original complete B block and one from the added 1). Replace one 2 in v by its sole missing symbol a+4 to obtain a surjective word u. Its edit difference is a+4−2 = a+2 ≡ −3 modulo K. The free star-contact lemma keeps the anchor a+1 fixed and adds the edit difference to depth a+4; the new depth is a+1. Thus v's star contact can be joined to the constant uniform reservoir on u's orbit.

No such uniform orbit can coincide with any of the nonuniform v contact orbits: none of the latter has a surjective phase. Indeed, in the specific representative v, the sole a+3 is at the beginning, the sole 0 is at the end of the descending initial block, and the sole a+2 marker is immediately after that 0. Phase zero misses a+4. Any nonzero cut not yet shifting a+2 misses a+3 (the head has shifted). Once a+2 is shifted, the only 0 has also shifted and there is no original a+4 to shift into a 0. Every cut therefore misses some symbol. Translation preserves nonsurjectivity. In contrast u is surjective at its phase zero. All u orbits also are disjoint from nonfree x/y/w orbits by freeness invariance. If different u contacts coincide, both prescribe the same uniform reservoir. This gives a compact explicit family of nonconstant components with consistent paths to uniform surjective orbits; no enumeration of the middle words is necessary. The mutual connectivity of these uniform surjective seed orbits remains to be established.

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

The preceding family can be taken with one additional fixed symbol 1 in the first complete B block of x and y and w. This requires N≥2L+3 and leaves N−2L−3 arbitrary middle symbols. The support and all contact arguments are unchanged; the shifted prefix of v now has at least two occurrences of 2 (one from the original complete B block and one from the added 1). Replace one 2 in v by its sole missing symbol a+4 to obtain a surjective word u. Its edit difference is a+4−2 = a+2 ≡ −3 modulo K. The free star-contact lemma keeps the anchor a+1 fixed and adds the edit difference to depth a+4; the new depth is a+1. Explicitly rotate the edited position to the head, then translate both words by q=a+1 (so old head 2+q=a+3); the transfer cancels the deficit a+4 and the excess a+1. Thus v's star contact can be joined to the constant uniform reservoir on u's orbit.

No such uniform orbit can coincide with any of the nonuniform v contact orbits: none of the latter has a surjective phase. Indeed, in the specific representative v, the sole a+3 is at the beginning, the sole 0 is at the end of the descending initial block, and the sole a+2 marker is immediately after that 0. Phase zero misses a+4. Any nonzero cut not yet shifting a+2 misses a+3 (the head has shifted). Once a+2 is shifted, the only 0 has also shifted and there is no original a+4 to shift into a 0. Every cut therefore misses some symbol. Translation preserves nonsurjectivity. In contrast u is surjective at its phase zero. All u orbits also are disjoint from nonfree x/y/w orbits by freeness invariance. If different u contacts coincide, both prescribe the same uniform reservoir. This gives a compact explicit family of nonconstant components with consistent paths to uniform surjective orbits; no enumeration of the middle words is necessary. The mutual connectivity of these uniform surjective seed orbits remains to be established.

## 7. Connecting an exponential parametrized family into one safe subsystem

This construction handles a large **specified family** of isolated nonfree orbits, not every nonfree orbit. It gives a connected safe F-stable subsystem containing that family, with no enumeration of the middle words. It does not prove the closed-boundary or all-forced-coverage hypotheses of the generic terminal extension.

### 7a. A coherent surjective chart

Refine the prefix of x to

    x = (a,a,a−1,1,0,1,...,a) · T · (a,a−1,...,0).

Use y and w as before (replace just the first letter by b=a+2 and a+1 respectively); choose N>4K. Every proof in Sections 4–6 still holds because the first two letters and complete B blocks are preserved. In the free contact v, replace the shifted copy of the **fourth original prefix letter** (1→2) by a+4. This is the same edit and compatible star transition in Section 6, including the common translation q=a+1. The resulting uniform surjective u has the form

    u = P · U,
    P = (a+3,a−1,...,0,a+2,a+1,a,a+4),
    U ∈ B1^(N−K),  B1={1,...,a+1}.

The fixed length-K prefix P contains all K symbols exactly once. Every such chart word is surjective. No orbit contains two distinct chart words: for a cut j starting inside P but after its first symbol, the next K letters omit a+3 (absent from U). A K-window entirely inside U is nonsurjective. A cut near the end wrapping into the incremented prefix P+1 omits its last symbol a+4+1=0, which is also absent from U. Thus only j=0 has a surjective K-prefix; common translation must fix P pointwise, so is zero. This proves unique coherent representatives throughout the chart, regardless of U. The chart is disjoint from all nonfree gadget orbits and all star v-orbits because those latter orbits have no surjective phase.

### 7b. Tags separate the fixed star prescriptions

Reserve a field of K disjoint ordered pairs of coordinates of U, starting at tail index K (zero-based). There is room because N>4K. Initially fix all field pairs to (1,2) in the uniform u seed words. These positions lie in the shifted T portion, so the initial x templates can impose them by restricting exactly 2K of the otherwise arbitrary T symbols. With K fixed this is only a constant-size restriction. Let r be the sum of the whole chart word modulo K. Tag the seed via two edits on pair r: (1,2)→(2,2)→(2,1). The initial and final buffers are uniform. At the intermediate use any fixed anchor A and depth A+1. The exact star-contact lemma gives both compatible edges. Distinct r have distinct intermediate tags; if two seed words give the same intermediate chart word, unique chart orientation recovers their identical seed by undoing the tag edit. This proves no conflicting assignment. Baseline tags, portal intermediate tags, and completed tags (with exactly one second slot 1) are mutually disjoint.

For each r independently, consider **all** chart words with exactly the tag r just constructed, allowing every coordinate outside the field to be arbitrary in B1. Give each the constant star reservoir of anchor A and depth

    A + (sum(word) − r) mod K.

Any one-coordinate edit outside the fixed tag changes depth by exactly the edit difference, so by the generic star-contact lemma it provides a compatible equal-tail orbit join. This entire chart region is connected by edits: just change differing tail positions in sequence. Every word of checksum r has uniform reservoir, including all the tagged seeds in this region. Unique chart orientation guarantees one well-defined color per orbit. Regions for different tags are disjoint even if their words have the same checksum.

It remains to connect the K tag regions. The backbone below gives uniform chart endpoints W_r, one of each checksum r, whose entire tag field is all 2. Starting from W_r, replace its all2 field by tag r; the integer sum drops K, so the resulting tagged chart word still has checksum r and uniform reservoir. This is a word in the r-th connected tag region. Join it back to W_r by changing the other K−1 first slots from 1 to2, and finally changing the unique second slot 1 at pair r to2. This K-edit path has net difference K, hence reaches uniform again, using anchor A and depth determined by accumulated edit difference. Its interior tags retain the sole second slot 1 at pair r but have at least one extra first slot2, and so are distinct from all main tagged regions, and from the connecting paths of other r. All first-tag portal intermediates have no second slot1, so are also disjoint. Distinct paths of a fixed r are not needed (one endpoint suffices). Thus all tag regions connect consistently to their own backbone endpoints. All chart words used remain surjective, so these paths do not interfere with the nonuniform v contacts.

### 7c. A finite uniform backbone connecting all checksum levels

Write c=1, choose M=N−2K>2K, and start with the word

    P · 1^K · 2^M.

Slide the block P one position to the right at a time, across the following 1, for K−1 slides. Each slide moves that 1 across P from right to left using adjacent swaps. A swap of a symbol d≠1 with that surplus 1 is realized by two edits: first change the 1 to d, then change the old d to 1. Both intermediary and final words are surjective because there are multiple remaining 1s and no other symbol disappears. Give each actual swap endpoint uniform reservoir, and each one-edit intermediate the constant star with anchor A and depth A+(d−1) modulo K. By the generic star-contact lemma both edit edges are compatible. Swaps of identical letters require no move.

After s slides, the actual word is 1^s·P·1^(K−s)·2^M. Apply F^s to obtain the chart representative P·1^(K−s)·2^(M+s). Its checksum rises by one for each slide, so s=0,...,K−1 gives exactly one W_r per residue. Its tag field, starting at tail index K, is all2 as promised.

We verify that no orbit in this finite backbone receives inconsistent buffers, and that its nonuniform orbits are outside the whole P chart. Every raw intermediate has the form H·2^M with H of length 2K ending in 1: each slide leaves at least one unused terminal 1 in H, since only K−1 slides are performed. The suffix run of 2 has exactly length M>2K. A nonzero cut within H retains the long run of 2 unshifted but appends the incremented cut prefix; if the entire cut prefix consisted of 1, the terminal run becomes longer than M, and otherwise the terminal run has length less than M. No common translation alters run lengths. A cut in the giant run places its remaining unshifted 2s at the beginning and its shifted 3s at the end; the shifted copy of H ends in 2, so the final 3-run cannot extend to length M. A cut exactly before the giant run also has terminal run length at most 2K<M. Since any run originating in H alone has length at most 2K<M, only the zero cut can yield a suffix of length exactly M as in a raw backbone representative. The common translation must then fix 2. Thus orbit equality among raw backbone words implies raw word equality. All uniform raw words preserve the starting histogram; a star intermediate has exactly one fewer 1 and one more d, which uniquely identifies its gap d−1. Shared raw words therefore always have matching buffers.

At a star intermediate the local structure is

    1^s · P[:j] · d d · P[j+1:] · 1^(K−s−1) · 2^M,
    d=P[j]≠1.

A non-wrapping length-K window with all K symbols must include the exotic first P symbol a+3 and last P symbol a+4, absent outside the displayed P copy. If d is internal, this demands a window of length at least K+1, impossible. If d is the first or last P symbol, the only surjective K-window is one unaltered copy of P. Its translation must be zero to equal the chart P. In the last-symbol duplication case, an extra a+4 remains in the unshifted tail outside P; in the first-symbol duplication case an extra a+3 either remains unshifted outside P or wraps to a+4. These extra symbols are outside B1, so neither cut lies in the chart. Finally, a wrapping K-window consists of a terminal piece of 2^M and an incremented initial prefix of H of length at most K−1. That prefix cannot contain the last P symbol a+4 (its original index is at least K−1), so the K-window misses 0, since the terminal piece has only 2. A common translation cannot alter nonsurjectivity. This excludes all chart coincidences of nonuniform backbone orbits. Uniform backbone orbits may coincide with uniform chart endpoints harmlessly; in fact the same window argument shows that any chart representative of a uniform backbone word must come from a contiguous P block (the current 1 is at an endpoint of the sliding block), and has all2 tag field. It cannot collide with a nonuniform chart tag, since all2 field is used only for uniform endpoints.

This achieves globally coherent colors throughout the finite backbone and all exponential tagged chart regions: nonuniform backbone orbits lie outside the chart, all their words are surjective at some phase, hence cannot be v star orbits, and no backbone orbit is nonfree. All selected joins can now be made by any spanning tree of the compatible component graph, because the checked equal-tail swap primitive preserves validity under sequential merges. The resulting subsystem is connected, F-stable, fully buffer-safe, and contains each of the specified x/y/w orbit families, along with their free contacts. The number of unrestricted middle coordinates is N−2L−4−2K=N−4K+4, so for fixed K the family contains (K−4)^(N−4K+4) distinct x orbits and equally many y orbits. This is an explicit exponential-sized exception core represented by a constant-size formula plus a K-level backbone; a fully general construction still requires incorporating the other isolated and nonfree orbits and meeting boundary closure.

Small finite independent sanity checks of the backbone for K=6,...,12 (using M=3K, anchor 0) evaluated 51,73,99,129,163,201,243 distinct F-orbits respectively, with no conflicting color and no nonuniform backbone orbit in the P chart. These checks are supplementary; the preceding symbolic argument does not depend on them.

An additional small replay sampled 15 allowed middle words per alphabet, K=6,...,10, N=5K; generated each seed-to-tag path, its tagged chart path (edit differing positions directly), the tag-to-backbone path, and the full backbone. Canonical twisted-difference keys and exact constant star colors were checked for consistency at every step. Distinct orbit counts were 201,283,374,458,540; edit-edge counts 216,285,373,457,541, with no collision or failed contact profile. This is a finite sanity check, not the basis of the all-order proof.

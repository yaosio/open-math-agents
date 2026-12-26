# A two-bit cube removes the direct-star collisions for every residual K6 binary tail (N≥6)

Let L=N−1. After the widened insertion square, the residual binary tail T contains at least one zero and at most two ones after its first zero. Exclude the all-zero T temporarily (its unique-one original x requires a separate gadget). Every other residual has an **injective and conflict-free direct free-star attachment**, disjoint from the entire widened insertion family.

## Rule

Write T=P a b 0 1^j where the displayed 0 is its last zero, a,b are the two preceding bits, and j≤2. Because L≥5, there are at least two positions before the last zero, and |P|≥2−j. Change the bit chosen by the directed 2-cube cycle

    00 → 01 → 11 → 10 → 00

into marker4, i.e. select b when a=b, else a. There are two exceptional redirects at j=0:

- If P consists entirely of zeros and ab=10, change the first bit of P to4 instead. This protects the only 1.
- If P consists entirely of ones and ab=01, change the last bit of P to4 instead. This avoids a possible uniform H exit collision (the same marker would otherwise arise from the 01–11 edge).

P has length≥2 in both exceptional cases. Prefix/suffix boundaries and actual source tail are unambiguous.

The edited word v=(2,T') has one4, retains both0 and1 (a 0 after4 is guaranteed because the last0 is never edited), and is free: missing3 has witness2 before4, missing5 has witness4 before the last0. Using the uniform W=(2,T), the one-edit contact prescribes a constant star with gap4 if donor0 and gap3 if donor1, for arbitrary common anchor. The initial x/y pair joins W via the ordinary scheme.

## No raw color conflict

Every candidate target marker4 corresponds to an undirected edge of a binary cube on bits before the last zero. Regular choices are the four directed edges of a 2-cube oriented cyclically, with P fixed. No two vertices select the same undirected edge. Redirects select an edge changing a position of P, which no regular choice ever selects; redirects of the two types have different fixed ab, so cannot select the same raw edge either. Thus v is injective over residual sources. Moreover the only nontrivial twisted orientation ambiguity of the direct chart is the pair `(2,4,1,0^r)` and `(2,1^r,4,0)`, r≥2, from the earlier direct-chart proof. The former is impossible here: its marker first with j=0 cannot be chosen by the two-last-bit policy for L≥5, and the special10 redirect leaves a 0 after its marker (|P|≥2), not 1. The special01 redirect leaves a 1 before its marker. This also proves full periods (apart from trivial literal orientation) and prevents orbit-wise color conflicts.

## Separation from the widened insertion-square family

The direct-star pattern has both binary symbols, unique4, head2, and 0 after4. W10 can only coincide literally. It requires the initial prefix before marker4 to be all ones and at least three subsequent ones. This is impossible under the 2-cube rule: marker at b leaves at most j≤2 ones; marker at a leaves b+j. If b=1 and j=2 then ab=01, but that T has at least three ones after its first0 and is not residual. Redirects have j=0 and leave at most one 1 after marker. A 0 before marker rules out W10 as well. Other shifted-stage overlap possibilities are handled by the exact bounded-marker NFA product in `k6_residual_hypercube_overlap.py`, which encodes a *superset* of all allowed policy outputs (P min length 2−j, required bit in P for the j0 regular exceptions, and excludes ab=01 for j2). It includes both exceptional redirects. All 2436 comparisons found zero overlaps against seven nonordinary auxiliary square stage languages, at **all lengths**, with no raw-tail enumeration.

The preceding broader NFA (`k6_residual_marker_overlap.py`) showed exactly why the all-one-prefix j0 redirect is needed: wide H=(2,5,4,1,0^r) translated and cut at 1 gives `(2,1^r,4,1,0)`, attainable from original 01 vertex of that 2-cube. The other broad hits V1/V2 require N5, which is outside this theorem. The final exact policy language excludes every hit.

Finite controls N6..N15 reproduced the complete residual count minus one, with no color contradictions. The proof is the cube orientation and exact finite regular-language test, not the finite sample. Thus every ordinary binary source (except the single all-zero tail) has simultaneous local attachment to a free orbit for all N≥6: use widened insertion square for ≥3 ones after first0, 2-cube route otherwise. This does **not** prove connectivity between the different free exits, and does not cover non-binary source classes.

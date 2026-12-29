# Reconstruction for bounded-size switching-twin quotient

**Theorem (ordinary proof).** Suppose a graph on n>=5 vertices has r canonical switching-twin classes. If n>2r² (or n not divisible by4), it is switching-reconstructible. In particular for every fixed quotient size r, all sufficiently large blowups of that two-graph, with arbitrary class sizes/internal signs, reconstruct. This does not assume the quotient itself trivial or its automorphism group primitive, and does not resolve the full conjecture where r may grow linearly with n.

More refined condition: let h_τ and q_τ be size and number of canonical twin classes of any given type τ=(size,internal sign), treating singletons as one type. Then it suffices that m=n/2 satisfy both

    m > max_τ min(2q_τ, 2 floor(h_τ/2)),
    m > sum_τ sum_{j=1}^{q_τ} min(h_τ, 2j-1).

For the first bound one may use 2q_τ (power sums of squared values) alone, or the histogram interpolation degree 2 floor(h_τ/2) alone. This refinement can certify classes even when quotient size moderately large and the types vary.

## Reduction to invariant polynomials on quotient coordinates

For n not divisible by four invoke Stanley. For n=2m=4k>=8, suppose a collision. As before, take fixed Seidel matrix Q, signed permutation group Γ, orbit difference f pure Walsh degree m. Gauge the canonical twin classes so rows identical outside each class and internal offdiagonal uniform. Every Γ-element permutes classes of the same type and signs uniformly on each class (in the one-class trivial case use direct complete-bipartite argument). Its induced action H on class magnetizations s_B=∑_{i∈B} x_i is a subgroup of signed permutations preserving type. All ordinary permutations inside an individual class fix Q. Hence two sign vectors with H-equivalent magnetization vectors lie in the same Γ-orbit: lift the H element, then permute vertices within each class to match the counts. Conversely equivalence necessarily implies H-equivalence. Thus the two hypothetical distinct sign orbits correspond precisely to distinct H-orbits of magnetizations s,t.

Every H-invariant polynomial in the magnetizations of total degree <m lifts to a Γ-invariant polynomial of Walsh degree <m on the original signs. It is constant on the two orbits with the same value, by orthogonality to f. Our job is to separate the two H-orbits by a degree <m polynomial.

For each type τ, the power sums ∑_{B∈τ} s_B^(2j) for j=1..q_τ determine the multiset of squared magnetizations by Newton identities, using degree≤2q_τ. Alternatively, since |s_B| takes only floor(h_τ/2)+1 distinct nonnegative values, count each value by Lagrange interpolation in s_B², using degree≤2 floor(h_τ/2). Under the first threshold assumption these invariants coincide, so s and t lie in the same orbit of the full product K of signed permutation groups on type index sets. This larger finite orbit consists of all assignments of the known absolute magnitudes (multisets per type) with arbitrary signs.

## Low-degree separation by sequential interpolation

Fix a representative s in one H-orbit. Within each type, list its q coordinates in any fixed order. At the i-th coordinate (1-indexed), let V_i be the distinct signed values of the remaining entries of s in that type (include both ± for each magnitude), which has at most 2(q−i+1) elements, or at most h+1 by the magnetization alphabet. Define

    P_s(z)=product over all types and positions i of ∏_{v∈V_i, v!=s_i}(z_i−v)/(s_i−v).

On the full K-orbit, this is exactly the indicator of s. Indeed if z differs from s, in some type take its first differing position: the absolute magnitudes of its earlier matched positions have been used, so z_i belongs to V_i, and that factor vanishes. At s every factor equals one. The degree is at most ∑_τ∑_{j=1}^{q_τ} min(h_τ,2j−1) (and at most ∑ q_τ²≤r²). Average P_s over the finite group H. The result is exactly the constant 1/|H s| on H s and zero on every other H-orbit within the K-orbit, and is H-invariant as a polynomial on all R^r. Its degree obeys the same bound. If this bound is <m it separates s,t, contradiction.

For r>=2, r²≥2r, so n>2r² implies both thresholds. The one-class case is trivial. No finite graph enumeration needed. This proof works even when the quotient automorphism group is large or highly imprimitive; it uses only the exact class sizes, signed action, and ordinary orbit interpolation. It gives a practical sufficient test from the switching-twin partition alone. The full conjecture near twin-free graphs (r~n) remains beyond this method.

# A signed Boolean support with constant Walsh residue 2 and cap6 has size at most28

Ordinary elementary theorem. Let f:F2^d→{-1,0,1}, with support size s. Suppose every (unnormalized integer) Walsh coefficient W(u) is congruent to2 modulo4 and |W(u)|≤6. Then s≤28.

Proof. Every Walsh value is −6,−2,2,6. Its residue modulo8 is 2 or6. Define the sign epsilon(u)=+1 for residue2 and −1 for residue6. This is a quadratic phase: expand (u·x) as the XOR of its coordinate products in the identity W(u)=∑ f(x)(1−2(u·x)) modulo8. Terms of degree>=3 vanish modulo8. Since W(u)≡2 mod4, all linear coefficients of W modulo8 are divisible by4 (evaluate at each basis vector), and all quadratic coefficients are multiples of4. Hence epsilon=(-1)^q for a degree≤2 Boolean polynomial q (with constant included).

Let r be the even rank of q's polar bilinear form. Its Walsh transform is supported on an affine r-dimensional space, has magnitude 2^(d−r/2) there, and is zero elsewhere. Elementary proof: sum over the radical, whose contribution cancels except at compatible linear characters; on the nondegenerate alternating quotient, squaring the Gaussian sum gives 2^r, because each nonzero translation yields a nontrivial linear character.

Write B(u)=1 when |W(u)|=6. Then epsilon(u) W(u)=2−8 B(u). Parseval gives #{B=1}=2^d(s−4)/32, hence
  ∑ epsilon(u) W(u) = 2^d (3−s/4).
On the other hand by Walsh self-adjointness this equals ∑ f(x) widehat epsilon(x). Its magnitude is bounded by min(s,2^r) 2^(d−r/2). Consequently
  |3−s/4| ≤ min(s,2^r) 2^(−r/2).
Parseval gives s≤36, and W even implies s even. For each s=30,32,34,36 the right side maximized over even r is at most max(4,s/8), strictly smaller than s/4−3. (r≤4 gives at most 2^(r/2)≤4; r≥6 gives at most s/8.) Thus s≤28. No computer needed.

Application to A50 with a direction of multiplicity ten: the signed singleton function G on F2^9 has support30. Normalize its maximal absolute Walsh coefficient v by a shear. Parseval forces v≥6, cap14 by the two-sided residual theorem. If v=6 and projected centroid is nonzero, exactly half of its Walsh values are multiples of4 (magnitude≤4), half congruent2 modulo4 (magnitude≤6), so mean square≤26<30. If projected centroid zero, all Walsh values have residue2 modulo4 because Ghat(0)=6. The theorem excludes this case also. Thus v belongs to {8,10,12,14} for every multiplicity-ten direction, regardless of the affine rank of D. New universal spectral-configuration exclusion; no claim of global cap9.

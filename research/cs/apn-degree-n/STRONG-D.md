# Strong D-property of the multiplicative inverse and inverse Gold maps

**Status (28 December 2026):** Complete ordinary mathematical proofs, with small finite cases exactly enumerated. An independent helper verified the algebra, dimension and rank bounds, and independently checked the small finite fields. Neither full proof has been kernel-formalized in Lean. This is not a proof of the full-degree APN conjecture. We found these two related problems while investigating that conjecture, and found no later published proof in our literature search; this is not a priority claim.

Claude Carlet and Enrico Piccione, [On vectorial functions mapping strict affine subspaces of their domain into strict affine subspaces of their co-domain, and the strong D-property](https://eprint.iacr.org/2023/928), [published article (2024)](https://doi.org/10.3934/amc.2024025), ask in Conjectures 2 and 3 whether, in every odd dimension at least five, the multiplicative inverse and the compositional inverse of a Gold APN permutation have the strong D-property. Their [2024 correction](https://doi.org/10.3934/amc.2024032) specifically withdraws the claimed large-dimension Gold-inverse argument. The present proofs use different approaches: ordinary Kloosterman sums for the first problem, elementary quadratic rank for the second.

Let K=GF(2^N), q=2^N, with absolute trace Tr:K→GF(2). A map H:K→K has the strong D-property if every affine hyperplane A⊂K and every nonzero c∈K admit four distinct x_1,x_2,x_3,x_4∈A with sum zero and Σ H(x_i)=c. Including the zero value via repeated points yields the convention of the cited paper.

## Theorem 1: multiplicative inverse

Define I(0)=0 and I(x)=1/x for x≠0. Then I has the strong D-property for every N≥5 (in particular all odd N≥5). For N≥9 the following stronger statement holds: for **every** nonzero direction a in the parallel linear hyperplane of A, every nonzero c occurs on a four-point plane in A containing the direction a.

### Proof for N≥9

Fix A, a, c. The GF(2)-linear map L_a(x)=x²+ax has kernel {0,a}. Since a belongs to the direction space of A, B=L_a(A) is an affine subspace of dimension N−2. Every v∈B has exactly two preimages in A, an unordered pair {x,x+a}. If v≠0 then neither point is zero and
```
I(x)+I(x+a)=a/v.
```
Consider the affine codimension-two subspace C=1+(c/a)B. If z∈C and z⁻¹∈C, with z neither zero nor one, put
```
v=(a/c)(z+1),     w=(a/c)(z⁻¹+1).
```
Then v,w∈B and both are nonzero. They are distinct because z=z⁻¹ would give z²=1, hence z=1 in characteristic two. Their two preimage pairs are disjoint and have a common difference a. Their inverse-image sums add to
```
a/v+a/w = c/(z+1)+c/(z⁻¹+1)
         = c(1+z)/(z+1) = c.
```
It remains to produce such z.

### Affine inverse-intersection lemma

Let C be any affine GF(2)-subspace of K of codimension m. Write C=c₀+U, with U linear and U^⊥ its annihilator under the pairing (u,x)↦Tr(ux). The pairing is nondegenerate and |U^⊥|=2^m. With χ(z)=(-1)^Tr(z),
```
1_C(z)=2^{-m} Σ_{b∈U^⊥} χ(b(z+c₀)).
```
Multiply this expression for z and 1/z and sum over z≠0. The term with both frequencies zero contributes q−1. The 2(2^m−1) terms with exactly one frequency zero have inner sum −1 (inversion permutes K^×). Every term with both frequencies nonzero has an ordinary Kloosterman sum of absolute value at most 2√q. Signs from c₀ have absolute value one. Consequently
```
#{z≠0 : z∈C, 1/z∈C}
  ≥ [q−1−2(2^m−1)−2(2^m−1)²√q]/2^(2m).             (1)
```
For completeness, the ordinary Kloosterman bound here follows directly from the standard Hasse theorem for elliptic curves. For u,v≠0, count solutions to h²+h=uz+v/z for z≠0. Replacing h by Y=zh gives the projective cubic
```
Y² Z + X Y Z = u X³ + v X Z².
```
It is nonsingular over the algebraic closure: a singular point would have XZ=0 by the Y derivative. If X=0 and Z≠0, the equation forces Y=0 and the X derivative is vZ²≠0. If Z=0, the equation forces X=0, leaving [0:1:0], whose Z derivative is nonzero. Hence it is an elliptic curve with a rational point at infinity. The points with X/Z≠0 number q−1+Σ_{z≠0}χ(uz+v/z), since an Artin–Schreier equation has 1+χ(right-hand side) roots. Adding the unique affine point at X=0 and the point at infinity yields q+1+KloostermanSum. Hasse's |#E−(q+1)|≤2√q is exactly the needed bound. No extended Kloosterman sum or conjectural estimate is involved.

Apply (1) with m=2. The lower bound is (q−7−18√q)/16, which exceeds one at q=512 and increases thereafter. At most one counted z equals 1, so the construction above works. This proves the asserted fixed-direction result for all N≥9. More generally, for any affine subspace of codimension d with a nonzero parallel direction a, the same proof uses m=d+1 and works whenever the right side of (1) exceeds one. It supplies a quantitative witness count, rather than just existence. ∎

### Small dimensions

By scaling x↦αx, any hyperplane Tr(αx)=ε with α≠0 becomes Tr(x)=ε; the inverse map is scaled by α⁻¹ in normalized coordinates. Thus only ε=0,1 need checking. For each nonzero a with Tr(a)=0, form the set/list of inverse sums over pairs {x,x+a} wholly in A; XOR every two distinct pair sums, and take the union across directions. Distinct pairs of a given direction are disjoint, so this procedure is exact. Implemented in [source/inverse_strong_d.py](source/inverse_strong_d.py); see [log](logs/inverse_strong_d.log). For N=5,6,7,8, both ε cases cover respectively 31,63,127,255 nonzero targets (all); N=9 verifies the stronger fixed-direction statement as a control. N=3 and 4 fail (N=3 one nonzero color, N=4 trace-zero seven out of 15). The N=1 and 2 hyperplanes have fewer than four points. Thus the inverse strong D-property holds precisely for N≥5. The original odd-dimensional conjecture requires only the N=5 and 7 finite checks. Field moduli are independently checked by verifying the inverse of every nonzero element in the polynomial quotient.

## Theorem 2: compositional inverse of Gold

Let N≥5 be odd, gcd(i,N)=1, r=2^i, and P(x)=x^{r+1} on K. Then P is a permutation and its compositional inverse G has the strong D-property.

### Preparatory facts

Since N is odd and gcd(i,N)=1, gcd(2i,N)=1. Thus gcd(r²−1,q−1)=1 and consequently gcd(r+1,q−1)=1, proving that P permutes K. For a≠0 let
```
B_a(x)=a x^r+a^r x,  D_aP(x)=B_a(x)+a^(r+1),
λ_a=a^(-(r+1)).
```
The map B_a has kernel {0,a}: after dividing by a^(r+1), it becomes (x/a)^r+x/a whose only zeroes lie in GF(2) by gcd(i,N)=1. Moreover the trace of (x/a)^r+x/a is zero. By dimension,
```
H_a := image(D_aP) = {d∈K : Tr(λ_a d)=1}.
```
The mask a↦λ_a is a permutation of K^×.

For β≠0, the scalar Gold quadratic Q_β(x)=Tr(β x^(r+1)) has polar
```
B_β(x,y)=Tr(β(x^r y+x y^r)).
```
Its radical is the set of x satisfying β x^r+(β x)^(2^(N-i))=0, by nondegeneracy of the trace pairing. Raising to the r-th power gives β^r x^(r²)+βx=0. Exactly one nonzero x solves this equation since gcd(r²−1,q−1)=1. Hence each full polar form has rank N−1.

Two elementary linear-algebra facts used below:
1. Restricting a bilinear form to a subspace of codimension c lowers its rank by at most 2c (delete c rows and c columns from a matrix in an adapted basis).
2. For a GF(2)-quadratic Boolean function on an affine space of dimension d whose polar has rank R, the absolute normalized signed sum is either zero or 2^(−R/2). To see this, square the signed sum, substitute the difference of the two inputs, and use character orthogonality. Only differences in the polar radical contribute, each with sign ±1. In particular the absolute normalized signed sum is at most 2^(−R/2).

### Proof for odd N≥9

Fix the desired hyperplane A={z:Tr(α z)=ε}, α≠0, and a nonzero target c for the sum of four G-values. We seek four distinct preimages x,x+a,y,y+b in K such that their P-values lie in A and sum to zero, while their own sum is c.

Choose a with b=a+c, avoiding a=0, b=0, λ_a=α, and λ_b=α. These exclude at most four field elements. Since a≠b and λ is a permutation, λ_a,λ_b are distinct nonzero functionals. Consider
```
T = {d : Tr(λ_a d)=Tr(λ_b d)=1, Tr(α d)=0}.
```
It is nonempty: if the three masks are independent, the equations have rank three; otherwise α=λ_a+λ_b (the other dependencies were excluded), and the third equation follows from the first two. Thus T has dimension at least N−3. Write T=d₀+T₀, where T₀ is its parallel linear space.

Since T⊂H_a∩H_b, choose affine linear sections x(d),y(d) with D_aP(x(d))=d=D_bP(y(d)). For a direction e∈T₀, denote their linear parts by X(e), Y(e); then B_a(X(e))=B_b(Y(e))=e. We need
```
h_x(d)=Tr(α P(x(d)))=ε,
h_y(d)=Tr(α P(y(d)))=ε.                           (2)
```
Indeed the other two P-values then also have trace ε because Tr(αd)=0. The two pairs are disjoint: an overlap of their P-value pairs, which have the same sum d, would force the pairs to coincide, and injectivity of P would give a=b. Their four P-values sum to d+d=0, and their preimages sum to a+b=c. Thus (2) suffices.

The decisive step is to bound the polar ranks of the **three** quadratic functions h_x, h_y and h_x+h_y on T. The section image X(T₀) is a complement of <a> in B_a⁻¹(T₀), which has dimension dim(T₀)+1≥N−2. The vector a is in the radical of the restricted scalar Gold polar with coefficient α, because for e∈T₀,
```
B_α(a,X(e))=Tr(α B_a(X(e)))=Tr(αe)=0.
```
Thus restricting from B_a⁻¹(T₀) to its section complement does not change rank. By the rank bound for the ambient form, the polar rank of h_x is at least (N−1)−4=N−5. The same argument applies to h_y.

For the sum, put
```
t(e)=X(e)/a+Y(e)/b,      μ=λ_a+λ_b≠0.
```
We have t(e)^r+t(e)=μe, so t is injective on T₀. Direct substitution in the two scalar Gold polars gives, for e,f∈T₀,
```
polar(h_x)(e,f)=Tr(α(e X(f)/a + f X(e)/a)),
polar(h_y)(e,f)=Tr(α(e Y(f)/b + f Y(e)/b)).
```
Adding and using e=(t(e)^r+t(e))/μ yields
```
polar(h_x+h_y)(e,f)
 = Tr((α/μ)(t(e)^r t(f)+t(e)t(f)^r)).
```
This too is a restriction of an ordinary nonzero-coefficient Gold polar. The image t(T₀) complements <1> in the preimage of μ T₀ under z↦z^r+z. The preimage has dimension at least N−2, and 1 is in the restricted radical: its pairing with t(e) is Tr((α/μ)(t(e)^r+t(e)))=Tr(αe)=0. Therefore the polar rank of h_x+h_y is again at least N−5.

For odd N≥9 this lower bound is at least four. Each of the three normalized signed sums over T thus has absolute value ≤1/4 by fact 2. Expanding the two indicator conditions (2), the number of simultaneous solutions is at least
```
(|T|/4) (1 − 1/4 − 1/4 − 1/4) = |T|/16 > 0.
```
This proves the strong D-property of G for every odd N≥9, all i with gcd(i,N)=1, both ε, every α≠0 and target c≠0. The argument actually works for every allowed choice of a. The proof uses only elementary finite-field linear algebra and orthogonality; it does not use the disputed estimate in the 2024 correction. ∎

### Small dimensions

For N=5,7, scale the argument of G (also a monomial permutation) to reduce α to 1. For every i coprime to N and each ε, enumerate unequal pairs with the same input difference within the normalized trace hyperplane and XOR their G-value sums. The union contains all 31 or 127 nonzero colors respectively. [source/gold_inverse_strong_d.py](source/gold_inverse_strong_d.py), [log](logs/gold_inverse_strong_d.log). This covers every i=1..N−1 for N=5 and 7; i differing by N are identical. N=9 checked as a large-dimension control (i=1,2,4,5,7,8, both ε). For N=3 only one color occurs; the range in the theorem is sharp among odd N≥3.

## Consequence for the full-degree APN search

For either permutation family in the theorem's range, no restriction to a hyperplane followed by a quotient of output along a nonzero direction can be APN: the four-point plane whose sum is precisely that direction becomes a forbidden zero-sum affine plane in the quotient. This excludes two natural infinite construction families for seeking a full-degree APN example. It does not rule out a general full-degree APN map arising in other ways.

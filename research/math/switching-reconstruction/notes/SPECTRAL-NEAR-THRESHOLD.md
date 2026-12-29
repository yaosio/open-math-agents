# Improving the spectral-factor threshold by another full dimension

Ordinary mathematical proof, uses the strict second-weight exclusion for all n>=8 in `SECOND-WEIGHT.md`. No root solution claimed.

Let n=2m=4k>=8 and b(Q)=sum_{irreducible rational factors p of multiplicity one}(deg p−1) as in `SPECTRAL-FACTOR-CRITERION.md`. Then **b(Q)>=m−1 suffices for reconstructibility of every graph in the switching class of Q**, improving the threshold m. More generally the same statement holds at any order n>=8 at which second weight 3·2^(m−1) for a hypothetical collision has been excluded.

## 1. Linear parameterization of the entire moment fiber

Let x be a sign vector and let V_i be rational eigensummands. As already proved, every y with equal spectral moments projects to ±x_i on each simple irreducible summand, and into the repeated eigensummand W on the remaining D coordinates (D denotes its dimension, not a list of coordinate positions). Discard zero simple projections, leaving s active signs, and choose a set J of D coordinate functionals whose projection W→R^D is bijective. Thus for a choice ε∈{±1}^s and candidate y_J∈{±1}^D, the remaining component w∈W is uniquely obtained by inverting this projection on y_J−(∑ε_i x_i)_J. Consequently there is an injective real linear map T:R^(s+D)→R^n such that the union of hypothetical equal-deck sign-vector orbits is contained in T({±1}^(s+D))∩{±1}^n. Injectivity holds because the ε_i are uniquely recoverable from the orthogonal simple-factor summands (all x_i retained are nonzero), and y_J from coordinates J. If s+D<=m, prior theorem suffices. At threshold b(Q)=m−1, the only remaining case is s+D=m+1.

## 2. A nontrivial output coordinate cuts at least one quarter of parameter choices

If any output row of T has at least two nonzero coefficients a,b, condition on the other binary parameters. The four possible values are c+a+b, c+a−b, c−a+b, c−a−b. At most three can be in {−1,1}, because if all four were ±1 then the nonzero differences 2a and 2b force a,b∈{−1,1}; the two diagonally opposite corners then have difference 4 or −4, impossible. Thus only <=3·2^(m−1) valid sign vectors can occur. Any output row with all zero coefficients, or with one coefficient not ±1, instead makes the sign-vector fiber empty. By exclusion of minimum and second weight, the nontrivial-row case is impossible for a collision at n>=8.

Hence all output rows must contain exactly one nonzero coefficient ±1. Injectivity implies that each of the m+1 parameter indices occurs in some row. After sign gauge/relabeling, T's image on sign vectors is the full grouped cube of m+1 independent signs on nonempty disjoint coordinate groups, constant within each group. The orbit difference f vanishes off this grouped cube.

## 3. Pure Walsh level forces groups to be singles or pairs

For a coordinate group of size l, let z be its common sign on the grouped cube. The two functions equal to 1 or z on the group's all-equal inputs and zero otherwise are the even and odd sums, respectively, of all coordinate Walsh monomials, each with the same nonzero coefficient 2^(1-l). For example for l=2, the functions are (1+x_1x_2)/2 and (x_1+x_2)/2. This identity follows by evaluating products ∏(1±x_i).

Expand the restriction of f to grouped inputs in the usual Walsh basis on the m+1 group variables; extension by zero yields tensor products of these group functions. Distinct group-Walsh patterns have disjoint ordinary Walsh supports, distinguished by parity of the selected coordinates in each group. If l>=3, either parity has subsets of two different sizes, so any nonzero group-Walsh coefficient would yield two distinct ordinary Walsh levels, contradiction to pure level m. Thus all groups have size1 or2; for each pair, only the odd group factor is permitted, since its even factor has levels0,2.

There are n=2m coordinates and m+1 groups, hence exactly m−1 pairs and two singleton groups. Every nonzero group-Walsh coefficient must select all pairs and one singleton to achieve level m. Therefore f on the grouped cube is a nonzero multiple of the product of pair signs times a linear form a z_1 + b z_2 on the singleton signs. If a=±b≠0, support size =2^m, already excluded. In every other nonzero case the form never vanishes on the singleton cube, so support equals the entire grouped cube.

But the quadratic energy y^T Q y is constant through the support for a same-deck collision. On the full grouped cube its coefficient of z_1 z_2 for the two singleton groups is exactly 2Q_{uv}∈{−2,2}, which cannot be zero. Sign gauge preserves absolute nonzero entries. Contradiction.

Combining all cases proves the new spectral threshold m−1 whenever second support weight is excluded. This proof is entirely linear/Boolean aside from the earlier global orbit-support theorem. For instance, a characteristic polynomial with an irreducible factor of degree exactly n/2 may now suffice when it occurs once (its contribution is n/2−1), whereas the previous simple corollary required degree>n/2. A degree n/2 factor of multiplicity two contributes nothing, so the multiplicity qualification matters.

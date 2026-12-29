# A projective invariant explains the residual-cover failures

For any finite field F_q and projective line X=P¹(F_q), choose representatives v_x=(x,1) for finite x and v_∞=(1,0). For a derangement p of X define

    D(p) = ∏_{x∈X} det(v_x,v_{p(x)}) ∈ F_q^×.

**D is invariant under conjugation by PGL(2,q).** For an invertible matrix g, write g v_x=c_x v_{gx}. Then
D(gpg⁻¹)=D(p) det(g)^(q+1)/(∏_x c_x)^2.
For translation, determinant and every c_x equal 1. For scaling by a, the only nontrivial c_x is a at infinity, and the factor a^(q−1) equals 1. For inversion x→1/x, determinant is −1 and ∏ c_x=∏_{x∈F_q^×}x=−1 (also true in characteristic two), so its factor is 1. These three types generate all projective transformations, by the elementary Möbius formula. Hence D is invariant.

**Every perfect set B satisfies ∏_{p∈B}D(p)=1.** Its directed cells cover all (x,y), x≠y, exactly once. For each finite x the product over finite y≠x of x−y is −1; multiplying over q such x gives (−1)^q. The factors involving infinity contribute another (−1)^q. Their product is 1.

For q=9, use the generator 4 of F₉^× with powers encoded [1,4,6,7,2,8,3,5]. Write χ(p)=log_4 D(p) modulo8, with field operations exact. χ is constant on PGL and PSL conjugation orbits. For an orbit-block with stabilizer K and row H-orbit types i having centralizers z_i, the weighted sum ∑_i (|K|/z_i)χ_i must be zero mod8. In particular for a generic block (K=1) the nine distinct generic labels must sum to zero mod8. Therefore if all exceptional types have been covered, an unweighted sum of χ over *remaining* generic orbit IDs must vanish mod8 before any generic cover is possible.

This gives a rigorous, instant obstruction which was absent from the initial search. Exact replay of the archived PSL special coverage leaves 3447 generic orbits with sum 3 mod8. The 450-representative PSL near-cover leaves 9 generic orbits also summing to 3 mod8. The first fully special-covered PGL certificate after its fixed-free-involution parity repair leaves 1350 generic types with sum 2 mod8. Thus none of these particular reserved-block choices can be completed by generic invariant blocks; even releasing arbitrary generic blocks preserves the same residue defect.

All 5078 sampled PGL blocks in the 27-orbit residual union, and all blocks in the sampled 36-orbit pools examined, obey this invariant. The failed searches were stuck at a genuine modular obstruction, not inadequate compute. The residue test is just a sum of orbit labels. Change an appropriate exceptional block (for example, a singleton with a K-conjugate size-eight generic orbit) to change the *unweighted* generic residue sum by the necessary amount; a weighted residue remains zero automatically. This is a search shortcut and a general necessary condition for PGL-invariant perfect partitions. It does not prove all partitions impossible or establish sufficiency.

Independent exact implementation: source/projective_invariant.py. It reads full conjugacy orbit ranks, validates the row residue of every saved block, and checks the budget of the unused generic labels. The mathematical proof applies to every finite field, not just the enumerated q=9 case.

## Direct proof via normalization factors

For M=((a,b),(c,d)), the product of all λ_x is det M. If c=0 the q finite factors are d and the infinity factor a, so the product is a d^q=ad. If c≠0 the q−1 nonpole finite denominators run through F_q^× and multiply to −1; the pole numerator is −det(M)/c and the infinity factor is c. Multiplying gives det M. Thus the conjugation factor is det(M)^(q−1)=1, directly for every matrix.

## Residue repair at q=9

The fifth high-reserved K8 block (zero-based index5) used generic orbit 1147 (χ=2) alongside orbit702. The helper found a replacement with generic orbit271 (χ=4) and the same exceptional orbit702, in 0.33s using a targeted cell-orbit transversal. The reserved blocks still cover all exceptional orbits and 380 generic orbits; the 1350 unused generic types now sum to zero mod8. This repairs the actual obstruction while keeping the group and coverage structure intact. See pgl-special-balanced.txt and the exact invariant checker.

# Rank-two involutions: one tight population case remains for fixed-point actions

Let a hypothetical A50 be invariant under a rank-two involution fixing a point. Conjugate linearly to (u,h,y)->(u+y,h,y), u,y in F2^2, h in F2^6. Layer y=0 has a fixed points, each of three other layers is b_i pairs (2b_i points), a+2sum b_i=50. Since all hyperplane splits have min>=17, each pair of layer populations has sum>=18 (even). Pair multiplicity bounds b_i<=12. For every nonzero z (third layer label) the cross capacity 2 a b_z+4 b_i b_j>=256. Within y difference zero, the fixed layer provides at most C(a,2) directions; each pair of blocks in the same nonzero layer supplies at most two distinct differences; individual blocks in that layer contribute only their one direction. Thus C(a,2)+sum [2 C(b_i,2)+1_{b_i>0}]>=255. Direct integer enumeration leaves exactly:
  a20 with sorted b=(3,6,6), (4,5,6);
  a22 with b=(4,5,5).
The first has internal surplus4, the second exact surplus0, the third surplus31.

Known maximum Sidon size in F2^8 is18 (Ingo Czerwinski and Alexander Pott, Sidon sets, sum-free sets and linear codes, Advances in Mathematics of Communications, DOI 10.3934/amc.2023054, arXiv:2304.07906; dimension8 maximum table). Any two distinct affine planes in a point set force at least six unordered-pair excess units: each plane has three doubled directions. If the direction planes are different, their nonzero direction sets have at most one common direction, and that one is represented by at least three distinct pairs, yielding at least two excess units; four other directions each yield one. If direction planes equal, distinct affine planes are disjoint and all three directions have at least four pairs, yielding nine excess. Therefore a20 fixed layer with excess<=4 has at most a single plane, and deleting one vertex from it (or none if Sidon) leaves at least19 Sidon points, contradicting the known maximum. Both a20 cases are excluded. Only a22,b4,5,5 remains under a fixed point. Fixed-free affine rank-two involutions were not addressed by this calculation.

## Remaining fixed-point case now excluded

In a=22,b=(4,5,5), let V be the affine span of the four block labels of the b4 layer in H=F2^6 (translate it to origin), dimension v=1..3 since a fibre has at most two blocks. Project H/V, dimension d=6-v. Let F, alpha, beta projected counts of fixed points (22) and two b5 layers. Other layer is 4δ0. For a nontrivial quotient character annihilating V, the ambient Y2 Walsh choices imply
 |Fhat+8|+2|alphahat+betahat|<=16,
 |Fhat-8|+2|alphahat-betahat|<=16.
Adding yields max(|alphahat|,|betahat|)<=4, hence <=3 (odd). Alpha and beta have full affine span: a nonzero constant character would have magnitude5. Thus d<=4, v>=2.

Let L=2^v. Necessary cross-capacities for the three nonzero Y differences are
 2F+alpha*beta>=L; F*alpha+8beta>=2L; F*beta+8alpha>=2L.
The first has total excess 5 over 64. Hence alpha*beta modulo2 has support<=5, and each F cell has explicit lower bound max(0,ceil((L-(alpha*beta))/2)). Enumerate remaining F mass (at most2). Also projected same-Y capacities as in preceding proof: for any nonzero projected q, F unordered pair count +2*(alpha unordered pair count + beta unordered pair count)>=4L; at q0 add twice the six D4 block pairs plus three possible individual-block directions, requiring >=4L-1.

v=2: normalize alpha to affine 5-simplex in four dimensions; 2,688 full-rank beta multisets, 688 pass parity/lower-F bounds, 2,848 F profiles, NONE. Independent NumPy verifier agrees.
v=3: 280 full-rank multisets of five in dimension3 each for alpha and beta; 78,400 pairs, 491,904 F profiles pass enumeration to detailed check, 4,480 detailed survivors. Complete GL3 and independent translations (F shifts by the sum), layer-swap orbits yield just two profiles, alpha=beta=(0,0,0,1,1,1,1,1), with F=(2,2,2,2,3,3,3,5) or (2,2,2,2,3,3,4,4). Independent verifier instead normalizes alpha's two possible affine shapes and checks all 80 survivors directly. All have a cell where F is odd and first cross excess is zero.

As four D4 labels have affine rank3, choose a further linear character splitting them 3/1. The two new cross capacities at a projected cell then equal F+2x+2p and 3F-2x+2q, where x is the mass of one F half and p,q are cross counts of alpha,beta halves. Both have F parity, yet must be >=8 (new L=4). If F is odd and old excess is zero, their sum =16, but each odd integer must be >=9. Contradiction. All independent survivors have just such a tight odd cell. Thus v=3 impossible too. No fixed-point rank2 action survives.

## Fixed-free rank2,3,4 actions impossible by a shared count

For a fixed-free affine involution with rank r of the linear departure N, its translation c lies in ker N outside im N. Choose a linear functional psi with psi(c)=1 and psi(im N)=0; every orbit pair crosses psi. Let b_y be the number of two-point blocks in each of the 2^r quotient layers y determined by N. Mass sum b=25. The actual Walsh coefficients on the quotient equal twice b-hat; global cap16 and odd mass imply |b-hat|<=7 for all nontrivial characters. Parseval gives sum b_y² <= [625+49*(2^r-1)]/2^r.
In y-difference zero, psi-difference zero, the two same-side pairs from any two blocks of the same layer yield an identical direction (their displacements are equal). So only sum C(b_y,2) available directions for the entire (9-r)-dimensional intersection: require sum b_y²>=2^(10-r)+23. The upper bounds for r=2,3,4 are 193,121,85 and required minima 279,151,87, contradictions. r=0,1 already excluded by max multiplicity. r=5 cannot be fixed-free since ker N=im N. Hence all fixed-free affine involutions impossible.

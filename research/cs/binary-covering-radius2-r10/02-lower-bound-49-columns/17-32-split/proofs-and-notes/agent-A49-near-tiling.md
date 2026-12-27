# A49 split 17/32 is an exact near-tiling, with an eight-plane alternative

Ordinary exact necessary restriction, not a contradiction yet. Suppose |A_total|=49 in F2^10 is a difference basis, translate by XOR to normalize centroid0 (odd cardinality). Pick hyperplane split 17/32, identify odd side X size17 and even side Y size32 with subsets of H=F2^9 by translating even side to H. Let convolution M=X*Y, baseline J=all-ones function on H. Every sum in outside hyperplane must occur, so M=J+e, e≥0, total e=32.

## 1. Excess e is binary

Work first in group algebra over F2. Since X odd, indicator X squares to δ0 (all nonzero off-diagonal ordered terms cancel). Multiplying M=J+e by X gives Y=J+X*e mod2. If h=wt(e mod2), then support of X*e mod2 has exactly 512−32=480 entries, so 17h≥480. Since h even (total e32 even) and h≤32, h=30 or32.

If h30, either 30 entries e1 plus one e2, or 29 entries e1 plus one e3, since total32. Then Σ C(M,2) =33 or35, both odd. But cross-collision count equals 2Σ_{g≠0} m_X(g)m_Y(g): each choice of one pair in X and one in Y with same nonzero difference yields exactly two unordered pairs of equal crossing sums. Thus even, contradiction. Hence h32 and e indicator of a 32-element set E.

## 2. Excess is a translate of Y

For each nontrivial character λ on H, Ehat(λ)=Xhat(λ)Yhat(λ). Since |X|17 odd, |Xhat|≥1. E and Y each have 32 points, so equal Fourier square sums, including trivial coefficient. Therefore Xhat(λ)²=1 whenever Yhat(λ)≠0. If s=XOR X, then Xhat≡17−2λ(s) mod4, forcing Xhat=(-1)^λ(s) whenever Yhat nonzero. Thus Ehat=(-1)^λ(s)Yhat including trivial λ, i.e. E=Y+s. Translate X by s to X' (centroid0), so exact integer convolution

    X'*Y = J+Y.

All difference supports within each side unchanged; cross coverage still complete.

## 3. Two exact alternatives

If 0∈X', then X''=X'\{0} size16 tiles H exactly with Y (X''*Y=J). By Östergård–Vardy's full-rank tiling theorem in dimension9 (DOI 10.1137/S0895480104435804), at least one factor has deficient affine rank. Y cannot: a nontrivial character constant on Y would have |Yhat|32 and X'hat=1, giving ambient Walsh abs≥31, above global ≤17. Thus X'' has deficient affine rank, remains nonflat by no-affine4flat theorem. This alternative is not excluded here.

If 0∉X', regard its 17 nonzero elements as Cayley graph directions in H. Each vertex of Y has exactly two neighbors in Y, every vertex outside Y exactly one. If x∈Y neighbors x+a,x+b via distinct a,b∈X', then x+a+b has those same two neighbors in Y, hence lies in Y. All four are distinct, giving an induced cycle of length4; degree2 means each component exactly this cycle. Thus Y partitions into eight affine2-planes, with each component edge directions a,b∈X', diagonal g=a+b.

The cross-collision identity gives Σ m_X'(g)m_Y(g)=16, since all32 excess are simple. Every component diagonal uses an X' pair and contributes two Y pairs; counting all eight components exhausts this budget. In particular every overlap direction of X'+X' and Y+Y is a component diagonal, and any Y pairs at that direction are only the assigned diagonal pairs (no extra). Each used edge direction a∈X' is NOT in X'+X': if it were, the two edge pairs in its component would contribute extra positive terms beyond the sixteen diagonal pairs, even if the direction also happens to be a diagonal elsewhere. Consequently every zero-sum triple within X' consists only of unused edge generators. Conversely, if a∈X' unused then a∉Y+Y, so it must lie in X'+X' by coverage within H, and its representing pair forms a zero-sum triple of unused generators. There are at most16 used generator directions among eight components, so at least one unused, necessarily ≥3 by its triple. Finally Y's centroid zero automatically (union eight planes), hence original s=XOR X=XOR Y=0 in this alternative (original total normalized centroid0 and translating even Y into H did not change its XOR).

Both alternatives are rigorously forced. No exclusion of them yet; in particular the published full-rank tiling theorem alone does not exclude the first, as X'' may have deficient affine rank. No unrestricted A49 impossibility claimed.

## 4. Conditional elimination of exact-tiling alternative if |W|17 excluded

Assume another argument excludes all ambient |W|17 (i.e. no 16/33 split). In the 0∈X' alternative, Rédei dim9 forces X'' deficient affine rank (Y full rank as above). Any nonzero λ constant on X'' with value0 implies X'hat=17 and Yhat=0, forbidden. Thus the annihilator of the affine difference span has dimension exactly1: if ≥2, two independent chars must both constant1, their sum constant0. Therefore X'' lies in λ=1 hyperplane with full affine rank8 there.

The tiling X''+Y splits into two tilings in λ-kernel H8 (each Y-half has exactly16 points from capacity), each with X'' translated into H8. Rédei in dimension8 implies both Y-halves deficient affine rank. Let μ be a nontrivial H8-character constant on first Y-half; its coefficient magnitude16. The tiling Fourier relation forces X'' coefficient0 at both ambient extensions μ and μ+λ. Consequently X' coefficient1 at both. The Y coefficients at these two extensions are sum/difference of the two half coefficients, at least one magnitude≥16. Ambient Walsh magnitude max |X'hat±Yhat| then ≥17. Contradiction. Thus once 16/33 is excluded, only the induced eight-plane alternative remains.

## 5. 19/30 and universal parity (minor observations)

Odd 19-side X and even30-side Y give excess mass58, parity inverse forces h=wt(e mod2)≥ceil(482/19)=26. Rectangle collision identity again forces ΣC(1+e,2) even. Unlike 17/32, these do not force binary excess or equal cardinalities, so the near-tiling Parseval argument fails.

For global centroid-zero A49 with even evaluation weights w, define excess multiset e_g=m_g−1 of total153. Its evaluation weight at the same character satisfies w_e=−512+49w−w². Thus w_e+w=−512+50w−w² is divisible8 when w is even. The two-block augmented code of length202 (49 original positions plus153 excess multiplicities) is triply even. This is necessary algebraic structure only; no contradiction derived here.

## 6. Eight-plane alternative excluded, conditionally only assuming no |W|17

In fact after the exact near-tiling X'*Y=J+Y, it suffices to prove this branch impossible without even using its eight-plane decomposition beyond centroid Y=0. Assume 0∉X', and no |W_A|17 (as in section4). Then X' spans H linearly: otherwise some nontrivial λ has X'hat17, Yhat=0 by near-tiling, giving ambient Walsh17. Its centroid is0, so q(t)=wt_X'(t)/2 mod2 is quadratic on H* dimension9. Since Yhat(t)≠0 implies X'hat(t)=1 for nontrivial t, it also implies wt_X'=8 and q=0. Thus Yhat vanishes on q^{-1}(1).

Total pair redundancy permitted **inside the two H fibers** is only E_total−E_cross=153−32=121. In particular Y alone (496 unordered pairs) has ≤121 redundant pairs, requiring ≥375 distinct nonzero differences (not merely 391; 375 is the valid weaker bound). If we partition Y into fibers under any quotient of H, redundant-pair counts obtained within individual fiber pairs and all internal pairs may be summed, since union across those sets can only further reduce distinct support. We show Y necessarily exceeds121 redundant pairs for every possible nonzero q; q=0 impossible too.

q=0 would give a doubly-even binary evaluation code of length17 dimension9 (X' full span), hence self-orthogonal for ordinary nondegenerate inner product on F2^17, impossible dimension9>floor(17/2)=8.

### Balanced q (q nonzero on its polar radical)

There exists z in radical with q(z)=1, so q(t+z)=q(t)+1 all t. Therefore Yhat(t)Yhat(t+z)=0 for all t, as at least one lies in q1. Inverting product Fourier gives

    Σ_x 1_Y(x)(−1)^z(x)1_Y(x+g)=0    for every g∈H.

At g=0 this says z cuts Y into two 16-point halves. For g≠0 in z-kernel, it says their internal unordered pair multiplicities are identical. Thus internal pair total240 covers ≤120 distinct differences, redundancy≥120. Any one nonzero difference shared by the halves (certainly exists) gives four cross pairs with only two distinct differences, redundancy≥2 in opposite coset. Total ≥122, contradiction.

### Nonbalanced nonzero q, rank 2r (r=1..4)

q zero on radical R, induces nondegenerate quadratic form in quotient H*/R dimension2r, identified with characters of K=R^⊥ size2^(2r). For every anisotropic character u in K*, all characters in u+R have Yhat=0. Fourier inversion on H/K thus says each actual Y-fiber X⊂K has Xhat(u)=0 for every anisotropic u.

Let U={u:q(u)=1}. In hyperbolic case |U|=2^(2r−1)−2^(r−1); in elliptic case plus 2^(r−1). For nonzero y∈K, the character sum Uhat(y)=±2^(r−1) (standard elementary quadratic Gauss sum, product over symplectic pairs). Thus any nonempty fiber X of size n satisfies local energy

    0 = Σ_{u∈U} |Xhat(u)|²
      ≥ |U|n−2^r binom(n,2).

Consequently n≥2^r (hyperbolic), n≥2^r+2 (elliptic). Hyperbolic equality n=2^r requires every pair difference y of X to have Uhat(y)=−2^(r−1), equivalently q^*(y)=0 for the dual hyperbolic form. Translating X to contain0, every element and every pair sum singular; polar form vanishes pairwise, so its span totally singular dimension≤r. Since |X|=2^r, it is a full affine maximal totally singular r-flat.

**Elliptic:** rank2 has K size4 and every nonempty fiber size≥4, hence eight full4 fibers and difference support≤3+28·4=115. Rank4 has K size16 and ≤5 fibers, diff support≤15+10·16=175. Rank6 has K size64 and ≤3 fibers, diff support≤63+3·64=255. Rank8 has K size256 and only one fiber, contradicting full affine rank of Y. All impossible.

**Hyperbolic rank2:** K size4, U singleton. Its vanishing coefficient makes each Y-fiber balanced under u, so nonempty size2 or4, double direction only two possible u-eval1 vectors. Let a,b count doubles by direction, c count full4 fibers; a+b+2c=16. Double-double pairs of fibers with equal direction generate waste2; full-double waste4; full-full waste12. Internal pairs count a+b+6c, distinct internals≤3 (≤2 if c0). Therefore Y redundant pairs at least

    2(C(a,2)+C(b,2))+4c(a+b)+12C(c,2)+a+b+6c−(3 if c>0 else min(2,a+b)).

Exact arithmetic over 0≤c≤8, a+b=16−2c gives min126 (a=b=8,c0), contradiction. Reproducer agent-a49-17-quadratic-small.py.

**Hyperbolic rank4:** K size16, ≥4 size per nonempty fiber, at most eight. If ≤7 fibers, difference support≤15+21·16=351, below375. Thus exactly8 size4 fibers, all affine maximal singular 2-flats by equality above. Six possible direction subspaces explicitly enumerated from U={3,7,11,12,13,14}: all independent pairs of 4D vectors whose span annihilates U in character-sum sense (i.e. Walsh zero at all U). For every multiset of eight of these six directions (1,287 possibilities), cross waste per distinct fiber pair i,j is 16−|L_i+L_j|, internal waste48−|∪(L_i\0)|. Minimum sum123, contradiction. Exact tiny script as above, no search over original Y.

**Hyperbolic rank6:** K size64, ≥8 size per fiber. If ≤3 fibers, support≤63+3·64=255. Otherwise four size8 fibers, each affine maximal singular3-flat. Among four maximal singular direction 3-subspaces, at least two pairs intersect nontrivially. Indeed no three pairwise disjoint: identify two disjoint ones with complementary coordinate isotropic spaces; a third disjoint from both would be graph of invertible 3×3 alternating matrix (singularity gives alternating form), impossible in odd dimension. Thus graph of disjoint pairs triangle-free on four vertices, ≤4 edges, hence ≥2 intersecting pairs. Each intersecting pair incurs waste≥32 (64 pairs, sumset≤32); internal pairs112 cover at most28 nonzero directions (four planes ×7), waste≥84. Total waste≥148, contradiction.

**Hyperbolic rank8:** K size256, ≥16 size per fiber. If only one fiber, Y deficient affine rank. If two, each exactly16, affine maximal singular4-flat, forbidden by independent no-affine4flat theorem (valid for any A49 by augmentation to A50). Thus impossible.

All quadratic cases are exhausted. Under absence of |W|17 (16/33 split), both alternatives of 17/32 are excluded, so 17/32 itself cannot occur. This is conditional, not standalone exclusion while 16/33 remains unresolved.

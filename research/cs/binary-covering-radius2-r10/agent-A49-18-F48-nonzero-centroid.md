# Partial F48 restriction for 18/31 split with nonzero even-side centroid

Scope: assume B18,T31 ⊂H=F2^9, cross coverage B*T=J+e mass excess46, cap13, s=XOR B nonzero and T independently translated to XOR0. Let T'=T+δ0, F=B+e. On characters annihilating s, |Fhat|48 arises precisely |Bhat|6, T'hat8 as in prior qTzero note. This note concerns such extreme characters only; no closure of all qT≠0 or all 18/31 cases.

Translate B to make that Bhat=+6. Split by this character, with K=F2^8 its kernel. B layers 12/6, T layers19/12, T' layers20/12. Nonzero output layer cross equation B12*T12+B6*T19=J_K+E with excess mass2. E consists of two distinct points: otherwise three representations at one output, two from same block pair, imply a second duplicate output via crossed pairs, exceeding total2.

Let d=XOR B6 and c=XOR T12=XOR T'20 (full T'=centroid0). For each nontrivial internal λ, a,b,u,v are respective Fourier sums of B12,B6,T'20,T'12. Same tuple bounds as prior F48 proof except a±b≡2−2λ(s) mod4. Exact finite enumeration script gives 86 tuple possibilities on ann(s), 119 on anti-s. For both, Ehat=a*v+b*(u−1)≡b mod4, so XOR E=d≠0. On ann(s), b=0 implies u≡0 mod4 (λ(c)=0), |b|4 implies u≡2 mod4 (λ(c)=1). On anti-s, |b|4 is impossible. For |b|6 on ann(s), λc=0 forces |u|4; λc=1 gives |u|2. For |b|6 on anti-s, λc=0 forces u=0 and λc=1 gives |u|2.

For λ(d)=1, b divisible4 hence only 0 or±4. Therefore |b|4 iff λ(s)=0 and λ(c)=1 on this anti-d halfspace. If d=s, B6 invariant by d (all anti-d Fourier zero). If d≠s, Parseval on anti-d says total squared b =128(6−2m_B6(d))≤768. If c=d or d+s, condition would give 64*16=1024, impossible. If c=0 or s, all vanish, so B6 invariant by d. If c independent of s,d, exactly32 characters give16, so m_B6(d)=1. Remaining four singleton points in B6 have XOR0, form affine2plane. Its direction P is characterized by |b|4 on anti-d iff λ annihilates P (the pair cancels, plane either sums ±4 or0). Comparing this set with λ(s)=0,λ(d)=λ(c)=1 gives P=span(s,d+c): the affine set of chars is the same, so their affine direction annihilator is span(s,d,c), and P lies therein and consists of its vectors evaluated0 by the same fixed pattern.

## Periodic B6

B6 consists of three d-pairs, so affine direction V dimension3. Project small cross equation to K/V size32; B6 projects to weight6 at one point, E to weight2 at one point (its direction d∈V). Thus every projected T19 coefficient≤floor((8+2)/6)=1. Adding δ0, projected T'20 norm²≤22.

For any λ annihilating V nontrivial, |b|6 and the exact u magnitudes given above. If s∈V, c∈V would give all31 |u|4 → norm28, contradiction; c∉V gives15 |u|4 and16 |u|2 →norm22, unresolved. If s∉V and c independent of s moduloV, counts of |u| are 7 of4,16 of2,8 of0 → norm18, below total mass20 impossible. Thus c modV=0 or s, with norms20 or22 respectively, unresolved.

## Nonperiodic B6

B6=d-pair {p,p+d} plus affine plane direction P=span(s,d+c). Over GF2 group algebra on K, use augmentation basis Y_i=1+g_i. Degree1 of B12=s+d, T12=c, B6=d, T19=c. T19 has odd size, other three even. Taking degree2 of small cross equation gives

    E₂=B6₂ + (s+d)∧c + d∧c = B6₂+s∧c.

A pair of difference d based at p has degree2 component p∧d plus a universal degree2 component of {0,d}; that universal component cancels when comparing pairs of same d. An affine plane with direction span(s,d+c) has degree2 component s∧(d+c), independent translation. Hence E is precisely d-pair {p+s,p+s+d}: difference of degree2 pair components equals s∧d, which determines translation modulo span(d).

Affine direction V of B6 contains d,s,c (independent) and has rank3 or4 (pair direction, plane directions, and one connector). If rank3, project as in periodic case; E projection same coset as B6 since s∈V. All λ annihilating V also annihilate s,c, thus |u|4 for all31, norm28 contradicting ≤22. If rank4, quotient size16, E projects at same location as B6, baseline16; each projected T19 coefficient ≤2 except at0≤3. T'20 projection nontriv Fourier ±4 on 15 chars, squared norm40, autocorrelation24 at each nonzero shift. No contradiction derived for rank4 yet.

These are exact restrictions, not complete F48 exclusion in nonzero centroid case.

## Scope of already proved qTzero closure

The proof in agent-A49-18-qTzero-nonzero-centroid.md only uses q_T=0 on ann(s), i.e. projected odd-side quadratic zero. Thus it also excludes global nonzero q_T vanishing on that hyperplane. 

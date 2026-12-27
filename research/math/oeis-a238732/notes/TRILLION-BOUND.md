# Width >=282 and n<=2.4 trillion: ordinary finite-domain result

This paper deduction uses the exact sieve result up to B=10^9 (two separate sieve implementations agree on maximum consecutive prime gap 282, last prime 999999937, 50847534 primes), and published Dusart Proposition 6.8 (https://arxiv.org/abs/1002.0442): for x>=396738, prime in (x,x+x/(25 log²x)]. It is not checked Lean. It does not enumerate n to 2.4 trillion.

**Claim.** For every m>=282 and 2<n<=N=2,400,000,000,000, there is prime p<n with floor((n-p)/m) a square.

As in R1, if n<=4m, or quotient floor((n-2)/m) is square, or one above a square, the theorem follows from Bertrand (these cases are already formally established). Otherwise q=t²+s, 2<=s<=2t, r=(n-2)%m, U=n-mt², x=U-m. A prime in (x,U] gives quotient t², hence is <n because t>0. We have x= m(s-1)+r+2 <=2sqrt(mn)+1 and U<=2sqrt(mn)+m+1.

1. If x<396738, the prime-gap sieve proves a prime in (x,x+282] inside the verified prefix, hence in (x,U], as m>=282.
2. If x>=396738 and m>=n/10000, then x<=200m+1. Since log x>12, Dusart's interval length x/(25 log²x)<(200m+1)/3600<=m.
3. For m<n/10000, m<sqrt(mn)/100, so U<2.01sqrt(mn)+1.
   - If m<=100000, U<=2.01sqrt(100000*N)+1<10^9, checked by squaring exact integers. Every interval of length >=282 within the verified prefix contains a prime (all gaps at most282); thus (x,U] does.
   - If m>100000, put Y=2.01sqrt(mN)+1. Then x<=Y, Y>9e8>exp(20), and Y/m decreases with m; at m=100000, Y<10^9=10000m. Since x/log²x increases for x>e², x/(25log²x)<=Y/(25log²Y)<Y/10000<=m. Dusart applies.

Thus all widths >=282 are solved throughout the finite n domain without scanning any of that enormous set of pairs. The small widths 4..281 remain the obstacle for n above the separately checked finite range. The asymptotic result still leaves small widths for arbitrarily large n.

An alternative width-specific certificate uses earliest prime-free window ending at U>=D(m). If q=t²+s has s=floor((U-2)/m)>=2, then t>=ceil(s/2), so n=m*t²+U>=m*ceil(floor((D(m)-2)/m)/2)^2+D(m). The maximum gap282 through 10^9 gives D(282)>=10^9+1, hence any counterexample at m=282 requires n>=886526177305001 (almost 887 trillion). This certificate depends only on the exact finite prime prefix, no analytic prime theorem. Higher m can be combined with Dusart as above.

## General finite-prefix transfer principle

Suppose B>=10^6 is a verified prime prefix and all complete gaps plus its terminal gap imply every (x,x+G] within B contains a prime. Also assume Dusart x0=396738 result. Fix rho=1/10000, C=2.01; assume B>=x0+G. If

  N <= 25 (B-1)^2 (log B)^2 / (C^2 B),

then every width m>=G (and m>2) works for n<=N, subject to the elementary s=0,1 and n<=4m cases. Proof: for x<x0 use prefix. For x>=x0 and m>=rho*n use x<=200m+1, Dusart. Otherwise U<=C sqrt(mn)+1. Let m0=(B−1)^2/(C²N). If m<=m0 then U<=B. If m>=m0, put Y=C sqrt(mN)+1>=B. Function Y/m decreases and log Y increases with m; at m0, Y=B and B/(25 log²B)<=m0 by the displayed N inequality. Thus x/(25 log²x)<=Y/(25 log²Y)<=m. This safely handles all larger widths without scanning them, with an amplification N roughly (25/C²) B log²B. The concrete 2.4 trillion statement uses simpler rational constants.

# Effective finite inversion of directly funded helper blocks
**Status:** complete ordinary mathematics, combining elementary estimates with the classical effective two-variable S-unit theorem. Not a proof of the full A162657 conjecture. Earlier exact ledger, row exponent bound, direct-stock rigidity and odd bounded-rank cap were checked in Lean; the number-field S-unit theorem is not formalized here. No assumption about an unproved prime-distribution conjecture is used.

Notation: sigma is the sum of divisors; D(m)=m/gcd(m,sigma(m)); I(m)=sigma(m)/m; G_r(L)=1+r+...+r^(L-1). For a finite set P of primes let part_P(z) be the largest P-smooth divisor of z.

## 1. Effective powered-row menu (discharges the previously isolated PoweredFinite P hypothesis)

For any fixed finite P and positive W, there is an effectively computable finite list of all pairs (r,e) with r a prime outside P, e>=2, and G_r(e+1)=part_P(G_r(e+1))*w for some 1<=w<=W.

**Proof.** Write d=sum_{p in P}p and s=|P|. For distinct primes p,r, LTE gives
    p^v_p(G_r(L)) <= r^p L.
For odd p use the order modulo p or apply LTE to (r^(p-1))^L - 1; p^(v_p(r^(p-1)-1)) <= r^(p-1) and p^v_p(L)<=L. If p=2, r odd, and L odd, the geometric sum is odd; for even L use v_2(G_r(L))=v_2(r+1)+v_2(L)-1, also giving the displayed inequality. Thus with L=e+1,
    r^e <= G_r(L) <= W r^d L^s .
If e>=d then 2^(e-d)<=W(e+1)^s. Exponential eventually exceeds polynomial, with an effective threshold (for example once e+1>=2s the consecutive ratio of 2^e/(e+1)^s is at least 2 exp(-1/2)>1). Therefore e lies in a computably bounded range independent of r. The same bound is already kernel-checked in DirectStockPureExponent.exponent_cap, based on AllPrimeChargeBounds.charge_bound.

Now fix e>=2. Let S consist of P and all rational primes <=W. Every prime factor of G_r(e+1) is in S. The monic polynomial F(X)=1+X+...+X^e has e distinct roots of unity different from 1. In its splitting number field K pick two distinct roots alpha,beta. Let S' contain the archimedean places, the primes over S and the finite prime divisors of alpha-beta. For any integer r satisfying the smoothness condition, each r-alpha_i is an algebraic integer and an S'-unit: the product F(r) is an S'-unit, so all nonnegative valuations at places outside S' are zero individually. Consequently
    X=(r-alpha)/(beta-alpha),  Y=-(r-beta)/(beta-alpha)
are S'-units with X+Y=1. The classical effective two-variable S-unit theorem bounds their heights effectively and lists finitely many possibilities. Since r=alpha+(beta-alpha)X, it bounds r effectively. Apply this separately to the finitely many e. This proves the menu assertion including effectivity. The restriction e>=2 is essential (linear F(r)=r+1 does not have two roots).

Primary reference: K. Gyory and K. Yu, "Bounds for the solutions of S-unit equations and decomposable form equations", Acta Arithmetica 123 (2006), 9-41, DOI 10.4064/aa123-1-2, https://www.impan.pl/shop/publication/transaction/download/product/83173 . Only the standard effective S-unit theorem for X+Y=1 over a fixed number field with fixed finite S is needed; not an unproved S-part hypothesis.

## 2. All-powered direct-stock inversion is unconditionally finite, arbitrary target rank and arbitrary helper rank

Fix n>0 and c>0, set P=prime support(n). A direct-stock witness means m=T H where T has precisely the target primes P, H coprime to T and H | c sigma(T). For all-powered witnesses additionally every prime occurring in H has exponent >=2. For fixed n and c, all all-powered direct-stock witnesses have an effective finite bound. Therefore the existence of a witness in this entire unrestricted-rank architecture is decidable.

Proof: if D(m)=n, let V=part_P(sigma(T)), U=part_P(sigma(H)). The exact target ledger gives T=n V U. The funding condition H | c sigma(T), with gcd(H,V)=1, implies H | c sigma(T)/V. So H <= c 2^s n U since I(T)<=2^s. Put M=c 2^s n, w= sigma(H)/U. Then w <= M I(H). Write H=prod r^e, w=prod w_r, w_r=G_r(e+1)/part_P(G_r(e+1)).
The pure powered rows w_r=1 come from the effective finite menu of section 1 with W=1. Let J be its number of possible distinct primes (overcounting is fine). Their total I is <=2^J. Every nonpure row has w_r>=2 and I(r^e)<r/(r-1)<=3/2 for r>=3. At most one r=2 has w_r/I(r^e)>1. Therefore if t is the number of nonpure rows, (4/3)^(max(0,t-1))<=M 2^J. This gives an effective rank cap K, and w<=M*2^K, so each w_r<=M*2^K. Apply section 1 to this new W: every helper base and power is in an effective finite menu. In particular sigma(H) is bounded. Each target row length x_p+1 obeys
    x_p+1 <= a_p+1+v_p(sigma(H))+sum_{q in P,q!=p} v_p(G_q(x_q+1)).
With X=max_p(x_p+1), fixed P and bounded sigma(H), ordinary LTE gives X<=fixed_constant+s log2(X). Thus X, all target exponents, and m have effective finite bounds. For n=1, T=1 and H|c, immediate. Enumerate the resulting finite box using exact D and funding tests. The original Lean reductions DirectStockCutGlobal.cut_rigidity and DirectStockCutFinite.finite_search establish the exact algebra and conditional finite-box conclusion; section 1 supplies their missing classical number-theoretic input, ordinary, not Lean.

## 3. All direct-stock witnesses for an odd denominator, with any positive helper exponents, are effectively bounded

For n odd, squarefree pure helper rows are impossible except possibly r=2: r odd implies G_r(2)=r+1 even, whereas P is odd. Thus the same pure menu argument (include r=2 once) bounds the total number of helpers without any exponent restriction. Moreover the elementary exponent cap from section 1 applies to every helper, including 2. Write m=u*2^e, u odd, with e=0 if 2 is absent. As 2 is outside P, e has the effective helper exponent bound (and e may be zero).

The exact coprime-block projection lemma, newly kernel-verified in DenominatorProjection.projection_factor, is:
if gcd(u,v)=1, D(uv)=N, gcd(v,N)=1, then D(u)=N*d for some d|sigma(v).
Proof: D(uv)=[D(u)/gcd(D(u),sigma(v))]*[D(v)/gcd(D(v),sigma(u))]. The second factor divides v and N, hence equals 1; rearrange. Apply v=2^e to obtain the odd target D(u)=n*d with d|2^(e+1)-1. Thus D(u) belongs to an effective finite set. The rank of u is at most |P|+K, independently of e. Invoke the earlier kernel-checked OddPowerFinite.odd_power_bound for arbitrary bounded-rank odd witnesses, now with target support of n*d and the remaining odd primes as helpers. Its exact statement: given disjoint finite prime sets P',Q consisting of odd primes, positive witness exponents on P' union Q, D(prod p^e)=prod_{p in P'}p^a=N', and |Q|<=K', every witness prime power is <=oddPowerCap(N',|P'|,K',prod_{p in P'}(p-1)), an explicit natural-number function. Here K' can be the total bound |P|+K. Consequently u and m have effective finite bounds. This removes both the helper-rank and helper-parity restrictions for every odd n in the bounded direct-stock architecture, INCLUDING even witnesses. For n=1 immediate from H|c.

Independent qualitative check of the limiting obstruction: if an unbounded sequence of odd witnesses of fixed denominator n and bounded rank existed, the reduced numerator has finitely many values (I<=2^rank). Pass to subsequences with a fixed abundance ratio; each prime slot either stabilizes or tends to infinity, and for each stable prime its exponent either stabilizes or tends to infinity. Divide out the fixed finite prime-power factors. An unbounded exponent at a fixed odd prime has limiting ratio p/(p-1). The product of all such limiting ratios has odd numerator and even denominator, even after reduction. But every actual remaining odd integer has an abundancy ratio with odd denominator; these actual ratios are constant after dividing the fixed factors. Equality is impossible. If there are no such saturated rows, the remaining primes tend to infinity, limiting ratio is 1 whereas each nonempty row product is >1. The Lean rank cap makes this bound effective, rather than relying on the qualitative subsequence proof.

## 4. Separate finite inversion theorem for a directly funded single-anchor block

Fix a prime p, x>=1, c>=1. Consider **any** positive H coprime to p satisfying H | c G_p(x+j), where j=v_p(sigma(H)). If the rank of H is bounded, there is an elementary effective finite search bound for every p, including 2. If p is odd, no rank assumption is necessary (using section 1).

Proof of rank removal for odd p: U=p^j, w=sigma(H)/U, let A=c*p^x. H|c G_p(x+j) implies H<=A U, so w<=A I(H). Pure powered rows lie in the finite menu W=1 from section 1, and a pure exponent-1 row for odd p must have r=2 (otherwise r+1 is even); therefore the argument of section 2 bounds total rank K effectively. For an already bounded rank K no S-unit theorem is required. In both cases w<=A*2^K=:W, and r^e <=W*r^p*(e+1) bounds every helper exponent by an explicit threshold as in section 1.

Let h=c G_p(x+j)/H, a positive integer. The geometric identity gives
    (p-1)h H+c=c p^(x+j).
Multiply by w and use sigma(H)=p^j w:
    A sigma(H)=B H+b,
    B=(p-1)h w, b=c w.
Since B=A I(H)-b/H, B<=A 2^K, and b<=c W. Hence the finitely many pairs h,w, with gcd(w,p)=1, can be enumerated. This is not an assumption about bounded prime sizes.

To invert this exact linear divisor-sum equation, choose a fixed partial factor F and remaining factor Z=H/F coprime to F. Recursion starts at F=1, with at most K rows remaining. Set a0=A sigma(F), Delta=B F-a0. Then
    a0 (sigma(Z)-Z)=Delta Z+b.
If Delta<0, nonnegativity forces Z<=b (indeed -Delta Z<=b). If Delta=0, then sigma(Z)-Z=b/a0; Z=1 is impossible since b>0. If Z is composite, its largest prime is a proper divisor, hence <=b/a0<=b. With the already bounded exponent and rank this is a finite search. The only apparently infinite branch Z prime is impossible: then sigma(Z)-Z=1, so A sigma(F)=b, equivalently w=p^x sigma(F), contradicting gcd(w,p)=1 and x>=1.
If Delta>0, let r be the least prime of Z; if Z=1 simply check the equation. The exact identity and the bound on the remaining number of rows imply
    1+Delta/a0 < I(Z) <= (1+1/(r-1))^K
                  <= 1+(2^K-1)/(r-1).
The last inequality follows from the binomial expansion with r-1>=1. Thus r<1+a0(2^K-1)/Delta. Enumerate those primes and their bounded exponents, update F, and recurse. Each stage removes one prime row, so depth <=K. The other branches enumerate bounded Z. Finally check H | c G_p(x+v_p(sigma(H))) exactly. This produces an effective finite decision procedure, not a finite-prefix search and not an unproved S-unit input when K is supplied.

The result identifies a genuine limit of single-source repair. For any fixed baseline x and external funding c, an odd anchor has only finitely many directly funded helper blocks even when their rank and exponents are unrestricted. Section 5 removes the rank assumption also for the binary anchor, by an elementary proof. Additional mutually funded cycles, variable multiple-source stock, or other constructions are not ruled out.

## 5. Binary single-anchor, arbitrary rank: an elementary charge-versus-length bound

Fix x,c>=1, p=2. Let L=x+j with j=v_2(sigma(H)) and H odd, H|c(2^L-1). We prove an effective bound on L with *no* rank restriction and no S-unit theorem.

As above let A=c*2^x and w=sigma(H)/2^j, so w<=A I(H). For a pure row w_r=1, sigma(r^e) is a power of 2. If e is positive even then sigma(r^e) is odd >1, impossible. If e>=3 odd then L_r=e+1 is even. If 4|L_r, G_r(4)=(r+1)(r^2+1) divides G_r(L_r), and r^2+1 is 2 mod 8 and >2, so has an odd factor. If L_r=2t with t odd >=3, the odd integer G_r(t)>1 divides G_r(L_r). Thus every pure row is squarefree, r=2^a-1 prime, where a>=2 must be prime (factor 2^a-1 if a composite). Distinct pure primes have distinct lengths a. Their aggregate I is at most exp(sum_{a>=2}1/(2^a-1)) <= exp(sum_{a>=2}2^(1-a))=exp(1)<3.

Every nonpure row has odd w_r>=3 and I(r^e)<3/2 since r>=3. Thus w_r/I(r^e)>2. The number k of nonpure rows satisfies 2^k<=3A, so take K=max(1,floor(log2(3A))). Also w<=3A*2^K=:W. Apply the elementary exponent bound from section 1 to p=2 and W to bound every row exponent e<=E. For a powered row e>=2, if e even then w_r=G_r(e+1)>=r^2; if e odd then 2^v_2(G_r(e+1))<=(r+1)(e+1)/2. Therefore r^e <= W(r+1)(e+1)/2 <= W*r*(E+1), hence r<=W(E+1). This bounds all powered nonpure rows, and all their charges combined by a fixed constant C0. No S-unit theorem is needed. Squarefree rows whose prime r divides c have total charge bounded by sum_{r prime divides c} log2(r+1), another fixed C1. These can be discarded from the following two estimates.

**Pure squarefree uncapped rows:** r=2^a-1 not dividing c must divide 2^L-1. The order of 2 modulo r is exactly a (since a prime, or directly no smaller positive return), hence a|L. Since a<=j<L, a is a proper prime divisor of L. At most one such prime divisor is >sqrt(L), necessarily <=L/2. All other divisors <=sqrt(L), and there are at most log2 L of them. Their total charge is <=L/2+sqrt(L)*log2 L.

**Nonpure squarefree uncapped rows:** write r+1=2^a*t with t odd, 3<=t<=W and a>=1. If r does not divide c then 2^L=1 mod r. If a>=L/(4K), write L=a*h+b (h=floor(L/a)<=4K, 0<=b<a, h>=1 because a<=j<L). Reducing using 2^a*t=1 mod r gives 2^b=t^h mod r. If 2^a>W^(4K), then both 2^b and t^h are strictly smaller than r=2^a*t-1; they must be equal, impossible since t^h is odd >1. This modular obstruction is independently kernel-checked in BinaryStockCharge.nonpure_return (its assumption is just t^h<r). Thus every such row has either a<L/(4K) or a<=ceil(log2(W^(4K))). There are at most K nonpure rows, so their total charge is <=L/4+K*ceil(log2(W^(4K))).

Adding all four categories gives
    j <= 3L/4 + sqrt(L)*log2 L + C0+C1+K*ceil(log2(W^(4K))).
Since j=L-x, this implies L/4 <= x + sqrt(L)*log2 L + fixed constant. The RHS is eventually smaller than L/4, with an effective threshold (for instance restrict L to dyadic intervals and use that (k+1)2^(-k/2) decreases geometrically for large k). Hence L is effectively bounded. Then H|c(2^L-1) is bounded. This establishes the arbitrary-rank direct single-anchor finiteness theorem for **every prime p**, section 4 for odd p using effective S-unit finiteness, and this elementary argument for p=2. It does not bound architectures whose helpers can fund each other or whose external cofunding c changes with the anchor length.

## 6. Consequence for several target rows

Fix n,c and a bound B on the witness exponents of all but one target prime p. Then there are only finitely many directly funded witnesses D(T H)=n, H|c sigma(T), with the other target exponents bounded by B. Indeed choose those other exponents from their finite box, write T=p^e T0, so exact p-ledger is e+1=x+v_p(sigma(H)), with x=v_p(n)+1+v_p(sigma(T0)) fixed. Funding is H | c sigma(T0) G_p(e+1), precisely the single-anchor problem of sections 4-5 with fixed cofunding. Its effective bound on H gives an effective bound on e and on m. This includes unrestricted rank and powers in H and works even for p=2. Consequently, if an unbounded family of directly funded witnesses exists for fixed n and c, some subsequence must have at least two target exponents tending to infinity. One exploding source alone cannot evade a finite decision. This is a genuine structural restriction, not a proof that such an unbounded family exists or that the original conjecture is false.

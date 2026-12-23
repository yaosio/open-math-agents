# Asymptotic flow rigidity for arbitrary-rank direct-stock witnesses
Ordinary unconditional obstruction, using the classical Corvaja–Zannier S-unit gcd estimate (ineffective threshold). Not a proof that such a witness family exists, not a proof of A162657 or finite inversion in every mixed-support case.

Fix target n>0, support P, and positive cofunding c. In each witness write T=prod_{p in P}p^{x_p}, H coprime T, D(TH)=n, H|c*sigma(T). Put L_p=x_p+1, ell_p=L_p log p, M=max_p ell_p, V=part_P(sigma(T)), U=part_P(sigma(H)), w=sigma(H)/U. Assume a sequence with M -> infinity. Define helper row r^e as pure if G_r(e+1)=part_P(G_r(e+1)), and squarefree if e=1.

The earlier kernel-checked DirectStockCutGlobal.cut_rigidity supplies uniform bounds (depending only n,P,c) on w, the number of nonpure rows, all auxiliary exponents and the reduced numerator of c*n*sigma(TH)/(TH). In particular I(H) and each w_r are bounded. The ordinary effective S-unit powered-row menu from direct-stock-effective.md therefore bounds every powered auxiliary base and exponent, with a finite global menu. It follows that the total logarithmic mass of powered auxiliary factors is O(1).

**External classical input.** Corvaja–Zannier, "Lower bound for the height of a rational function at S-unit points", Monatsh. Math. 144 (2005), 203–224; also Corvaja's own review https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf, Theorem 3. For positive multiplicatively independent integer S-units u,v in a fixed finite prime set S, log gcd(u-1,v-1)=o(max(log u,log v)) as the maximum tends to infinity. The result is unconditional but generally ineffective.

## 1. Nearly all external stock is uniquely assigned pure squarefree mass
For distinct p,q in P, the two powers p^L_p and q^L_q are multiplicatively independent S-units. Hence
    log gcd(G_p(L_p),G_q(L_q))=o(M).
This also holds if one length stays bounded, using its trivial constant bound. Thus the total logarithmic mass of squarefree helper primes shared by at least two source rows is o(M), bounded above by the sum over the finitely many pairwise gcd logarithms.

For any squarefree auxiliary r not dividing c, choose a paying source p with r|G_p(L_p). Then u=r+1 is S-smooth with S=P union the primes <=uniform w bound, since its non-P part is w_r. Put v=p^L_p. As r|v-1, we have r<=v-1, so u<=v. If u,v are multiplicatively independent, the S-unit gcd estimate gives
    log r=log gcd(u-1,v-1)=o(ell_p) (along unbounded source lengths);
uniformly across all such rows in the sequence this is o(M), since whenever the pair height is bounded its log r is bounded. If they are multiplicatively dependent, u is a pure power of p. Except for the fixed r=2, parity forces p=2 and u=2^a (Mersenne prime r); this is a pure row because p belongs to P. Thus every nonpure squarefree row has log r=o(M) and there are only O(1) such rows, so their total mass is o(M).

Define H_p to be the product of all pure squarefree auxiliaries r not dividing c for which p is the unique paying target source, i.e. r|G_p(L_p) and r divides none of the other sources. Then H_p|G_p(L_p), their supports are disjoint, and remaining H/H_prod has log o(M): powered rows O(1), nonpure squarefree o(M), rows dividing c O(1), shared stock o(M).

The exact ledger T=n V U and fixed-target LTE give log V=O(log M) (since one p-row contributes no own valuation and all cross charges O(log L_q)). Also sigma(H)=U*w, with w and I(H) bounded, gives log H=log U+O(1). Therefore
    log H = log T - log V - log n + O(1)
          = sum_{p in P}ell_p + O(log M).
Since log G_p(L_p)=ell_p-log(p-1)+o(1) for large L_p and uniformly ell_p+O_P(1) all L_p, the nonnegative deficits log G_p - log H_p sum to o(M). Hence every individual deficit is o(M):
    log H_p = ell_p+o(M).
So each growing target row's entire geometric stock, up to subexponential loss on the global scale, must consist of distinct, uniquely assigned, pure squarefree helper primes.

## 2. Exact credit-flow balance
For p,q in P define the nonnegative matrix
    F_{pq} = sum_{r|H_p} v_q(r+1)*log q .
The row sum over q equals log sigma(H_p), because every row is pure. Also log I(H_p)<=log I(H)=O(1), hence
    sum_q F_{pq}=ell_p+o(M).
For each q the omitted helper block contributes at most its log sigma, which is log(H/H_prod)+log I(H/H_prod)=o(M). The exact target ledger reads
    v_q(sigma(H))=x_q-v_q(n)-v_q(sigma(T)).
Again the fixed-support LTE contribution is O(log M). Thus
    sum_p F_{pq}=ell_q+o(M).
The normalized matrix of logarithmic credits asymptotically has both the prescribed row and column totals ell_p/sum ell. All significant total credit is carried by this pure, squarefree, unique-source matrix; an explanation based on a bounded number of powered helpers or on large common stock cannot describe any unbounded direct-stock family.

## 3. At least half the stock must consist of individually negligible rows
Call a pure helper aligned if r+1=p^a for its unique paying source p. Apart from r=2, p=2 and r=2^a-1 Mersenne prime. Its exponent a is prime, its binary return order is a, and a|L_2. Also a<=v_2(sigma(H))<L_2, since the target exponent of 2 is positive and target-side charges are nonnegative. Thus all aligned a are distinct proper prime divisors of L_2. Their sum is at most L_2/2 + sqrt(L_2) log_2 L_2 (at most one large divisor and at most log_2 L_2 small ones). It follows that aligned stock log mass is <=ell_2/2+o(M) (zero if 2 absent). The remainder of the unique-source pure squarefree rows is nonaligned, with each log r=o(M) by the gcd theorem in section 1. Their total log mass is at least
    sum_{p in P} ell_p - ell_2/2 - o(M) >= (1/2)sum ell_p-o(M).
This shows, quantitatively, why a finite stock of coupons cannot close the unrestricted direct-funding architecture. If an unbounded family exists, it must increasingly rely on many individually negligible primes r whose r+1 is P-smooth, and with total credit mass a positive fraction of the input length. Odd-target columns are supplied asymptotically exclusively by these nonaligned rows. A route to finiteness would be a total-mass bound (not merely a bound on the size of each r) for such shifted-smooth primes dividing a geometric sum with multiplicatively independent base. The known gcd estimate provides individual and pairwise-overlap bounds, not that needed aggregate bound, so the proof stops exactly there.

All exact ledger statements used here are in the historical Lean archive (not a new Lean proof of the subspace theorem); the analysis is ordinary. The direct-stock assumption excludes internally-funded auxiliary cycles, and the assertion says nothing about general witness existence. Finite bounds from the earlier S-unit powered-row theorem remain effective; the new asymptotic statement invoking subspace theorem does not give explicit cutoffs.

## 4. Effective quadratic coupling of every target length (no subspace theorem needed)

For fixed n,c,P and arbitrary direct-funded witness as above, all target lengths satisfy
    L_p <= C_{n,c,P} (1 + sum_{q in P, q!=p} L_q log q)^2,
with an effective constant. This is stronger than merely saying one growing target row cannot occur: if any target length is large, another must have size at least a constant times its square root. Uses only the earlier effective powered-row menu plus an elementary modular inequality (new kernel-checked ModularCreditBound.quadratic_return), not the ineffective gcd estimate.

Proof. Fix p and abbreviate X=L_p, Y=1+sum_{q!=p} L_q log q. By the prior direct-stock cut rigidity the non-P part w of sigma(H), total I(H), and every powered auxiliary row are bounded effectively (menu from effective S-unit equation). Therefore all powered-row contributions to v_p(sigma(H)) are bounded.

For squarefree helper primes r dividing c or at least one other target source G_q(L_q), their distinct prime product divides c*prod_{q!=p}G_q(L_q), so the sum of their log r is <=Y+O(1). The sum of log(r+1)-log r over these rows is <=log I(H)=O(1), and their aggregate p-credit times log p is <=Y+O(1). All remaining squarefree helpers must divide G_p(X).

For such a row with positive p-credit a=v_p(r+1), write r+1=p^a u with gcd(p,u)=1. Since a<=v_p(sigma(H))<X, write X=a*t+b, t>=1, 0<=b<a. If u>1, mod r we have p^a u=1 and p^X=1, so p^b=u^t mod r. Since p^b<p^a<r, if u^t<r this implies equality p^b=u^t, impossible by gcd(p,u)=1 and u>1. Thus r<=u^t and p^a<r<=u^t. Raising to a yields p^(a^2)<u^X (kernel checked), or a^2 log p < X log u.

Let Z=sum log u over these nonaligned p-only rows with a>0. Each u>=2, so the count k<=Z/log 2. Also
    Z <= sum_{q in P,q!=p} v_q(sigma(H))*log q + log w
      <= Y + O(1),
using the exact target ledger. By Cauchy–Schwarz, the aggregate p-credit of these rows satisfies
    (sum a)*log p <= sqrt(X log p)*sqrt(k Z)
                   <= sqrt(X log p/log 2)*Z
                   <= C sqrt(X)*(Y+1).
If u=1, r=p^a-1 prime. For odd p the only possible r is 2, fixed. For p=2 such rows are precisely distinct Mersenne primes with prime a a proper divisor of X. Their total p-credit <=X/2+sqrt(X)log_2 X as in section 3.

Now the exact p-ledger is v_p(sigma(H))=X-1-v_p(n)-v_p(sigma(T)). Fixed-target LTE bounds the last term by O(Y) (no self-credit). Combining the estimates and absorbing constants gives
    X <= X/2 + O(sqrt(X)log X) + O(sqrt(X)*(Y+1)) + O(Y+1).
(The X/2 and log X term are needed only for p=2.) For large enough X, the log term is <=X/4. The remaining terms yield sqrt(X)<=C'(Y+1), after absorbing the small-X cases and using sqrtX>=1. All constants in this argument are effective. Thus the quadratic coupling holds even with unrestricted squarefree helper rank and arbitrary multiple-source funding, as long as all debt is directly funded by c*sigma(T). Internal auxiliary funding is still outside the assumption.

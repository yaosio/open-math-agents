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

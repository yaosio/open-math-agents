# Elementary Ramsey inequalities do not force diagonal ratio convergence

Target: Erdos1030.erdos_1030.R2.H2, the existence of a limit of R(k+1,k+1)/R(k,k). This is stronger than existence of the exponential growth rate, itself a major open problem. Two reductions are already on upstream main: R1 (one-sided global Cauchy property) and R2 (block-growth and local logarithmic slow decrease). The fixed-first-parameter consecutive-ratio theorem does not address the diagonal: https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf. The classical difference estimates are additive and cannot force a multiplicative gap: https://combinatorica.hu/~p_erdos/1989-21.pdf.

## A synthetic symmetric table with oscillating ratios

This is not a counterexample to the Ramsey conjecture. It shows why a proof relying only on several elementary Ramsey inequalities cannot work.

Put B_1=1, B_(2r)=2*3^(r-1) for r>=1 and B_(2r+1)=3^r for r>=0. Thus B=(1,2,3,6,9,18,...). Define T(k,l)=1 if min(k,l)=1 and otherwise

    T(k,l)=1+max(k-1,l-1)*B_min(k-1,l-1).

It is symmetric, monotone, agrees with exact boundary T(1,l)=1,T(2,l)=l, satisfies T(k,l)<=T(k-1,l)+T(k,l-1) for k,l>=2, and has an exponential diagonal with limiting kth root sqrt(3). Nevertheless T(k+1,k+1)/T(k,k) alternates asymptotically between 3/2 and 2.

Proof of recurrence: write a=k-1,b=l-1, 1<=a<=b. If a=1 (boundary), T(2,l)=l and the recurrence is exact. If 2<=a<b, the two parent values are 1+b B_(a-1) and 1+(b-1)B_a, so the bound follows from B_a<=2B_(a-1)<=b B_(a-1). If a=b>=2, both parents are 1+a B_(a-1), sufficient by the same inequality. The diagonal n->T(n,n) is 1+(n-1)B_(n-1); adjacent ratios tend to 3/2 and 2 along the two parities, while nth roots tend to sqrt(3). It respects the usual sqrt(2) exponential lower rate and the classical 4^n upper rate.

Additional elementary lower inequalities also hold. Let F(a,b)=T(a+1,b+1)-1 for positive a,b. The sequence B_t/t is nondecreasing: t=1->2 equality, then ratios >=3/2>= (t+1)/t. For each fixed a, F(a,b)/b is nondecreasing in b (below a it is a B_b/b, above a it is B_a). Hence F(a,b+c)>=F(a,b)+F(a,c), the disjoint-union/join lower inequality in shifted parameters. For the lexicographic-product inequality F(ac,bd)>=F(a,b)F(c,d), let x=min(a,b),y=min(c,d),z=min(ac,bd)>=xy. Then F(ac,bd)=abcd B_z/z, and F(a,b)F(c,d)=abcd (B_x/x)(B_y/y). Since B is supermultiplicative, B_xy>=B_x B_y, and B_t/t nondecreasing, the inequality follows. Supermultiplicativity follows from B_(u+v)>=B_u B_v by the three parity cases, uv>=u+v for u,v>=2, and B_1=1.

Thus even simultaneously enforcing the elementary recurrence, monotonicity, correct boundary, exponential growth constant, disjoint-union/join inequalities and lexicographic-product inequalities does not imply the target. Actual Ramsey-specific constraints beyond these are necessary. The table does *not* satisfy all known sharp off-diagonal asymptotics, and no claim is made that it does.

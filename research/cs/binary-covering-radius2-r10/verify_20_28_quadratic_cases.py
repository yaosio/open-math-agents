"""Pure integer replay of quadratic weight triple restrictions for 20/28.
No classified code database is needed for this alternate proof.
"""
from itertools import product
for M in (128,256):
    n=M.bit_length()-1
    W={0,M//2}
    for r in range(1,n//2+1):
        W|={M//2-M//2**(r+1),M//2+M//2**(r+1)}
    P=[]
    for a,b,c in product(sorted(W),repeat=3):
        if (a+b+c)%2:continue
        K=M-1-(a+b+c)//2;I=(a+b-c)//2
        if min(K,I,a-I,b-I)<0:continue
        mmax=(3*(a+b)+4*K-5*M+76)//(M//8)
        mmin=max(0,(79-K+3)//4)if M==128 else 0
        if mmax>=mmin:P.append((a,b,c,K))
    # Equality cases q_B=q_T. Other cases are ordered.
    if M==128:
        assert P==[(32,32,0,95),(48,48,0,79),(56,56,0,71),(64,64,0,63)]
    else:
        eq=[p for p in P if p[2]==0]
        assert [p[0]for p in eq]==[96,112,120,128,136,144,160,192]
        for a,b,c,K in P:
            if c==0:continue
            assert ((a==192 or b==192)and K!=39) or (a,b,c,K)==(160,160,64,63)
    print('M',M,'exact allowed weight triples:',P)

"""Independent certificate verifier, using coefficient lists rather than shifts/popcount."""
import json
import sys

def coefficients(g):
    return [(g//(2**i))%2 for i in range(g.bit_length())]

def product(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%2
    return c

def verify(c):
    gs=[coefficients(x) for x in c['generators']]
    d=max(0,max(map(len,gs))-1)
    assert c['states']==2**d
    D=c['potential']; assert len(D)==2**d and D[0]==0
    for s in range(2**d):
        past=[(s//2**i)%2 for i in range(d)]
        for u in (0,1):
            history=[u]+past
            next_s=sum(history[i]*2**i for i in range(d))
            w=sum(sum(a*b for a,b in zip(g,history))%2 for g in gs)
            assert D[s]<=w+D[next_s]
    root_cost=sum(g[0] if g else 0 for g in gs)
    assert root_cost+D[1%(2**d)]==c['minimum']
    assert c['minimizer']>0
    assert sum(sum(product(g,coefficients(c['minimizer']))) for g in gs)==c['minimum']
    assert c['weight_one']==sum(map(sum,gs))
    assert c['good']==(c['minimum']==c['weight_one'])

if __name__=='__main__':
    for c in json.load(open(sys.argv[1])):
        verify(c)
        print('verified',c['generators'],'distance',c['minimum'])

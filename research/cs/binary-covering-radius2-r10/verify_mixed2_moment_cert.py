"""Standalone integer replay of the three mixed C3 pattern certificates."""
from itertools import product,combinations
from math import comb
import json,pathlib,ast
cert=json.loads(pathlib.Path(__file__).with_name('mixed2_moment_cert.json').read_text())
for key,record in cert.items():
    n=ast.literal_eval(key)
    I=[]
    for i in product(*(range(x+1) for x in n)):
        v=[0]*16
        for j in range(4):
            v[4*j]=3*i[j]+int(j<2)
            for s in (1,2,3):v[4*j+s]=n[j]-i[j]
        if sum(x>0 for x in v)<9 or sum(comb(x,2) for x in v)<63:continue
        if any(sum(v[j]*v[j^d] for j in range(16) if j<j^d)<64 for d in range(1,16)):continue
        I.append(i)
    assert I==list(map(tuple,record['allowed_profiles']))
    eq=lambda i:[1]+list(i)+[comb(x,2) for x in i]
    beq=[85]+[21*x for x in n]+[5*comb(x,2) for x in n]
    C=[sum(n)+3*sum(comb(x,2) for x in n)-85]
    for d in (1,2,3):
        C.append(n[d]+n[d^1]+3*sum(n[j]*n[j^d] for j in range(4) if j<j^d)-85)
    def ineq(i):
        ans=[]
        for j,l in combinations(range(4),2):ans.extend((i[j]*i[l],-i[j]*i[l]))
        for d in (1,2,3):
            x=sum(i[j]*i[j^d] for j in range(4) if j<j^d)
            ans.extend((x,-x))
        ans.append(sum(i[j]*i[l] for j,l in combinations(range(4),2)))
        return ans
    rhs=[]
    for j,l in combinations(range(4),2):
        b=5*n[j]*n[l];rhs.extend((b+16*min(n[j],n[l]),-b))
    for d in (1,2,3):
        b=5*sum(n[j]*n[j^d] for j in range(4) if j<j^d)
        rhs.extend((b+16*(C[d]//2),-b-16*int(d in (2,3))))
    rhs.append(5*sum(n[j]*n[l] for j,l in combinations(range(4),2))+32*C[0])
    m=record['multipliers']
    assert len(m)==len(beq+rhs) and all(x>=0 for x in m[len(beq):])
    dot=lambda xs:sum(a*b for a,b in zip(m,xs))
    assert min(dot(eq(i)+ineq(i)) for i in I)>=0
    r=dot(beq+rhs)
    assert r==record['rhs'] and r<0
    print(n,len(I),'profiles, contradiction:',r)

import json,itertools,sys,time,numpy as np
from dbflow_hall_sat import *
def fromword(w,k,n):
    ww=w+w[:n-1];i=next(i for i in range(len(w))if ww[i:i+n]==[0]*n)
    w=w[i:]+w[:i];p=np.zeros((len(w)+1,k),dtype=np.int64)
    for i,a in enumerate(w):p[i+1]=p[i];p[i+1,a]+=1
    x=p[:,0,None]-p[:,1:];return -(x[:,:,None]-x[:,None,:]).min(axis=0)
def valid(T,m):
    return all(T[i,j]+T[j,l]>=T[i,l]for i,j,l in itertools.permutations(range(m),3))
def ext(T,n):
    m=len(T);U=np.zeros((m+1,m+1),dtype=np.int8);U[:m,:m]=T
    for col in itertools.product(range(n+1),repeat=m):
        U[:m,m]=col;U[m,:m]=n-U[:m,m]
        if valid(U,m+1):yield U.copy()
def code(T):
    return sum(int(T[i,j])<<(2*b)for b,(i,j) in enumerate(itertools.combinations(range(len(T)),2)))
# Quotient by nonanchor relabeling (lower cost for small family)
def canon(T):
    m=len(T);return min(code(T[np.ix_(p,p)])for p in itertools.permutations(range(m)))
if __name__=='__main__':
    n=3;k=7;budget=int(sys.argv[1]);T=fromword(json.load(open('dbflow-poset-word.json')),k-1,n)
    xs=list(ext(T,n));seen=set();cs=[]
    for U in xs:
        c=canon(U)
        if c not in seen:
            seen.add(c);cs.append(U)
    print('valid extensions',len(xs),'nonanchor iso classes',len(cs),flush=True)
    R=[];st=time.perf_counter()
    for U in cs:
        V,E=graph(k,n,U);D,r=preprocess(V,E,k,n)
        if D is None:print('pruned',code(U),r,flush=True);continue
        V2,E2,cls,true,_,old=D;R.append((len(set(r for r,s in cls.values())),U,V,E));print('class',code(U),'edges',old,len(E2),'vars',R[-1][0],flush=True)
    for m,U,V,E in sorted(R,key=lambda x:x[0]):
        w,r,stats=solve(k,n,V,E,budget)
        print('solve',code(U),m,r,stats,'time',round(time.perf_counter()-st,3),flush=True)
        if w:
            json.dump({'T':U.tolist(),'word':w},open('dbflow-hall-extend7-word.json','w'));break

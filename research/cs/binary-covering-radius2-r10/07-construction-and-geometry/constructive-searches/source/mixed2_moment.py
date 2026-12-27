"""Exact certificates for layer-size patterns via projected occupancy + hyperplane moments.
LP only proposes Farkas rational multipliers, then verify integers exactly.
"""
from mixed_layers2 import patterns,capacities,F
from itertools import product,combinations
from math import comb,lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import json,pathlib

def matrices(n):
    I=[]
    for i in product(*(range(x+1)for x in n)):
        v=[0]*16
        for j in range(4):
            v[4*j]=3*i[j]+int(j in F)
            for s in (1,2,3):v[4*j+s]=n[j]-i[j]
        if sum(x>0 for x in v)<9 or sum(comb(x,2)for x in v)<63:continue
        if any(sum(v[j]*v[j^d]for j in range(16)if j<j^d)<64 for d in range(1,16)):continue
        I.append(i)
    A=np.array([[1]+list(i)+[comb(x,2)for x in i]for i in I],dtype=np.int64).T
    b=np.array([85]+[21*x for x in n]+[5*comb(x,2)for x in n],dtype=np.int64)
    B=[];c=[]
    for j,l in combinations(range(4),2):
        v=np.array([i[j]*i[l]for i in I]);base=5*n[j]*n[l]
        B.extend([v,-v]);c.extend([base+16*min(n[j],n[l]),-base])
    C=capacities(n)
    for d in (1,2,3):
        v=np.array([sum(i[j]*i[j^d]for j in range(4)if j<j^d)for i in I]);base=5*sum(n[j]*n[j^d]for j in range(4)if j<j^d)
        B.extend([v,-v]);c.extend([base+16*(C[d]//2),-base-16*int(d in (2,3))])
    v=np.array([sum(i[j]*i[l]for j,l in combinations(range(4),2))for i in I]);base=5*sum(n[j]*n[l]for j,l in combinations(range(4),2))
    B.append(v);c.append(base+32*C[0])
    return I,A,b,np.array(B,dtype=np.int64),np.array(c,dtype=np.int64)

def certificate(A,b,B,c):
    mat=np.vstack([A,B]);cost=np.r_[b,c]
    bounds=[(-1,1)]*len(b)+[(0,1)]*len(c)
    r=linprog(cost,A_ub=-mat.T,b_ub=np.zeros(mat.shape[1]),bounds=bounds,method='highs')
    if not r.success or r.fun>=-1e-7:return None
    f=[Fraction(float(x)).limit_denominator(1000000)for x in r.x]
    L=lcm(*(x.denominator for x in f));v=[int(x*L)for x in f]
    # use Python exact integers, not fixed-width numpy
    assert all(x>=0 for x in v[len(b):])
    coeff=[sum(int(mat[j,i])*v[j]for j in range(len(v)))for i in range(mat.shape[1])]
    rhs=sum(int(a)*x for a,x in zip(cost,v))
    assert min(coeff)>=0 and rhs<0,(min(coeff),rhs)
    return v,rhs,min(coeff)

if __name__=='__main__':
    out={}
    for n in patterns():
        if n==(4,4,4,4):continue
        I,A,b,B,c=matrices(n)
        if not I:print(n,"no allowed projected profiles");continue
        q=certificate(A,b,B,c)
        print(n,len(I),"NO"if q else "not excluded",q,flush=True)
        if q:out[str(n)]={'multipliers':q[0],'rhs':q[1],'mincoeff':q[2],'allowed_profiles':I}
    pathlib.Path(__file__).with_name('mixed2_moment_cert.json').write_text(json.dumps(out))

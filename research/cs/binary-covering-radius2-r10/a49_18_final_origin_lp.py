"""Exploratory exact histogram+origin Fourier LP; generate certificates later."""
from a49_18_rect_farkas import base,eq,K,mul
import json,time
from itertools import product
from math import comb
from collections import Counter
import numpy as np
from scipy.optimize import linprog
S=18;B,T,E,D,C=18,31,46,14,32
V,A,b=base(S);sizes=[B,T,S,D,C,E]
for deg in product(range(5),repeat=5):
 if sum(deg)!=4:continue
 A.append([-mul(K(sizes[j],k,(sizes[j]-q[j])//2)for j,k in enumerate(deg))for q in V]);b.append(mul(comb(sizes[j],k)for j,k in enumerate(deg)))
AA=np.array(A,float);bb=np.array(b,float);a_scale=np.maximum(np.abs(AA).max(axis=1),abs(bb));a_scale[a_scale==0]=1
AA/=a_scale[:,None];bb/=a_scale
def test(F,f):
 FF=np.array(F,float);ff=np.array(f,float);fs=np.maximum(np.max(abs(FF),axis=1),abs(ff));fs[fs==0]=1
 r=linprog(np.zeros(len(V)),A_ub=AA,b_ub=bb,A_eq=FF/fs[:,None],b_eq=ff/fs,bounds=(0,None),method='highs')
 return r.success
R=json.load(open('a49-18-rect-final-hists.json'));out=[];start=time.monotonic()
for i,obj in enumerate(R):
 h=obj['h'];F,f,Do=eq(S,h,V);good=[];attempt=0
 first=[[q[j]for q in V]for j in range(6)]
 for t0 in (0,1):
  for e0 in [0]+[i+1 for i,n in enumerate(h)if n]:
   for c0 in range(10):
    O=[1,t0,e0%2,e0//2,c0,e0]
    vals=[512*x-n for x,n in zip(O,sizes)]
    attempt+=1
    if test(F+first,f+vals):good.append((t0,e0,c0))
 print(i,'attempts',attempt,'feasible',len(good),'combos',good,'sec',time.monotonic()-start,flush=True)
 out.append({'i':i,'h':h,'good':good})
json.dump(out,open('a49-18-final-origin-feasible.json','w'))

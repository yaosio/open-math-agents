"""Exploratory overlap constraints using parity and low Reed-Muller weights."""
from a49_18_rect_farkas import base,eq
import numpy as np,json,time
from scipy.optimize import linprog
R=json.load(open('a49-18-rect-final-hists.json'));V,A,b=base(18);AA=np.array(A,float);bb=np.array(b,float)
s=np.maximum(np.max(abs(AA),axis=1),abs(bb));s[s==0]=1;AA/=s[:,None];bb/=s
T0=[q[1]for q in V];BS=[q[0]*q[2]for q in V];BD=[q[0]*q[3]for q in V]
for k,o in enumerate(R):
 S,h=o['S'],o['h'];F,f,j=eq(S,h,V);ok=[]
 for t in (0,2,4,6,10,18):
  for u in range(15):
   if t==18 and u!=j:continue
   FF=np.array(F+[T0,BS,BD],float);ff=np.array(f+[481,512*t-324,512*u-252],float)
   ss=np.maximum(np.max(abs(FF),axis=1),abs(ff));ss[ss==0]=1
   r=linprog(np.zeros(len(V)),A_ub=AA,b_ub=bb,A_eq=FF/ss[:,None],b_eq=ff/ss,bounds=(0,None),method='highs')
   if r.success:ok.append((t,u))
 print(k,ok,flush=True)

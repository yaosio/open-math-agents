"""One-cut refutation of published R16 opening at budget 28.
Uses only published V6(14)>=24; no 1.66m corpus. Explicit permutations
witness each symmetry and the final projected state isomorphism.
"""
import json
from pathlib import Path
from projection_bound import add,below,induced,reduce,TABLE
from probe_runnerup import runner
from disk_oracle import colors,iso,degree_key
from symmetric_openings import Openings

def perm(P,Q):
 c,s=colors(P);d,t=colors(Q);assert s==t
 n=len(P);cand=[[j for j in range(n) if d[j]==c[i]] for i in range(n)]
 order=sorted(range(n),key=lambda i:len(cand[i]));M={}
 def rec(k,used):
  if k==n:return True
  i=order[k]
  for j in cand[i]:
   if used>>j&1:continue
   if any(bool(P[i]>>x&1)!=bool(Q[j]>>y&1) or bool(P[x]>>i&1)!=bool(Q[y]>>j&1) for x,y in M.items()):continue
   M[i]=j
   if rec(k+1,used|1<<j):return True
   del M[i]
  return False
 assert rec(0,0)
 return [M[i] for i in range(n)]

def verify_perm(P,Q,m):
 n=len(P);assert len(Q)==len(m)==n and sorted(m)==list(range(n))
 for i in range(n):
  for j in range(n):
   assert bool(P[i]>>j&1)==bool(Q[m[i]]>>m[j]&1)

def generate():
 P,k=reduce(runner(False),8);assert len(P)==15 and k==7
 D,U=2,0;S=((1<<15)-1)^(D|U);Q=induced(P,S);j=6
 O=Openings.load('symmetric-14.json',14)
 for W,t,path in O.buckets[degree_key(Q,0)]:
  if iso(Q,W):break
 else:raise AssertionError('not found')
 state=(0,)*14;steps=[]
 for x,y in path:
  A=add(state,x,y);B=add(state,y,x);steps.append({'pair':[x,y],'perm':perm(A,B)});state=A
 W=state
 data={'P':P,'rank':k,'D':D,'U':U,'Q':Q,'rankQ':j,'steps':steps,'projection_perm':perm(Q,W),'published_antichain_lower':24}
 json.dump(data,open('runnerup-short-certificate.json','w'),indent=1)
 return data

def check(data):
 P,k=reduce(runner(False),8);assert tuple(data['P'])==P and data['rank']==k
 D,U=data['D'],data['U'];B=below(P);assert D&U==0
 assert all(not(B[x]&~D) for x in range(len(P)) if D>>x&1)
 assert all(not(P[x]&~U) for x in range(len(P)) if U>>x&1)
 Q=induced(P,((1<<len(P))-1)^(D|U));j=k-D.bit_count();assert tuple(data['Q'])==Q and j==data['rankQ']
 state=(0,)*len(Q)
 for s in data['steps']:
  x,y=s['pair'];A=add(state,x,y);B=add(state,y,x);verify_perm(A,B,s['perm']);state=A
 verify_perm(Q,state,data['projection_perm'])
 known=TABLE[len(Q)][min(j,len(Q)+1-j)-1];assert known==data['published_antichain_lower']==24
 bound=known-len(data['steps'])
 assert bound==14
 print('VERIFIED one-cut restricted lower bound:',bound,'additional comparisons after the 15-comparison opening; total >=',15+bound)
 print('Uses published V6(14)>=24 (SEA 2025 Table 3); no corpus dependence.')
if __name__=='__main__':check(generate())

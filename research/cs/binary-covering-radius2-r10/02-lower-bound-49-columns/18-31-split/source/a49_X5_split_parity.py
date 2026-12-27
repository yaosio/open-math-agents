"""Exact linear centroid-phase subspace consistency for four excess indicator sets."""
import json,itertools,collections,numpy as np,time
from scipy.optimize import linprog
from a49_X5_split_moment import setup
# Enumerate every subspace of 4D binary coordinate patterns.
spaces={frozenset({0})};stack=list(spaces)
while stack:
 G=stack.pop()
 for v in range(1,16):
  if v not in G:
   H=G|{v^u for u in G}
   if H not in spaces:spaces.add(H);stack.append(H)
spaces=sorted((G for G in spaces if any(v&1 for v in G)),key=lambda g:-len(g))
def solve(S,h):
 V,A,b,F,f=setup(S,h);n=h[:4]
 # phase map (s, centroid of E1, E2, E4); centroid E3 forced by S
 pat=[]
 for x,y,u,v,w,p,z1,z2,z3,z4 in V:
  bits=[((18-x)//2)%2,((n[0]-z1)//2)%2,((n[1]-z2)//2)%2,((n[3]-z4)//2)%2]
  assert bits[0]^bits[1]==((n[2]-z3)//2)%2
  pat.append(sum(b<<j for j,b in enumerate(bits)))
 pat=np.array(pat)
 A=np.array(A,float);b=np.array(b,float);F=np.array(F,float);f=np.array(f,float)
 sa=np.maximum(abs(A).max(axis=1),abs(b));sa[sa==0]=1
 sf=np.maximum(abs(F).max(axis=1),abs(f));sf[sf==0]=1
 A/=sa[:,None];b/=sa;F/=sf[:,None];f/=sf
 found=set(pat);tr=0
 for G in spaces:
  if not G<=found:continue
  sel=np.isin(pat,list(G));tr+=1
  rows=np.array([pat[sel]==m for m in sorted(G)],dtype=float)
  rhs=np.array([512//len(G)-int(m==0)for m in sorted(G)])
  r=linprog(np.zeros(sel.sum()),A_ub=A[:,sel],b_ub=b,A_eq=np.vstack([F[:,sel],rows]),b_eq=np.r_[f,rhs],bounds=(0,None),method='highs')
  if r.success:return True,tr,len(G)
 return False,tr,0
D=json.load(open('a49-X5-corrected-plane-LP-rem.json'))
for S,H in D.items():
 for h in H:
  E=sum((i+1)**2*v for i,v in enumerate(h))
  if E!=98:continue
  t=time.monotonic();ok,tr,k=solve(int(S),h);print(S,h[:4],ok,tr,k,round(time.monotonic()-t,2),flush=True)

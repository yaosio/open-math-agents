"""Canonical occupancy profiles under the affine stabilizer of a quotient support."""
from quotient_profiles_general import *
def stab(S):
 P=set()
 for o in S:
  x=[v^o for v in S if v!=o]
  for p in permutations(x,4):
   sp=[0]
   for v in p:
    if v in sp:break
    sp += [a^v for a in sp]
   if len(sp)!=16:continue
   inv={v:i for i,v in enumerate(sp)};im=tuple(inv[v^o]for v in S)
   if set(im)==set(S):P.add(tuple(S.index(z)for z in im))
 return sorted(P)
def canon(f,P):return min(tuple(f[i]for i in p)for p in P)
if __name__=='__main__':
 import sys,json
 for n in map(int,sys.argv[1:]or[7,8,9]):
  out=[]
  for S in classes(n):
   G,l,U,nodes=profiles(S);P=stab(S);C=sorted({canon(x,P)for x in G});print(n,S,'labelsym',len(P),'raw',len(G),'canonical',len(C),'exact?',nodes<=10000000,flush=True);out.append({'support':S,'profiles':C,'raw_count':len(G),'exact':nodes<=10000000})
  with open(f'radius2/quotient-{n}-canonical-profiles.json','w')as f:json.dump(out,f,indent=2)

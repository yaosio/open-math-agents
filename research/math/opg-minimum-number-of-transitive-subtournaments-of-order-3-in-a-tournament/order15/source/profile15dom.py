import json,itertools as I
from pathlib import Path
P=list(I.permutations(range(3)));SM=list(I.combinations(range(3),2))
def parity(p):return sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2
def profile_permute(p,perm):
 # new shared index i corresponds to old shared vertex perm[i]
 m=[SM.index(tuple(sorted((perm[i],perm[j])))) for i,j in SM]
 return tuple(p[sum(1<<m[i] for i in range(3) if z>>i&1)] for z in range(8))
def branches(scyc,ncyc,bank):
 ps=[tuple(r[0]) for r in bank];al=[(a,b,7^(a|b)) for a in range(8) for b in range(8) if not a&b]
 dom=[[all(a<=b for a,b in zip(p,q)) for q in ps] for p in ps]
 bad=[t for t in I.combinations_with_replacement(range(len(ps)),3) if all(ps[i][0]!=2 for i in t) and sum(ps[i][0]<=3 for i in t)<=1 and max(sum(ps[t[i]][a[i]] for i in range(3)) for a in al)<14+ncyc]
 def le(t,u):return any(all(dom[t[i]][p[i]] for i in range(3)) for p in I.permutations(u))
 maxima=[t for t in bad if not any(t!=u and le(t,u) for u in bad)]
 ordered={tuple(ps[i] for i in u) for t in maxima for u in I.permutations(t)}
 # For each group relabeling g (new index -> old), old cycle 0->1->2->0 is preserved
 # iff g even, or global arrows reverse for odd g. S perm needs preserve orientation if no
 # reversal (identity for TT; any even permutation of C3); negate orientation if reverse.
 perms=[]
 for g in P:
  for rev in (0,1):
   if ncyc and rev!=parity(g):continue
   for s in P:
    if scyc:
     if parity(s)!=rev:continue
    else:
     if s!=((2,1,0) if rev else (0,1,2)):continue
    perms.append((g,s))
 def canon(t):return min(tuple(profile_permute(t[g[i]],s) for i in range(3)) for g,s in perms)
 reps=sorted({canon(t) for t in ordered})
 # ensure every raw bad triple covered by a permitted transformed upper tuple.
 allbad={tuple(ps[i] for i in u) for t in bad for u in I.permutations(t)}
 for t in allbad:
  tt=canon(t)
  # Note canonicalization may change order; test all symmetries explicitly
  assert any(any(all(x<=y for i in range(3) for x,y in zip(t[i],profile_permute(r[g[i]],s))) for g,s in perms) for r in reps)
 print('scyc',scyc,'ncyc',ncyc,'bad unordered',len(bad),'max unordered',len(maxima),'ordered',len(ordered),'orbits',len(reps))
 return reps
if __name__=='__main__':
 d=json.load(open('tt3/results/local7-profiles.json'));out={}
 for scyc in (0,1):
  for ncyc in (0,1):out[f'{scyc}{ncyc}']=branches(scyc,ncyc,d['cyclic' if scyc else 'transitive'])
 Path('tt3/results/15-dom-profiles.json').write_text(json.dumps(out,separators=(',',':')))

#!/usr/bin/env python3
"""Final coverage audit for alternate mandatory-coordinate route; no assumptions
about the completion order of the original third-stage pipeline."""
from audit_search import P,rows,unique,subset,total,lines
import hashlib,itertools,json
b=[int(l,2) for l in lines('published69.txt')]
assert len(b)==len(set(b))==69 and all(x.bit_count()==5 and 0<=x<2**18 for x in b)
assert all((x&y).bit_count()<=2 for x,y in itertools.combinations(b,2))
R,S,T,U=map(rows,['glue-representatives.txt','glue-survivors.txt','point-bound-survivors.txt','branch-unknown.txt'])
assert len(R)==185619 and sum(r[3]for r in R)==646556
assert len(S)==185618 and len(T)==110695 and len(U)==20865
subset(S,R,4);subset(T,S,5);subset(U,T,5)
assert total('glue-point-full.log')[:3]==(len(S),len(S)-len(T),len(T))
assert total('glue-branch-full.log')[:3]==(len(T),len(T)-len(U),len(U))
V=rows('third-cover-pilot-unknown.txt')
assert total('third-cover-full.log')[:3]==(len(U),len(U)-len(V),len(V))
subset(V,U,5);assert V==rows('alt-final/input.txt')
J=[json.loads(l)for l in lines('alt-final.log')]
assert J[0]['input_sha256']==hashlib.sha256((P/'alt-final/input.txt').read_bytes()).hexdigest()
assert J[0]['original_checked']==len(U)and J[0]['original_unknown']==len(V)
W=rows('alt-final/third-hybrid-unknown.txt')
a,c,d,e,f=total('alt-final/hybrid.log')
assert (a,c,d,e,f)==tuple(J[1][k]for k in ['checked','refuted','alive','nodes','timeouts'])
assert(a,c,d)==(len(V),len(V)-len(W),len(W));subset(W,V,5)
print(json.dumps({'valid_lower_69':True,'joint_link_cases':len(R),'simple_refuted':len(R)-len(S),'point_refuted':len(S)-len(T),'branch_refuted':len(T)-len(U),'cover_refuted':len(U)-len(V),'wide_refuted':len(V)-len(W),'unresolved':len(W),'complete_refutation_of_70':not W},indent=2))
if W:raise SystemExit('Further exact work required')
assert sum([len(R)-len(S),len(S)-len(T),len(T)-len(U),len(U)-len(V),len(V)-len(W)])==len(R)
assert not (P/'glue-third-candidate.txt').exists() and not (P/'alt-final/glue-third-candidate.txt').exists() and not (P/'glue-branch-candidate.txt').exists()

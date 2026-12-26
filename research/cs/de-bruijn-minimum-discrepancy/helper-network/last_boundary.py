from residual_halo import *
from collections import defaultdict

def solve(n,input_name=None,tag="last-boundary"):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=100000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 SH.terminal=lambda S:None if blocked(S)else orig_terminal(S)
 SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S)
 P=Palette()
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json')+((f'last-boundary-attached-{n}.json',)if input_name else ()):
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 A=[];U=[];t=monotonic()
 for s in json.load(open(input_name or f'boundary-halo-retry-unresolved-{n}.json')):
  S=cv(s);Vset={coalesce(v)for v in orientations(S)};groups=defaultdict(list)
  for V in sorted(Vset,key=halo_score,reverse=True):
   if P.conflict(V)is None and orig_compatible(V) and reserve_audit(V)[0]:groups[gap(V)].append(V)
  # Interleave gaps and translations, not ten near-identical high-score cuts.
  L=[Q[i]for i in range(max(map(len,groups.values()),default=0))for Q in groups.values()if i<len(Q)]
  print('candidate cuts',len(L),'gap counts',{k:len(v)for k,v in groups.items()},flush=True);found=None
  for limit in (0,4,25,100):
   for j,V in enumerate(L):
    K,_=signature(V)
    if not P.add(V):continue
    H=SH.search_halo(V,P,limit)
    if H is not None:found=[S]+H;print('found',j,'limit',limit,'seconds',round(monotonic()-t,3),'path edges',len(H)-2,flush=True);break
    P.index[K].pop()
   if found:break
   print('pass',limit,'seconds',round(monotonic()-t,3),flush=True)
  if found:A.append(found)
  else:U.append(S)
 print('last boundary',len(A),len(U),'seconds',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'{tag}-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'{tag}-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve(int(sys.argv[1]),*sys.argv[2:])

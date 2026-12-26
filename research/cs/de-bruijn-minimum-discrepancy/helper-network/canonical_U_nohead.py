from canonical_U import *
from time import monotonic
def solve(N):
 C0=json.load(open(f'core/dbsymbolic-core-{N}-5.json'));Z={key(tuple(decode(int(s),N)))for s in C0['next']};Z1=set(Z)
 for C in json.load(open(f'core-forced-contacts-{N}.json')):
  for w,z,v,zz in C['nonstar chain']:Z1.add(key(tuple(w)))
 C=Canon(N,Z1|set(extra_color(N)),extra_color(N));S=normalized_nohead(N);stat=Counter();st=monotonic();R=[];miss=[]
 for j,k in enumerate(sorted(S)):
  if k in Z1:stat['core/bridge']+=1;continue
  P=None
  for w in normalized_sources(k):
   P=C.source(w,limit=100)
   if P:break
  if P:R.append(P);stat['canonical U']+=1
  else:miss.append(k);stat['unresolved']+=1
  if j%100==0:print(N,j,stat,'sec',round(monotonic()-st,3),flush=True)
 print(N,'NOHEAD canonical U',stat,'sec',round(monotonic()-st,3),flush=True)
 json.dump(R,open(f'canonical-U-nohead-{N}.json','w'));json.dump(miss,open(f'canonical-U-nohead-miss-{N}.json','w'))
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):solve(N)

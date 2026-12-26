from triangle_quotient_replay import *
def neighbors(Q, H):
 r=Counter(x^y for x,y in combinations(Q,2));S=sorted(set(Q)-{0})
 # quotient reps via min coset representatives, 256 possible
 G=sorted({min(x^h for h in H) for x in range(1024)})
 out=set();current=tuple(sorted(Q))
 for x in S:
  rem=Q.copy();rem.remove(x);rr=r.copy();cnt=Counter(rem)
  for y in rem:rr[x^y]-=1
  need=[d for d in G if d and rr[d]<4]
  pool=set(G)-set(rem)
  for d in need:
   pool&={y^d for y,c in cnt.items() if c>=4-rr[d]}
   if not pool:break
  for y in pool:
   if y==x:continue
   assert all(rr[d]+cnt[y^d]>=4 for d in need)
   out.add(tuple(sorted(rem+[y])))
 return out
def prep_projected(Q,H):
 # actual H affine root fixed {0,H1,H2}, all singleton labels have arbitrary initial tag0.
 # sorted quotient labels with root repeated3, then reconstruct raw list, and use prepare.
 x,y,z=0,H[1],H[2]
 A0=[0,y,z]+[q for q in Q if q]
 # patch module's A safely for prepare then restore.
 import triangle_quotient_lift as M
 save=M.A;M.A=A0
 try:return M.prepare(H,(x,y,z))
 finally:M.A=save
if __name__=='__main__':
 t=time.time();checked=0;stats=Counter()
 for H,tr,k in json.loads(Path('triangle-lift-eligible.json').read_text()):
  B,ne,E,dat=prepare(tuple(H),tuple(tr));Q=dat[1];H=dat[4]
  NN=neighbors(Q,H);print('projection',H,'neighbors',len(NN),flush=True)
  for cand in NN:
   checked+=1
   BB,ne,E,dat=prep_projected(cand,H)
   if BB is None:stats['xor contradiction']+=1;continue
   stats[f'free {N-3-len(BB)}']+=1
   if N-3-len(BB)<=18:stats.update(check(BB,E,dat))
   else:stats['unresolved']+=1
 print('TOTAL',checked,stats,'sec',time.time()-t)

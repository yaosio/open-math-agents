"""Unrestricted four-word mandatory anchor patterns, A/B exhaustive."""
from direct_ternary_binary import *
from four_anchor_theorem import A,B0,hd
from no_triple_lines import lines
def build4(kind,notriple=False):
 anchors=[tuple(map(int,l)) for l in (A if kind=='A' else B0)];V=[w for w in F if w in anchors or all(hd(w,a)>=3 for a in anchors)];C=CNF(0);X={w:C.var() for w in V}
 for a in anchors:C.add(X[a])
 exact(C,binsum(C,list(X.values())),100)
 ge(C,binsum(C,[X[w] for w in V if sum(x!=0 for x in w)==3]),15)
 groups={}
 for w in V:
  for z in ball(w):groups.setdefault(z,[]).append(X[w])
 cl=set()
 for q in groups.values():cl.update(tuple(sorted((-x,-y))) for x,y in combinations(q,2))
 for q in sorted(cl):C.add(*q)
 for k,cap in [(1,38),(2,18),(3,6 if notriple else 9)]:
  for cc in combinations(range(7),k):
   gg={}
   for w in V:gg.setdefault(tuple(w[j] for j in cc),[]).append(X[w])
   for qq in gg.values():
    bits=binsum(C,qq);le(C,bits,cap)
    if k==1:ge(C,bits,24)
 if notriple:
  for a,b,c in lines():
   if all(F[i] in X for i in (a,b,c)):C.add(*[-X[F[i]] for i in (a,b,c)])
 tag=f'{kind}-{int(notriple)}';f=Path(f'/tmp/a373-direct-four-{tag}.cnf');C.dump(f);return f,C,X,V,anchors
def norm_hints(X,kind,anchors):
 out=[]
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7],dtype=int);D=np.count_nonzero(W[:,None]!=W[None,:],axis=2);deg=np.sum(D==3,axis=1)
   for i in np.argsort(-deg)[:20]:
    R=(W-W[i])%3
    ok=False
    for a,b in combinations(range(7),2):
     NN=[j for j in np.flatnonzero(D[i]==3) if R[j,a] and R[j,b]]
     for J in combinations(NN,3):
      vals={tuple(R[j,[a,b]]) for j in J}
      if len(vals)!=3:continue
      miss=next(p for p in product((1,2),repeat=2) if p not in vals)
      fac=np.ones(7,dtype=int);fac[a]=2*miss[0]%3;fac[b]=2*miss[1]%3
      H=R*fac%3
      jj={tuple(H[j,[a,b]]):j for j in J};js=[jj[(1,1)],jj[(1,2)],jj[(2,1)]]
      u=[next(c for c in range(7) if c not in (a,b) and H[j,c]) for j in js]
      if kind=='A' and len(set(u))==3:
       for j,c in zip(js,u):fac[c]=int(H[j,c])
       pp=[a,b]+u
      elif kind=='B' and u[1]==u[2] and u[0]!=u[1]:
       fac[u[1]]=int(H[js[1],u[1]]);fac[u[0]]=int(H[js[0],u[0]])
       pp=[a,b,u[1],u[0]]
      else:continue
      pp+= [j for j in range(7) if j not in pp]
      V= (R*fac%3)[:,pp];Q={tuple(w) for w in V};assert set(anchors)<=Q and Q<=X.keys()
      out.append((name,int(i),[x if w in Q else -x for w,x in X.items()]));ok=True;break
     if ok:break
    if ok:break
 return out
if __name__=='__main__':
 kind=sys.argv[1];no=bool(int(sys.argv[2]));lim=int(sys.argv[3]);f,C,X,V,anchors=build4(kind,no);print('mode',kind,no,'words',len(V),'vars',C.n,'clauses',len(C.C),flush=True)
 dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=Path(f'/tmp/a373-direct-four-{kind}-{int(no)}.slots');sl.write_text(' '.join(map(str,X.values()))+'\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 H=norm_hints(X,kind,anchors)
 if not H:H=[('none',0,[])]
 for name,i,arr in H:
  if arr:p.stdin.write('P S '+str(len(arr))+' '+' '.join(map(str,arr))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();p.stdin.write(f'S {lim} 0\n');p.stdin.flush();rc,*ret=map(int,p.stdout.readline().split());print(name,i,rc,time.monotonic()-t,flush=True)
  if rc==10:
   S=set(ret);W=[w for w,x in X.items() if x in S];assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:print('UNSAT needs independent proof',flush=True);break
 p.stdin.write('Q\n');p.stdin.flush();p.wait()

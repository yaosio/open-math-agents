"""Exact weighted spectral upper 33 in a fixed-coordinate length-six
slice (27-element kernel). Zero syndrome occupancies allowed."""
import numpy as np,json,math,time,sys
from itertools import combinations,product,permutations
from scipy.optimize import linprog
from coset_five_normalization import P,base,norm
from coset_five_weighted import roots,det
J=json.load(open('/tmp/a373-coset-five-normalization.json'))
V3=np.array(list(product(range(3),repeat=3)),dtype=np.int64);F=list(map(tuple,V3));chars=np.array([x for x in V3[1:] if next(a for a in x if a)==1])
W=np.array(list(product(range(3),repeat=6)),dtype=np.int64);D=np.count_nonzero(W,axis=1);pairs=list(combinations(range(5),2))
COMPS=np.array([tuple(np.diff([-1,*q,38])-1) for q in combinations(range(38),4)],dtype=np.int64);assert np.all(COMPS.sum(axis=1)==34)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def model(i,j):
 r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);H=np.delete(np.array([P[k] for k in s]).T,j,axis=1);cols=list(map(tuple,H.T));sy=W@H.T%3
 assert len({tuple(x) for x in sy})==27
 A=set();ball={tuple([0]*3)}|{tuple(d*x%3 for x in v) for v in cols for d in (1,2)}
 for z in F:A.add((tuple(int(tuple((a-b)%3 for a,b in zip(z,v)) in ball) for v in T),27))
 for v in P:
  k=sum(dot(v,w)!=0 for w in cols);cap=27 if k<=4 else 33
  for c in range(3):A.add((tuple(int(dot(v,w)==c) for w in T),cap))
 RR=np.array([x for x,k in A]);cap=np.array([k for x,k in A]);C=COMPS[np.all(COMPS<=27,axis=1)&np.all(COMPS@RR.T<=cap,axis=1)]
 if not len(C):return C,None
 L=W[np.all(sy==0,axis=1)];assert len(L)==27
 bas=[];span={(0,)*6}
 for w in L:
  if tuple(w) not in span:
   bas.append(w);span={tuple((np.array(t)+d*w)%3) for t in span for d in range(3)}
  if len(span)==27:break
 assert len(bas)==3
 coeff={tuple(v):u for u,v in zip(V3,V3@np.array(bas)%3)}
 T=np.array(T);rep=[W[np.flatnonzero(np.all(sy==a,axis=1))[0]] for a in T];E=[]
 for a,b in pairs:
  Z=W[(D>=1)&(D<=2)&np.all(sy==(T[b]-T[a])%3,axis=1)]
  for z in Z:E.append((a,b,coeff[tuple((z+rep[a]-rep[b])%3)]))
 return C,E
def verify(C,E,ww,ds):
 Q=np.zeros((5,5),dtype=np.int64)
 for k,(i,j,u) in enumerate(E):Q[i,j]+=ww[k];Q[j,i]+=ww[k]
 m=int((np.einsum('ij,jk,ik->i',C,Q,C)-(C*(27-C))@ds).min());mins=[10**60]*5;ok=True
 for a in V3[1:]:
  B=[[(int(ds[i]) if i==j else 0,0) for j in range(5)] for i in range(5)]
  for k,(i,j,u) in enumerate(E):
   x,y=B[i][j];p,q=roots[int(a@u%3)];x+=int(ww[k])*p;y+=int(ww[k])*q;B[i][j]=x,y;B[j][i]=x-y,-y
  for k in range(1,6):
   x,y=det([r[:k] for r in B[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);ok&=x>0
 return m,mins,bool(ok)
def solve(C,E,limit=40):
 if not len(C):return dict(excluded=True,empty=True,counts=0)
 R=C*(27-C);m=len(E);P10=np.array([2*C[:,i]*C[:,j] for i,j in pairs]).T;pind=np.array([pairs.index((i,j)) for i,j,u in E])
 X=np.array([[roots[int(a@u%3)] for i,j,u in E] for a in chars],dtype=np.int64);Z=X[...,0]+X[...,1]*complex(-.5,math.sqrt(3)/2)
 def rows(ids):return np.column_stack([R[ids],-P10[ids][:,pind],np.ones(len(ids))])
 ini=np.unique(np.linspace(0,len(C)-1,12,dtype=int));A=rows(ini);b=np.zeros(len(ini));occ=set(map(int,ini));eq=np.array([[0]*5+[1]*m+[0]])
 for it in range(limit):
  p=linprog([0]*(5+m)+[-1],A_ub=A,b_ub=b,A_eq=eq,b_eq=[m],bounds=[(0,None)]*5+[(-m,m)]*m+[(None,None)],method='highs');assert p.success;d=p.x[:5];ws=p.x[5:5+m]
  Y=np.zeros((len(chars),5,5),complex)
  for k,(i,j,u) in enumerate(E):Y[:,i,j]+=Z[:,k]*ws[k];Y[:,j,i]=Y[:,i,j].conj()
  L,V=np.linalg.eigh(Y+np.diag(d));new=[]
  for k in range(len(Z)):
   for l in range(5):
    if L[k,l]>=-1e-7:break
    v=V[k,:,l];q=[-2*float((v[i].conj()*Z[k,a]*v[j]).real) for a,(i,j,u) in enumerate(E)];new.append(list(-abs(v)**2)+q+[0])
  res=P10@np.bincount(pind,weights=ws,minlength=10)-R@d;actual=float(res.min());slack=max(0,-float(L.min()))
  if actual>918*(slack+0.005):break
  worst=np.argpartition(res,min(15,len(res)-1))[:16];viol=[int(i) for i in worst if i not in occ and p.x[-1]>res[i]+1e-6]
  if not new and not viol:break
  if viol:occ.update(viol);new+=rows(viol).tolist()
  A=np.concatenate([A,new]);b=np.concatenate([b,np.zeros(len(new))])
 den=10000;ww=np.array([int(round(x*den)) for x in ws],dtype=np.int64);ds=np.array([int(math.ceil((x+slack)*den+25)) for x in d],dtype=np.int64)
 m,mins,ok=verify(C,E,ww,ds)
 return dict(counts=len(C),den=den,edges=[(i,j,list(map(int,u))) for i,j,u in E],weights=ww.tolist(),diagonal=ds.tolist(),margin=m,mins=mins,exact_psd=ok,excluded=bool(ok and m>0),it=it)
if __name__=='__main__':
 out=[];t=time.monotonic()
 for i in [38,94,138,144,146,155,158,159,190,204]:
  M=sorted([(len(C),j,C,E) for j in range(7) for C,E in [model(i,j)]],key=lambda q:q[:2])
  for _,j,C,E in M:
   r=solve(C,E,int(sys.argv[1]));out.append(dict(i=i,j=j,**r));print(i,j,'count',r['counts'],'margin',r.get('margin'),'PSD',r.get('exact_psd'),'excluded',r['excluded'],'secs',time.monotonic()-t,flush=True)
   json.dump(out,open('/tmp/a373-coset-five-slice-weighted-results.json','w'))
   if r['excluded']:break
 print('done',time.monotonic()-t,flush=True)

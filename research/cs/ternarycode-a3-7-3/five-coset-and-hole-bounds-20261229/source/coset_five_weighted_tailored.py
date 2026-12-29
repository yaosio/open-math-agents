"""Five-coset generalization of exact weighted Fourier exclusion. The
search proposes weights; all reported exclusions have exact certificate replay."""
from coset_five_occupancy import *
from coset_five_subsupport import counts_strong as counts
import math,sys
V4=np.array(list(product(range(3),repeat=4)),dtype=np.int64)
W=np.array(list(product(range(3),repeat=7)),dtype=np.int64)
D=np.count_nonzero(W,axis=1);roots=[(1,0),(0,1),(-1,-1)]
pairs=list(combinations(range(5),2));chars=np.array([a for a in V4[1:] if next(x for x in a if x)==1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def det(A):
 n=len(A);x=y=0
 for p in permutations(range(n)):
  z=(1,0)
  for i in range(n):z=mul(z,A[i][p[i]])
  if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2:x-=z[0];y-=z[1]
  else:x+=z[0];y+=z[1]
 return x,y
def graph(T,s):
 T=np.array(T);H=np.array([P[i] for i in s]).T;syn=W@H.T%3;L=W[np.all(syn==0,axis=1)];assert len(L)==81
 bas=[];span={(0,)*7}
 for w in L:
  if tuple(w) not in span:
   bas.append(w);span={tuple((np.array(t)+d*w)%3) for t in span for d in range(3)}
  if len(span)==81:break
 assert len(bas)==4
 coeff={tuple(v):u for u,v in zip(V4,V4@np.array(bas)%3)}
 rep=[W[np.flatnonzero(np.all(syn==a,axis=1))[0]] for a in T]
 E=[]
 for i,j in pairs:
  V=W[(D>=1)&(D<=2)&np.all(syn==(T[j]-T[i])%3,axis=1)]
  for v in V:E.append((i,j,coeff[tuple((v+rep[i]-rep[j])%3)]))
 return E
def check(C,E,ww,ds,den):
 Q=np.zeros((5,5),dtype=np.int64)
 for k,(i,j,u) in enumerate(E):Q[i,j]+=ww[k];Q[j,i]+=ww[k]
 margin=int((np.einsum('ij,jk,ik->i',C,Q,C)-(C*(81-C))@ds).min());mins=[10**60]*5;exact=True
 for a in V4[1:]:
  BB=[[(int(ds[i]) if i==j else 0,0) for j in range(5)] for i in range(5)]
  for k,(i,j,u) in enumerate(E):
   x,y=BB[i][j];xx,yy=roots[int(a@u%3)];xx*=int(ww[k]);yy*=int(ww[k]);BB[i][j]=(x+xx,y+yy);BB[j][i]=(x+xx-y-yy,-y-yy)
  for k in range(1,6):
   x,y=det([r[:k] for r in BB[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);exact&=x>0
 return margin,mins,bool(exact)
def solve(T,s,limit=50,C_override=None):
 C,lo=counts(T,s);C=C if C_override is None else C_override;E=graph(T,s);m=len(E);R=C*(81-C)
 if not len(C):return dict(excluded=True,empty=True)
 P10=np.array([2*C[:,i]*C[:,j] for i,j in pairs]).T
 pind=np.array([pairs.index((i,j)) for i,j,u in E]);X=np.array([[roots[int(a@u%3)] for i,j,u in E] for a in chars],dtype=np.int64);Z=X[...,0]+X[...,1]*complex(-.5,math.sqrt(3)/2)
 def rows(ids):return np.column_stack([R[ids],-P10[ids][:,pind],np.ones(len(ids))])
 initial=np.unique(np.linspace(0,len(C)-1,12,dtype=int));A=rows(initial);b=np.zeros(len(initial));occupied=set(map(int,initial))
 eq=np.array([[0]*5+[1]*m+[0]]);rhs=[m]
 for it in range(limit):
  p=linprog([0]*(5+m)+[-1],A_ub=A,b_ub=b,A_eq=eq,b_eq=rhs,bounds=[(0,None)]*5+[(-m,m)]*m+[(None,None)],method='highs');assert p.success
  d=p.x[:5];ws=p.x[5:5+m];Y=np.zeros((len(chars),5,5),complex)
  for a,(i,j,u) in enumerate(E):Y[:,i,j]+=Z[:,a]*ws[a];Y[:,j,i]=Y[:,i,j].conj()
  L,V=np.linalg.eigh(Y+np.diag(d));new=[]
  for a in range(len(Z)):
   for z in range(5):
    if L[a,z]>=-1e-7:break
    v=V[a,:,z];q=[-2*float((v[i].conj()*Z[a,k]*v[j]).real) for k,(i,j,u) in enumerate(E)];new.append(list(-abs(v)**2)+q+[0])
  res=P10@np.bincount(pind,weights=ws,minlength=10)-R@d;actual=float(res.min());slack=max(0,-float(L.min()))
  if actual>8100*(slack+0.005):break
  worst=np.argpartition(res,min(15,len(res)-1))[:16];viol=[int(i) for i in worst if i not in occupied and p.x[-1]>res[i]+1e-6]
  if not new and not viol:break
  if viol:occupied.update(viol);new += rows(viol).tolist()
  A=np.concatenate([A,new]);b=np.concatenate([b,np.zeros(len(new))])
 den=10000;ww=np.array([int(round(x*den)) for x in ws],dtype=np.int64)
 ds=np.array([int(math.ceil((x+slack)*den+30)) for x in d],dtype=np.int64)
 margin,mins,exact=check(C,E,ww,ds,den)
 return dict(counts=len(C),lo=lo.tolist(),den=den,edges=[(i,j,list(map(int,u))) for i,j,u in E],weights=ww.tolist(),diagonal=ds.tolist(),margin=margin,mins=mins,exact_psd=exact,excluded=bool(exact and margin>0),it=it,numeric=float(p.x[-1]),actual=actual)

if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'))
 prev=json.load(open('/tmp/a373-coset-five-weighted-127-181.json'));out=[]
 for i in [146,129]:
  r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);C,lo=counts(T,s)
  old=next(x for x in prev if x['i']==i)
  def residual(r,C):
   Q=np.zeros((5,5),dtype=np.int64)
   for a,(i,j,u) in enumerate(r['edges']):Q[i,j]+=r['weights'][a];Q[j,i]+=r['weights'][a]
   return np.einsum('ij,jk,ik->i',C,Q,C)-(C*(81-C))@np.array(r['diagonal'])
  z=residual(old,C);bad=C[z<=0]
  print('case',i,'full strong count',len(C),'remaining',len(bad),'worst',C[np.argmin(z)].tolist(),flush=True)
  # Most difficult occupancy under the uniform certificate: can a certificate
  # tailored to just this row rule it out? If yes, reuse across all survivors.
  for it in range(4):
   v=solve(T,s,90,bad[np.argmin(residual(old,bad)):np.argmin(residual(old,bad))+1])
   print('tailored',i,it,v['margin'],v['numeric'],v['exact_psd'],'excluded',v['excluded'],flush=True)
   if not(v['exact_psd'] and v['excluded']):break
   z=residual(v,bad);print('covered',int((z>0).sum()),'remaining',int((z<=0).sum()),flush=True)
   out.append(dict(i=i,case=i,**v));bad=bad[z<=0]
   if not len(bad):break
  json.dump(out,open('/tmp/a373-coset-five-tailored.json','w'))

"""Strengthened spectral certificates: conflict weights arbitrary; all
other off-diagonal edges get nonpositive weights grouped by endpoints and
Hamming distance. An independent set has f^T A <=0, preserving the bound."""
from coset_five_weighted_fast import *
from coset_five_subsupport import counts_strong
def expanded(T,s):
 T=np.array(T);H=np.array([P[i] for i in s]).T;syn=W@H.T%3;L=W[np.all(syn==0,axis=1)]
 bas=[];span={(0,)*7}
 for w in L:
  if tuple(w) not in span:
   bas.append(w);span={tuple((np.array(t)+d*w)%3) for t in span for d in range(3)}
  if len(span)==81:break
 assert len(bas)==4
 rep=[W[np.flatnonzero(np.all(syn==a,axis=1))[0]] for a in T]
 E=graph(T.tolist(),s);G=[(i,j,[u],1) for i,j,u in E]
 for i,j in combinations(range(5),2):
  D0=np.count_nonzero((V4@np.array(bas)+rep[j]-rep[i])%3,axis=1)
  for d in range(3,8):
   us=V4[D0==d]
   if len(us):G.append((i,j,list(us),-1))
 for i in range(5):
  D0=np.count_nonzero(V4@np.array(bas)%3,axis=1)
  for d in range(3,8):
   us=V4[D0==d]
   if len(us):G.append((i,i,list(us),-1))
 return G,len(E)
def solve_neg(T,s,C_override=None,limit=50):
 C,lo=counts_strong(T,s);C=C if C_override is None else C_override
 G,m=expanded(T,s);n=len(G);R=C*(81-C)
 # group weights are nonnegative on allowed edges, sign=-1 stores negative.
 Qg=np.array([(2 if i!=j else 1)*sign*len(us)*C[:,i]*C[:,j] for i,j,us,sign in G]).T
 X=np.array([[tuple(sum(z[k] for z in vals)*sign for k in range(2)) for i,j,us,sign in G for vals in [[roots[int(a@u%3)] for u in us]]] for a in chars],dtype=np.int64)
 Z=X[...,0]+X[...,1]*complex(-.5,math.sqrt(3)/2)
 def rows(ids):return np.column_stack([R[ids],-Qg[ids],np.ones(len(ids))])
 initial=np.unique(np.linspace(0,len(C)-1,16,dtype=int));A=rows(initial);b=np.zeros(len(initial));occupied=set(map(int,initial))
 eq=np.array([[0]*5+[1]*m+[0]*(n-m)+[0]]);rhs=[m]
 for it in range(limit):
  p=linprog([0]*(5+n)+[-1],A_ub=A,b_ub=b,A_eq=eq,b_eq=rhs,bounds=[(0,None)]*5+[(-m,m)]*m+[(0,m)]*(n-m)+[(None,None)],method='highs');assert p.success
  d=p.x[:5];ws=p.x[5:5+n];Y=np.zeros((len(chars),5,5),complex)
  for k,(i,j,us,sign) in enumerate(G):
   Y[:,i,j]+=Z[:,k]*ws[k]
   if i!=j:Y[:,j,i]=Y[:,i,j].conj()
  L,V=np.linalg.eigh(Y+np.diag(d));new=[]
  for a in range(len(Z)):
   for j in range(5):
    if L[a,j]>=-1e-7:break
    v=V[a,:,j];q=[-(2 if i!=j else 1)*float((v[i].conj()*Z[a,k]*v[j]).real) for k,(i,j,us,sign) in enumerate(G)];new.append(list(-abs(v)**2)+q+[0])
  res=Qg@ws-R@d;actual=float(res.min());slack=max(0,-float(L.min()))
  if actual>8100*(slack+0.02):break
  worst=np.argpartition(res,min(15,len(res)-1))[:16];viol=[int(i) for i in worst if i not in occupied and p.x[-1]>res[i]+1e-6]
  if not new and not viol:break
  if viol:occupied.update(viol);new+=rows(viol).tolist()
  A=np.concatenate([A,new]);b=np.concatenate([b,np.zeros(len(new))])
  if it%10==0:print('iter',it,'numeric',p.x[-1],'actual',actual,'slack',slack,flush=True)
 den=10000;ww=np.array([int(round(x*den)) for x in ws],dtype=np.int64)
 # conservative integer diagonal inflation; exact PSD check determines validity.
 ds=np.array([int(math.ceil((x+slack)*den+150)) for x in d],dtype=np.int64)
 margin=int((Qg@ww-R@ds).min());mins=[10**100]*5;exact=True
 for a in V4[1:]:
  BB=[[(int(ds[i]) if i==j else 0,0) for j in range(5)] for i in range(5)]
  for k,(i,j,us,sign) in enumerate(G):
   ar=[roots[int(a@u%3)] for u in us];x,y=BB[i][j];x+=sign*int(ww[k])*sum(z[0] for z in ar);y+=sign*int(ww[k])*sum(z[1] for z in ar);BB[i][j]=(x,y)
   if i!=j:BB[j][i]=(x-y,-y)
  for k in range(1,6):
   x,y=det([row[:k] for row in BB[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);exact&=x>0
 print('FINAL groups',n,'it',it,'margin',margin,'PSD',exact,'numeric',p.x[-1],'actual',actual,flush=True)
 return dict(counts=len(C),weights=ww.tolist(),diagonal=ds.tolist(),groups=[(i,j,[list(map(int,u)) for u in us],sign) for i,j,us,sign in G],den=den,margin=margin,mins=mins,exact_psd=bool(exact),excluded=bool(exact and margin>0))
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));i=146;r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);v=solve_neg(T,s,np.array([[24,24,14,14,24]],dtype=np.int64),50)
 json.dump(v,open('/tmp/a373-coset-five-negative-146-single.json','w'))

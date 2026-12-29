"""General edge-shift-weighted Fourier bound: every intercoset conflict
translation may receive its own weight. Exact rational PSD certificates."""
from pathlib import Path
s=Path(__file__).with_name('coset_tetra_weighted_spectral.py').read_text();s=s[:s.index('def run(s):')].replace('return C,Q,np.array(B,dtype=np.int64),weights','return C,Q,np.array(B,dtype=np.int64),weights,shifts');exec(s)
pairs=list(combinations(range(4),2))
def run3(s):
 C,Q,B,w,shifts=blocks(s);R=C*(81-C)
 E=[(i,j,u) for i,j in pairs for u in shifts[i,j]];m=len(E)
 N=np.array([2*C[:,i]*C[:,j] for i,j,u in E]).T
 X=np.array([[roots[int(a@u%3)] for i,j,u in E] for a in V4[1:]],dtype=np.int64)
 Z=X[...,0]+X[...,1]*complex(-.5,math.sqrt(3)/2)
 O=np.column_stack([R,-N,np.ones(len(C))])
 initial=np.unique(np.linspace(0,len(C)-1,12,dtype=int));A=O[initial];b=np.zeros(len(initial));occupied=set(map(int,initial))
 eq=np.array([[0]*4+[1]*m+[0]]);rhs=[m]
 for it in range(150):
  p=linprog([0]*(4+m)+[-1],A_ub=A,b_ub=b,A_eq=eq,b_eq=rhs,bounds=[(0,None)]*4+[(0,m)]*m+[(None,None)],method='highs');assert p.success
  d=p.x[:4];ws=p.x[4:4+m];Y=np.zeros((80,4,4),complex)
  for a,(i,j,u) in enumerate(E):Y[:,i,j]+=Z[:,a]*ws[a];Y[:,j,i]=Y[:,i,j].conj()
  L,V=np.linalg.eigh(Y+np.diag(d));new=[]
  for a in range(len(Z)):
   if L[a,0]>=-1e-7:continue
   v=V[a,:,0];q=[-2*float((v[i].conj()*Z[a,k]*v[j]).real) for k,(i,j,u) in enumerate(E)];new.append(list(-abs(v)**2)+q+[0])
  res=N@ws-R@d;actual=float(res.min())
  if actual>8100*(max(0,-float(L.min()))+0.005):break
  worst=np.argsort(res)[:32];viol=[int(i) for i in worst if i not in occupied and p.x[-1]>res[i]+1e-6]
  if not new and not viol:break
  if viol:occupied.update(viol);new += O[viol].tolist()
  A=np.concatenate([A,new]);b=np.concatenate([b,np.zeros(len(new))])
  if it%25==0:print('iter',it,'LP margin',p.x[-1],'actual',actual,'min eigen',L.min(),'occupancy constraints',len(occupied),flush=True)
 den=10000;ww=np.array([int(round(x*den)) for x in ws],dtype=np.int64)
 ds=np.array([int(math.ceil((x+max(0,-float(L.min())))*den+20)) for x in d],dtype=np.int64)
 margin=int((N@ww-R@ds).min());mins=[10**50]*4;exact=True
 for a,M in enumerate(X):
  BB=[[(int(ds[i]) if i==j else 0,0) for j in range(4)] for i in range(4)]
  for k,(i,j,u) in enumerate(E):
   x,y=BB[i][j];xx,yy=map(int,M[k]);xx*=int(ww[k]);yy*=int(ww[k]);BB[i][j]=(x+xx,y+yy);BB[j][i]=(x+xx-y-yy,-y-yy)
  for k in range(1,5):
   x,y=det([r[:k] for r in BB[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);exact&=x>0
 print(s,'iter',it,'m',m,'margin',margin,'PSD',exact,'numeric',p.x[-1],flush=True)
 return dict(s=s,counts=len(C),face_weights=w,den=den,edges=[(i,j,list(map(int,u))) for i,j,u in E],weights=ww.tolist(),diagonal=ds.tolist(),margin=margin,mins=mins,exact_psd=bool(exact),excluded=bool(exact and margin>0))
out=[]
for s in live:
 if s in {(0,1,3,5,7,9,12),(0,1,5,7,8,9,12),(0,1,5,8,10,11,12),(0,1,2,6,8,9,10),(0,1,5,7,8,9,11),(0,1,5,8,9,10,12)}:continue
 out.append(run3(s));json.dump(out,open('/tmp/a373-coset-tetra-individual-spectral-lazy.json','w'))

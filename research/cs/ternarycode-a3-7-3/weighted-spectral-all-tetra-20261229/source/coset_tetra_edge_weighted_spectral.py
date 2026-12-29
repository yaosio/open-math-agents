"""Optimize nonnegative intercoset-pair edge weights and diagonal PSD shifts.
No numerical result is treated as a proof: exact Eisenstein minors and
integer occupancy residuals establish any exclusion."""
from pathlib import Path
s=Path(__file__).with_name('coset_tetra_weighted_spectral.py').read_text();exec(s[:s.index('def run(s):')])
pairs=list(combinations(range(4),2))
def run2(s):
 C,Q,B,w=blocks(s);R=C*(81-C);Z=B[...,0]+B[...,1]*complex(-.5,math.sqrt(3)/2)
 N=np.array([2*Q[i,j]*C[:,i]*C[:,j] for i,j in pairs]).T
 A=np.column_stack([R,-N,np.ones(len(C))]);b=np.zeros(len(C))
 eq=np.array([[0]*4+[1]*6+[0]]);rhs=[6]
 for it in range(80):
  p=linprog([0]*10+[-1],A_ub=A,b_ub=b,A_eq=eq,b_eq=rhs,bounds=[(0,None)]*4+[(0,6)]*6+[(None,None)],method='highs');assert p.success
  d=p.x[:4];ws=p.x[4:10];Y=np.zeros((80,4,4),complex)
  for a,(i,j) in enumerate(pairs):Y[:,i,j]=Z[:,i,j]*ws[a];Y[:,j,i]=Y[:,i,j].conj()
  E,V=np.linalg.eigh(Y+np.diag(d));new=[]
  for a in range(len(Z)):
   if E[a,0]>=-1e-7:continue
   v=V[a,:,0];q=[-2*float((v[i].conj()*Z[a,i,j]*v[j]).real) for i,j in pairs];new.append(list(-abs(v)**2)+q+[0])
  if not new:break
  A=np.concatenate([A,new]);b=np.concatenate([b,np.zeros(len(new))])
 den=10000;ww=np.array([int(round(x*den)) for x in ws],dtype=np.int64)
 # rounding one weight by <=1/2 unit, row sum of perturbations at most
 # half the sum of conflict counts. A shift by +16 integer units dominates.
 ds=np.array([int(math.ceil(x*den+16)) for x in d],dtype=np.int64)
 margin=int((N@ww-R@ds).min());mins=[10**50]*4;exact=True
 for M in B:
  BB=[[(int(ds[i]) if i==j else 0,0) for j in range(4)] for i in range(4)]
  for a,(i,j) in enumerate(pairs):
   BB[i][j]=tuple(int(ww[a])*int(z) for z in M[i,j]);BB[j][i]=tuple(int(ww[a])*int(z) for z in M[j,i])
  for k in range(1,5):
   x,y=det([r[:k] for r in BB[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);exact&=x>0
 print(s,'iter',it,'weights',ww.tolist(),'diag',ds.tolist(),'margin',margin,'PSD',exact,'numeric',p.x[-1],flush=True)
 return dict(s=s,counts=len(C),face_weights=w,Q=Q.tolist(),den=den,weights=ww.tolist(),diagonal=ds.tolist(),margin=margin,mins=mins,exact_psd=bool(exact),excluded=bool(exact and margin>0))
skip={(0,1,3,5,7,9,12),(0,1,5,7,8,9,12),(0,1,5,8,10,11,12)}
out=[]
for s in live:
 if s in skip:continue
 out.append(run2(s));json.dump(out,open('/tmp/a373-coset-tetra-edge-weighted-spectral.json','w'))

"""Necessary LP for five surviving shared-plane S profiles: one binary choice per plane marginal."""
import itertools,collections,json,time,numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
Sprof=json.load(open('a49-19-shared-plane-spectrum-keep.json'))
R=json.load(open('a49-19-root8-orbits.json'));template=R[91]
N=[];rows=[]
for l in open('a49-19-root8-spectrum.log'):
 if l.startswith('KEEP '):rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  s=l.split()
  if int(s[1])==91 and int(s[3])==0:N=[n for n in rows if n[0]==4]
  rows=[]
assert len(N)==2
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
def quotient(a,b,c):
 B=[a,b,c];S={0,a,b,c,a^b,a^c,b^c,a^b^c}
 for v in (1,2,4,8,16,32,64):
  if v in S:continue
  B.append(v);S|={x^v for x in S}
 f={}
 for m in range(128):
  x=0
  for i,v in enumerate(B):
   if m>>i&1:x^=v
  f[x]=m>>3
 return f
def setup(S):
 U=set(S);Q=[]
 for a,b,c in itertools.combinations(S,3):
  d=a^b^c
  if d not in S or d<=c:continue
  U|={a^b,a^c,b^c}
  f=quotient(a,b,c);cols=tuple(sorted(f[x]for x in S if f[x]))
  g=next(g for g in G if tuple(sorted(g[v]for v in template))==cols)
  Y=[]
  for n in N:
   z=[0]*16
   for i,x in enumerate(n):z[g[i]]=x
   Y.append(z)
  Q.append((f,Y))
 V=sorted(set(range(1,128))-U);M=len(V)+len(Q)
 # Unknown even-side singleton n_x and one choice bit per plane.
 F=[[1]*len(V)+[0]*len(Q)];f=[26];A1=[];b=[]
 for i in range(M):
  a=[0]*M;a[i]=1;A1.append(a);b.append(1)
 for i,(p,Y)in enumerate(Q):
  for j in range(1,16):
   r=[int(p[x]==j)for x in V]+[0]*len(Q);r[len(V)+i]=Y[0][j]-Y[1][j];F.append(r);f.append(Y[0][j])
 # Coverage and upper slack.
 C=collections.Counter(S);C[0]+=4
 for j in range(128):
  r=[C[j^x]for x in V]+[0]*len(Q);A1.append([-v for v in r]);b.append(4*C[j]-4)
 # Fourier cap, parity centroid0 projected even-side makes y≡2 mod4 at each nonzero char.
 # Use a linear bound alone (residue could be built using extra integrality variables).
 for u in range(1,128):
  x=sum(n*(-1)**((v&u).bit_count()%2)for v,n in C.items());lim=11-abs(x)
  r=[(-1)**((v&u).bit_count()%2)for v in V]+[0]*len(Q)
  A1.extend([r,[-v for v in r]]);b.extend([lim-4,lim+4])
 return V,Q,A1,b,F,f
def cert(A,b,F,f):
 # standard exact rational Farkas extraction.
 AA=np.asarray(A,float);bb=np.asarray(b,float);FF=np.asarray(F,float);ff=np.asarray(f,float)
 sa=np.maximum(abs(AA).max(axis=1),abs(bb));sa[sa==0]=1
 sf=np.maximum(abs(FF).max(axis=1),abs(ff));sf[sf==0]=1
 X=AA/sa[:,None];Y=FF/sf[:,None]
 r=linprog(np.r_[bb/sa,ff/sf,-ff/sf],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(len(A[0])),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return None
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for M in [10**k for k in range(6,19,2)]:
  q=[max(0,int(round(v*M)))for v in x];w=[int(round(v*M))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,q))+sum(a[i]*v for a,v in zip(F,w))for i in range(len(A[0]))]
  for i,v in enumerate(vals):q[i]+=max(0,-v)
  rhs=sum(a*v for a,v in zip(b,q))+sum(a*v for a,v in zip(f,w))
  if rhs<0:return q,w
if __name__=="__main__":
 for i,S,c in Sprof:
  t=time.monotonic();V,Q,A,b,F,f=setup(S);Nvar=len(A[0]);r=linprog(np.zeros(Nvar),A_ub=A,b_ub=b,A_eq=F,b_eq=f,bounds=(0,None),method='highs')
  print(i,'variables',Nvar,'LP',r.status,flush=True)
  if r.status==2:
   C=cert(A,b,F,f);print('cert',bool(C),flush=True)
   if C:json.dump({'A':A,'b':b,'F':F,'f':f,'cert':C},open(f'a49-19-shared-plane-{i}-cert.json','w'))
  else:
   r=milp(np.zeros(Nvar),integrality=np.ones(Nvar),bounds=Bounds(0,1),constraints=[LinearConstraint(A,-np.inf,b),LinearConstraint(F,f,f)],options={'time_limit':10})
   print(i,'MIP',r.status,'sec',round(time.monotonic()-t,2),flush=True)
   if r.success:print('KEEP U',[x for x,v in zip(V,r.x)if v>.5],flush=True)

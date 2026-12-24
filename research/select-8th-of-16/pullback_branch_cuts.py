"""Test lifting explicit child cuts into branch parent. Candidate transformations
are checked for ideal/filter, rank, strength, and explicit relation inclusion.
Free skip is classified separately; it is not a certificate rule yet."""
import gzip,json,sys,time,collections
from projection_bound import below,bits,induced,add,reduce
from disk_oracle import normalize
from chronological_dominance import inclusion
def cut(P,D,U,k):
 n=len(P);B=below(P);full=(1<<n)-1
 if D&U or (D|U)&~full:return
 if any(B[x]&~D for x in bits(D)) or any(P[x]&~U for x in bits(U)):return
 S=full^(D|U);h=k-D.bit_count()
 if not 1<=h<=S.bit_count():return
 X=sum(1<<i for i in bits(D) if not(P[i]&~U))
 Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
 return S,h,X,Y,X.bit_count()+Y.bit_count(),induced(P,S)
def maps(P,k,Q,j):
 if len(P)!=len(Q):return
 for rev in [False,True]:
  if (len(P)+1-k if rev else k)!=j:continue
  A=below(P) if rev else P
  f=inclusion(A,Q)
  if f is not None:
   assert sorted(f)==list(range(len(P)))
   assert all(Q[f[x]]>>f[y]&1 for x,row in enumerate(A) for y in bits(row))
   yield f,rev
def ref_target(ref,N):
 if ref[0]=='node':
  r=N[tuple(ref[1:])]
  return tuple(r['P']),r['k'],r['b']+1
 return tuple(ref[2]),ref[3],ref[4]
def eligible(x,y,D,U,S,X,Y):
 m=(1<<x)|(1<<y)
 if m&S==m:return False
 if m&D==m:return m&X!=m
 if m&U==m:return m&Y!=m
 if m&D and m&U:return True
 if m&D:return not(m&X)
 if m&U:return not(m&Y)
 return False
def lift(P,k,b,m,N):
 _,x,y,side,r=m
 if r[0]!='node':return
 R=N[tuple(r[1:])]
 if R['rule'][0]!='project':return
 Q=add(P,x,y) if side==0 else add(P,y,x)
 n=len(P);B=below(Q)
 D0=sum(1<<i for i in range(n) if Q[i].bit_count()>n-k)
 U0=sum(1<<i for i in range(n) if B[i].bit_count()>=k)
 S0=((1<<n)-1)^(D0|U0);em=list(bits(S0))
 q=induced(Q,S0);j=k-D0.bit_count()
 T=tuple(R['P']);h=R['k'];_,Dt,Ut,ct,rr=R['rule']
 A,a,v=ref_target(rr,N)
 for f,rev in maps(q,j,T,h):
  D=D0|sum(1<<em[i] for i in range(len(q)) if (Ut if rev else Dt)>>f[i]&1)
  U=U0|sum(1<<em[i] for i in range(len(q)) if (Dt if rev else Ut)>>f[i]&1)
  C=cut(P,D,U,k)
  if C is None:continue
  S,j,X,Y,c,q0=C;em2=list(bits(S))
  if S>>x&1 and S>>y&1:
   mode='retained';u,w=em2.index(x),em2.index(y)
   q1=add(q0,u,w) if side==0 else add(q0,w,u)
  else:
   mode='extra' if eligible(x,y,D,U,S,X,Y) else 'freeSkip'
   if mode=='freeSkip':c=0
   q1=q0
  if v<b-c:continue
  q1,j1=normalize(q1,j);A1,a1=normalize(A,a)
  if not any(maps(q1,j1,A1,a1)):continue
  return [mode,x,y,D,U,c,side,rr]
def refs(R):
 t,*w=R['rule']
 if t=='project':return [w[3]]
 if t=='opening':return [w[1]]
 if t=='ref':return [w[0]]
 if t=='adjacent-median':return [w[0]]
 if t=='branch':return [m[-1] for m in w[0]]
 return []
def main():
 t=time.monotonic()
 with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
 N={(s,i):R for s,i,R in G['nodes']};counts=collections.Counter()
 for s,i,R in G['nodes']:
  if R['rule'][0]!='branch':continue
  P=tuple(R['P']);k=R['k'];b=R['b'];new=[]
  for m in R['rule'][1]:
   if m[0]=='direct':
    counts['direct']+=1
    r=m[-1];counts['direct to project']+=int(r[0]=='node' and N[tuple(r[1:])]['rule'][0]=='project')
    a=lift(P,k,b,m,N)
    if a:
     counts[a[0]]+=1;m=a
   new.append(m)
  R['rule'][1]=new
  counts['branches']+=1
  if counts['branches']%5000==0:print(counts,'sec',round(time.monotonic()-t,1),flush=True)
 need=set();todo=[tuple(G['root'])]
 while todo:
  key=todo.pop()
  if key in need:continue
  need.add(key)
  todo.extend(tuple(r[1:]) for r in refs(N[key]) if r[0]=='node')
 print('before',len(N),'after',len(need),counts,'sec',time.monotonic()-t,flush=True)
 G['nodes']=[x for x in G['nodes'] if tuple(x[:2]) in need]
 with gzip.open(sys.argv[2],'wt',compresslevel=3) as f:json.dump(G,f,separators=(',',':'))
if __name__=='__main__':main()

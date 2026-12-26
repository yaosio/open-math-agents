"""Adaptive zero/positive partition of independent pump variables.
All discharged branches are checked for every parameter value.
Unresolved leaves are never counted as proofs."""
from symbolic_attach_sorted import *
from near_symbolic_bases import canonseg
from pathlib import Path
def partition(S,limit=10,maxsplit=5):
 work=[(S,0)];OK=[];NO=[];C=Counter()
 while work:
  V,depth=work.pop();w,P=expand_base(V);d=len(P[0]);N=len(w)
  H,why=search(V,limit)
  if H is not None:
   OK.append((V,H));C['proved']+=1;continue
  if not d:
   NO.append((V,why));C['finite '+why]+=1;continue
  if depth>=maxsplit:
   NO.append((V,why));C['symbolic '+why]+=1;continue
  deficit=[max(0,2-w.count(a))for a in (0,1,2)]
  weights=[sum(p[i]for a,p in zip(w,P)if a==k)for i in range(d)for k in ()]
  # Prefer variables that directly add currently missing letters;
  # otherwise favor large base extension to provide editing space.
  k=max(range(d),key=lambda i:(sum(min(deficit[a],sum(p[i]for x,p in zip(w,P)if x==a))for a in range(3)),sum(p[i]for p in P)))
  zero=canonseg([(a,l,B[:k]+B[k+1:])for a,l,B in V])
  pos=canonseg([(a,l+B[k],B)for a,l,B in V])
  work.append((zero,depth+1));work.append((pos,depth+1))
 return OK,NO,C
def solve(name,lim,maxsplit):
 S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))]
 st=time.monotonic();C=Counter();out=[];no=[];whole=0;cache={}
 for j,s in enumerate(S):
  # Dedup repeated templates across catalogues and branches.
  A,B,D=partition(s,lim,maxsplit);out.extend(A);no.extend(B);C.update(D);whole+=not B
  if j%200==0:print('progress',name,j,'fully covered',whole,C,'seconds',round(time.monotonic()-st,3),flush=True)
 print('ALL',name,len(S),'fully covered',whole,C,'seconds',round(time.monotonic()-st,3),flush=True)
 json.dump(out,open(name+'-symbolic-partition-attached.json','w'),separators=(',',':'));json.dump(no,open(name+'-symbolic-partition-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))

"""Exact direct repair of a 100-word arrangement with exactly one conflicting pair."""
from direct_ternary_packing import F,ix
from cnf_counter import CNF
from binary_count import binsum,exact
from mixed_projection_extension import run
from itertools import combinations
import numpy as np,sys,json,time
from pathlib import Path
def model(W,r):
 sys.setrecursionlimit(10000)
 A=np.array([F[x] for x in W]);E=np.count_nonzero(A[:,None,:]!=A[None,:,:],axis=2);bad=[(i,j) for i,j in combinations(range(100),2) if E[i,j]<3];assert len(bad)==1
 conflict={i for e in bad for i in e}
 import subprocess
 p=subprocess.run(['/tmp/a373-aligned-defect-kernel-fast',str(r)],input=' '.join(map(str,W))+'\n',text=True,capture_output=True);assert p.returncode==0,p.stderr
 lines=p.stdout.splitlines();orig,n,rounds=map(int,lines[0].split());out=[];bm={}
 for line in lines[1:n+1]:
  w,lo,hi=map(int,line.split());m=lo|(hi<<64);out.append(w);bm[w]=[j for j in range(100) if m>>j&1]
 C=CNF(0);X=[C.var() for _ in range(100)];Y={x:C.var() for x in out};[C.add(X[i],X[j]) for i,j in bad];C.exact(X,r);C.exact(list(Y.values()),r)
 for x,y in Y.items():
  for d in bm[x]:C.add(-y,X[d])
 for i in range(100):
  if i not in conflict:C.add(-X[i],C.count([Y[x] for x in out if i in bm[x]],2))
 for l in lines[n+1:]:
  i,j=map(int,l.split());C.add(-Y[out[i]],-Y[out[j]])
 return C,X,Y,orig,n,rounds,tuple(sorted(conflict))
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);maxr=int(sys.argv[4]);data=json.load(open('/tmp/a373-aligned-new-near100.json'));R=[]
 for r in range(int(sys.argv[5]),maxr+1):
  for i,W in enumerate(data):
   if r==7 and i<2:continue # independently verified by original slow run
   t=time.monotonic();C,X,Y,n,k,rounds,conf=model(W,r);f=Path(f'../scratch-cache/aligned-fast-defect-budget-{i}-r{r}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
   print(i,r,'eligible',n,'kernel',k,'rounds',rounds,'rc',rc,ok,'sec',round(sec,4),'prep',round(time.monotonic()-t-sec,4),flush=True)
   if rc==10:
    M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[F[w] for j,w in enumerate(W) if X[j] not in M]+[F[w] for w,x in Y.items() if x in M]
    assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);sys.exit(0)
   R.append(dict(i=i,r=r,eligible=n,kernel=k,rounds=rounds,status=rc,verified=ok,sec=sec));json.dump(R,open('/tmp/a373-aligned-fast-defect-budget-manifest.json','w'),indent=2)

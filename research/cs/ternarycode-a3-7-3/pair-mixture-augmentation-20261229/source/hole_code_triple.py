"""Test exact unions of three diverse verified 99-code parents; candidate
selection is a pilot, not a complete classification."""
import numpy as np,random,subprocess,json,sys,time,itertools
from pathlib import Path
F=np.array(list(itertools.product(range(3),repeat=7)));D=np.count_nonzero(F[:,None]!=F[None,:],axis=2).astype(np.uint8)
P=[set(w) for w in json.load(open('/tmp/a373-recombined-99-codes.json'))];assert all(len(A)==99 and np.all(D[np.ix_(list(A),list(A))]+100*np.eye(99)>=3) for A in P)
rng=random.Random(20261229);N=len(P);seen=set();t=time.monotonic();results=[];count=0
p=subprocess.Popen(['/tmp/a373-union-vertex-cover','250'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
while count<int(sys.argv[1]):
 i=rng.randrange(N);A=P[i];js=rng.sample([j for j in range(N) if j!=i],min(12,N-1))
 # Prefer parents with meaningful novel words but moderate union size.
 j=min(js,key=lambda j:abs(len(A|P[j])-122));B=P[j];U=A|B
 ks=rng.sample([k for k in range(N) if k not in (i,j)],min(20,N-2));k=max(ks,key=lambda k:min(20,len(P[k]-U))-0.3*max(0,len(P[k]|U)-150));C=P[k]
 V=tuple(sorted(U|C))
 if V in seen or len(V)<100:continue
 seen.add(V);count+=1
 p.stdin.write(str(len(V))+' '+' '.join(map(str,V))+'\n');p.stdin.flush();q=p.stdout.readline().split();assert q
 rc,nodes=int(q[0]),int(q[1]);rt=float(q[2]);results.append((i,j,k,len(V),rc,nodes,rt))
 if rc==10:
  W=list(map(int,q[3:]))[:100];assert len(W)==len(set(W))==100 and np.all(D[np.ix_(W,W)]+100*np.eye(100)>=3)
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[x])) for x in W)+'\n');print('ANSWER VERIFIED',flush=True);break
 if count%100==0:print('triple pilot',count,'exact excluded',sum(x[4]==20 for x in results),'unknown',sum(x[4]==0 for x in results),'max nodes',max(x[5] for x in results),'elapsed',time.monotonic()-t,flush=True)
p.stdin.close();p.wait();json.dump(results,open('/tmp/a373-hole-triple-results.json','w'));print('total',count,'elapsed',time.monotonic()-t,flush=True)

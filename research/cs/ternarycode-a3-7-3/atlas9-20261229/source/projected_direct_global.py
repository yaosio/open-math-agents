"""Exact unrestricted direct SAT: projected occupancy and both erased ternary labels together."""
from pathlib import Path
from projection2_exact_swap import *
from projected_ball_prune import N
import json,sys,time,subprocess
def build(mode):
 mf=Path('/tmp/a373-global-projected-lazy-master.cnf');sf=Path('/tmp/a373-global-projected-lazy-sign.cnf')
 m=mf.read_text().splitlines();s=sf.read_text().splitlines();mn=int(m[0].split()[2]);sn=int(s[0].split()[2]);shift=sn-244
 def remap(l):
  return ' '.join(str((abs(v)+shift)*(1 if v>0 else -1) if abs(v)>244 else v) for v in map(int,l.split()))
 cl=s[1:]+[remap(l) for l in m[1:]]
 for k in range(6,int(mode)+1):
  for q in json.load(open(f'/tmp/a373-connected-atlas-k{k}-cuts.json')):cl.append(' '.join(str(-x-2) for x in q)+' 0')
 f=Path(f'/tmp/a373-direct-global-atlas{mode}.cnf');f.write_text(f'p cnf {mn+shift} {len(cl)}\n'+'\n'.join(cl)+'\n');return f,mn+shift,len(cl)
def seeds():
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7],dtype=int)
   for er in [(0,1),(0,2),(0,4)]:
    pp=[i for i in range(7) if i not in er];Q=W[:,pp];V=[ix[tuple(w)] for w in Q];U=set(V)
    a,b=next((i,j) for i in range(99) if len(N[V[i]]&U)>=2 for j in range(99) if V[j] in N[V[i]])
    c=int(np.flatnonzero(Q[a]!=Q[b])[0]);perm=[pp[c]]+[pp[j] for j in range(5) if j!=c]+list(er)
    R=(W-W[a])%3;R=(R*np.where(R[b]==2,2,1))%3;R=R[:,perm]
    assert tuple(R[a])==(0,)*7 and tuple(R[b])==(1,0,0,0,0,1,1)
    # Canonical soft hint consistent with remaining-coordinate order.
    for i in range(1,5):
     if np.sum(R[:,i]==2)>np.sum(R[:,i]==1):R[:,i]=(-R[:,i])%3
    rr=sorted(range(1,5),key=lambda i:np.sum(R[:,i]==0));R=R[:,[0]+rr+[5,6]]
    chosen={ix[tuple(w[:5])]:tuple(w[5:]) for w in R};assert len(chosen)==99
    arr=[]
    for i in range(243):
     arr.append(i+2 if i in chosen else -i-2)
     for j in range(2):
      for t in range(3):
       v=245+6*i+3*j+t;arr.append(v if i in chosen and chosen[i][j]==t else -v)
    yield name,er,arr
if __name__=='__main__':
 mode=int(sys.argv[1]);lim=int(sys.argv[2]);num=int(sys.argv[3]);f,n,c=build(mode);print('direct',mode,n,c,flush=True)
 dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),'/tmp/a373-global-projected.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 for i,(name,er,arr) in enumerate(seeds()):
  if i>=num:break
  p.stdin.write('P S '+str(len(arr))+' '+' '.join(map(str,arr))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();p.stdin.write(f'S {lim} 0\n');p.stdin.flush();rc,*v=map(int,p.stdout.readline().split());print(i,name,er,rc,time.monotonic()-t,flush=True)
  if rc==10:
   M=set(v);A=[]
   for j,q in enumerate(F):
    if j+2 not in M:continue
    s=tuple(next(t for t in range(3) if 245+6*j+3*c+t in M) for c in range(2));A.append(q+s)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:print('UNSAT requires independently checked proof',flush=True);break
 p.stdin.write('Q\n');p.stdin.flush();p.wait()

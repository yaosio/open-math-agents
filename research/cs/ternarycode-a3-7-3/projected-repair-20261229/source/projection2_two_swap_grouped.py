"""Exact candidate packing screen then one existential model for surviving three-addition groups."""
from projection2_ball_swap import *
from projected_ball_prune2 import prune2
import math
if __name__=='__main__':
 name=sys.argv[1];coords=tuple(map(int,sys.argv[2]));cad=sys.argv[3];trim=sys.argv[4];lim=int(sys.argv[5])
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
 P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};count,active,groups,h,t=prune2(P,True)
 print('raw',math.comb(99,2)*math.comb(144,3),'survive',count,'triples',active,'seconds',t,flush=True)
 f=Path(f'/tmp/a373-{name}-'+''.join(map(str,coords))+'-two-swap-grouped.cnf')
 nv,ncl,X,Y=build(W,coords,2,f);txt=f.read_text().splitlines();cl=txt[1:];N=nv;cc=[]
 pairvars=[]
 for a,b in combinations(sorted(P),2):
  N+=1;pairvars.append(N);cc.extend([f'{-N} {-X[a]} 0',f'{-N} {-X[b]} 0'])
 cc.append(' '.join(map(str,pairvars))+' 0')
 tv=[]
 for a,b,c,m in groups:
  N+=1;tv.append(N);cc.extend(f'{-N} {X[x]} 0' for x in (a,b,c))
  ls=[];p=m
  while p:
   v=p&-p;p^=v;ls.append(pairvars[v.bit_length()-1])
  cc.append(' '.join(map(str,[-N]+ls))+' 0')
 cc.append(' '.join(map(str,tv))+' 0')
 f.write_text(f'p cnf {N} {len(cl)+len(cc)}\n'+'\n'.join(cl+cc)+'\n');print('vars',N,'clauses',len(cl)+len(cc),flush=True)
 pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
 with o.open('w') as out:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=out).returncode
 print('solver',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==20:
  with v.open('w') as out:subprocess.run([trim,str(f),str(pr)],stdout=out,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();print('DRAT VERIFIED',flush=True)
 elif rc==10:
  M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};out=[]
  for i,p in enumerate(F):
   if X[i] not in M:continue
   s=[next(t for t in range(3) if Y[i][j][t] in M) for j in range(2)];w=[0]*7
   for j,z in zip(coords,s):w[j]=z
   for j,z in zip([j for j in range(7) if j not in coords],p):w[j]=z
   out.append(w)
  assert len(out)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(out,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in out)+'\n');print('ANSWER verified')

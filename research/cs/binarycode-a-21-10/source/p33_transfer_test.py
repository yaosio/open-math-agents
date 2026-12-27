from pathlib import Path
import numpy as np,sys,json,time,itertools,collections
G=Path(sys.argv[1]).read_bytes().splitlines();maprows=[json.loads(l)for l in Path(sys.argv[2]).read_text().splitlines()];P=Path(sys.argv[3]);tag=sys.argv[4]
pair=list(itertools.combinations(range(23),2));out=[];opens=[];count=collections.Counter();start=time.time();N=0
for raw in P.read_text().splitlines():
 idx,nn,*W=map(int,raw.split());assert len(W)==nn;row,gi,cs=maprows[idx];assert row==idx
 l=G[idx];n=l[0]-63;adj=[set()for _ in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if (l[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
   k+=1
 W=np.array(W,dtype=np.int64);D=np.array([n//2*(n-n//2)-int(w).bit_count()*(n-int(w).bit_count())for w in W],dtype=np.int64);best=None
 if nn:
  for src,shared,entries in cs:
   score=np.zeros(nn,dtype=np.int64);rhs=0;coeff=[];total=0
   for a,c in entries:
    if a==2*len(pair):continue
    assert c>=0;total+=c;assert total<10**15
    i,j=pair[a//2];lo=16 if j in adj[i]else 10;hi=lo if j in adj[i]or adj[i]&adj[j]else 14
    d=((W>>i)^(W>>j))&1
    if a%2:score-=c*d;rhs-=c*lo
    else:score+=c*d;rhs+=c*hi
    coeff.append([a,c])
   mins=[(int(d),int(score[D==d].min())) for d in np.unique(D)];lambdas={0}
   for (d,a),(e,b) in itertools.combinations(mins,2):
    u=(a-b)//(e-d)
    if u>=0:lambdas.update((u,u+1))
   gap,la=max((21*min(a+d*x for d,a in mins)-rhs-14*x,x)for x in lambdas)
   if gap>0:
    best=[gi,coeff+([[2*len(pair),la]]if la else []),gap];count[shared]+=1;break
 else:best=[gi,[],1]
 if best:out.append(best)
 else:opens.append(gi)
 N+=1
print('TRANSFER',len(out),'open',len(opens),'tested',N,'shared counts',dict(count),'seconds',time.time()-start,flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(out));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(opens))

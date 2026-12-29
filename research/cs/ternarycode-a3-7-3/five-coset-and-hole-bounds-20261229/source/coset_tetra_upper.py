"""Reuse exact Fourier certificates to bound the size of ANY code supported
in four tetrahedral syndrome classes, not just M=100."""
from pathlib import Path
s=Path(__file__).with_name('coset_tetra_weighted_spectral.py').read_text();s=s[:s.index('def run(s):')].replace('return C,Q,np.array(B,dtype=np.int64),weights','return C,Q,np.array(B,dtype=np.int64),weights,shifts');exec(s)
cert={}
for name in ['weighted-spectral','edge-weighted-spectral','individual-spectral-fast','individual-spectral-lazy']:
 for r in json.load(open('/tmp/a373-coset-tetra-'+name+'.json')):
  if r['excluded']:cert[tuple(r['s'])]=(name,r)
assert set(cert)==set(live)
out=[]
for s in live:
 name,r=cert[s];C,Q,B,w,shifts=blocks(s);pairs=list(combinations(range(4),2));E=[(i,j,u) for i,j in pairs for u in shifts[i,j]];ds=np.array(r.get('ds',r.get('diagonal')),dtype=np.int64);den=r['den']
 if name=='weighted-spectral':ww=[den]*len(E)
 elif name=='edge-weighted-spectral':ww=[r['weights'][pairs.index((i,j))] for i,j,u in E]
 else:ww=r['weights']
 QQ=np.zeros((4,4),dtype=np.int64)
 for k,(i,j,u) in enumerate(E):QQ[i,j]+=ww[k];QQ[j,i]+=ww[k]
 RR=np.array(sorted(rows(s)),dtype=np.int64);upper=99;results=[]
 for M in range(100,80,-1):
  lo=[max(0,M-81) if a<=5 else 0 for a in w]
  C=np.array([(a,b,c,M-a-b-c) for a in range(lo[0],82) for b in range(lo[1],min(81,M-a-lo[2]-lo[3])+1) for c in range(lo[2],min(81,M-a-b-lo[3])+1) if lo[3]<=M-a-b-c<=81],dtype=np.int64)
  if len(C):C=C[np.all(C@RR.T<=81,axis=1)]
  val=int((np.einsum('ij,jk,ik->i',C,QQ,C)-(C*(81-C))@ds).min()) if len(C) else 1
  results.append((M,len(C),val))
  if val>0:upper=M-1
  else:break
 out.append(dict(s=s,upper=upper,trace=results));print(s,'upper',upper,'boundary',results[-2:],flush=True)
json.dump(out,open('/tmp/a373-coset-tetra-upper.json','w'))
print('global four independent coset UB',max(r['upper'] for r in out))

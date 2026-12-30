"""Replay point-only CEGAR cuts with small independently verified DRAT proofs.
For each proven Q needing >p descending lines, remove strictly separated
reference prefix/suffix anchors to certify a transferable weighted local
core K needing >p-s lines. Original Q proof itself justifies the reduced
bound (cover removed points by one line each); optional local replay below.
"""
import json,itertools,sys,subprocess,pathlib,time
from reference_pair_cnf import make,longest,comparable,feasible

def certify(Q,n,p,prefix,solver,checker,A=None):
    v,C,V,A=make(Q,n,p,A)
    cnf=prefix.with_suffix('.cnf');drat=prefix.with_suffix('.drat')
    with cnf.open('w') as f:
        f.write(f'p cnf {v} {len(C)}\n')
        for c in C:f.write(' '.join(map(str,c))+' 0\n')
    q=subprocess.run([solver,'--no-binary',str(cnf),str(drat)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=15)
    prefix.with_suffix('.satlog').write_bytes(q.stdout)
    if q.returncode!=20:return None
    c=subprocess.run([checker,str(cnf),str(drat)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=20)
    prefix.with_suffix('.verify').write_bytes(c.stdout)
    assert b's VERIFIED' in c.stdout
    return A

def main(f,out,solver,checker):
    x=json.load(open(f));n=x['n'];p=n-x['k']-2;out=pathlib.Path(out);out.mkdir(exist_ok=True,parents=True)
    proved=[];weights=[];start=time.monotonic()
    for i,Q0 in enumerate(x['cuts']):
        Q=set(map(tuple,Q0));A=certify(Q,n,p,out/f'core-{i}',solver,checker)
        if A is None:
            print('unverified core',i,flush=True);continue
        proved.append({'points':sorted(Q),'anchors':A,'p':p})
        s=[a for a in A if all(comparable(a,w) for w in Q if w!=a)]
        K=Q-set(s);w=p+1-len(s)
        assert K and w>0
        weights.append({'points':sorted(K),'weight':w,'removed_anchors':s,'original_core':i})
        minx=min(a for a,b in K);maxx=max(a for a,b in K);miny=min(b for a,b in K);maxy=max(b for a,b in K)
        print('verified',i,'points',len(Q),'anchors',len(A),'removed',len(s),'local weight',w,'local size',len(K),'box',maxx-minx+1,maxy-miny+1,flush=True)
    json.dump({'n':n,'p':p,'verified':proved,'weighted':weights},open(out/'proofs.json','w'))
    print('total',len(proved),'of',len(x['cuts']),'seconds',round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':main(*sys.argv[1:])

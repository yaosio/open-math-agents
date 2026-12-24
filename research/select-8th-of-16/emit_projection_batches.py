"""Emit all pure-zero grouped parent batches, with exact global claim
IDs. The individual batches and coverage dispatch still require Lean
validation. Every parent stays within one batch; only the final few
lanes are padded by duplicating an existing group."""
import sys,time,json,gzip,collections
from functools import lru_cache
from projection_bound import bits,below,induced
from chronological_dominance import inclusion as incl
from benes_route import route,verify
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
# Accelerate inversion for larger Benes lane routes, preserving the
# same algorithm and independent route verification.
s=open('benes_route.py').read();s=s[s.index('def apply_stage'):s.index('if __name__')]
s=s.replace('inv=[f.index(j) for j in range(n)]','inv=[0]*n\n for i,j in enumerate(f):inv[j]=i')
exec(s)
route_cached=lru_cache(maxsize=65536)(lambda p:tuple(route(p)))
k=int(sys.argv[1]) if len(sys.argv)>1 else 10;N=1<<k
limit=int(sys.argv[2])if len(sys.argv)>2 else 0
graph=sys.argv[3]if len(sys.argv)>3 else 'root-topological-exact-cover.json.gz'
idxfile=sys.argv[4]if len(sys.argv)>4 else 'global-exact-index.json'
prefix=sys.argv[5]if len(sys.argv)>5 else 'Exact'
modeFilter='project'
keys=None
nameOffset=int(sys.argv[7]) if len(sys.argv)>7 else 0
idx=json.load(open(idxfile))
baseids={(tag,tuple(P),kk):(id,v) for tag,P,kk,v,id in idx['bases']}
prior={}
nodeids={(s,i):id for s,i,id in idx['nodes']}
# Reuse the exact proven sample generator's rendering, but not its
# single-window reader or local/global index construction.
sample=open('emit_global_strict_batch.py').read()
render=sample[sample.index('def planes('):sample.index("open(f'GlobalStrictBatch")]
data=[];parentWords={};batches=0;parents=0;groups=0;bytes_out=0;t0=time.monotonic()
body=prefix+'ZeroBatches.lean';manifest=prefix+'ZeroBatches.json'
meta=[];allParentIDs=[]
def flush(out):
    global batches,parents,groups,bytes_out,data,parentWords
    if not data:return
    real=len(data);actualParents=sorted(set(d[0]for d in data));padded=data+[data[-1]]*(N-real)
    env=dict(globals(),data=padded,parentsMode=True,autoMode=True,autoCut=True,deltaMode=True,
             offset=groups,print=lambda *a,**k:None,parentWords=parentWords)
    exec(render,env)
    o=env['o'];charge=env['pack_expr'](env['planes']([x[5]for x in padded],5),N*5)
    o.insert(8,f'def charge : ℕ := {charge}')
    name=f'GlobalBatch_{batches+nameOffset:05}'
    s='\n'.join(o[1:])+'\n'
    s=s.replace('SelectionProjection.Certificate.WideGeneral.GlobalBatch',f'SelectionProjection.Certificate.WideGeneral.{name}')
    s=s.replace('open GlobalCompactClaims','open GlobalExactClaims')
    out.write(s);out.flush();bytes_out+=len(s.encode())
    meta.append({'name':name,'parents':actualParents,'groups':real,'lanes':N})
    allParentIDs.extend(actualParents)
    batches+=1;parents+=len(actualParents);groups+=real
    data=[];parentWords={}
    if batches%25==0:
        print('batches',batches,'parents',parents,'groups',groups,'bytes',bytes_out,'seconds',round(time.monotonic()-t0,1),flush=True)
        open(manifest,'w').write(json.dumps({'batches':meta,'parents':parents,'groups':groups,'bytes':bytes_out,'completed':False},separators=(',',':')))
with open(body,'w')as out:
    out.write('import GlobalExactClaims\nimport RunStarts\nimport AutoCoverage\nimport DeltaRunTree\nimport GlobalProofTree\n')
    for mode,obj in stream_items(graph):
        if mode!='node':continue
        sid,i,r=obj;tag,*w=r['rule'];P=tuple(r['P']);n=len(P);pid=nodeids[sid,i];j=r['k'];v=r['b']+1
        prior[sid,i]=(P,j,v)
        if tag!='project':continue
        D,U,c,rr=w
        if rr[0]=='base':
            _,tag,Q,h,qv=rr;Q=tuple(Q);qid,qv=baseids[tag,Q,h]
        else:
            Q,h,qv=prior[tuple(rr[1:])];qid=nodeids[tuple(rr[1:])]
        S=((1<<n)-1)^(D|U);q=induced(P,S);hk=j-D.bit_count()
        B=below(q);D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-hk)
        U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=hk)
        em=list(bits(S));D|=sum(1<<em[x]for x in bits(D2));U|=sum(1<<em[x]for x in bits(U2))
        S=((1<<n)-1)^(D|U);q=induced(P,S);hk=j-D.bit_count()
        assert len(q)==len(Q)and qv>=v-c and qid<pid
        rev=hk!=h
        assert not rev or hk+h==len(q)+1
        f=incl(below(q)if rev else q,Q)
        if f is None and hk+h==len(q)+1:rev=not rev;f=incl(below(q)if rev else q,Q)
        assert f is not None
        Bp=below(P);X=sum(1<<a for a in bits(D)if not P[a]&~U);Y=sum(1<<a for a in bits(U)if not Bp[a]&~D)
        assert c<=X.bit_count()+Y.bit_count() and c<=r['b']
        assert qv+c<32
        perm=[None]*16
        for x,y in zip(bits(S),f):perm[x]=y
        unused=iter([x for x in range(16)if x not in f]);perm=[next(unused)if a is None else a for a in perm]
        rs=route_cached(tuple(perm));verify(perm,rs)
        if len(data)+1>N:
            flush(out)
            if limit and batches>=limit:break
        parentWords[pid]=P
        data.append((pid,qid,D,U,S,c,hk-1,int(rev),rs))
    else:
        flush(out)
    out.flush()
assert len(allParentIDs)==len(set(allParentIDs))
open(manifest,'w').write(json.dumps({'batches':meta,'parents':parents,'groups':groups,'bytes':bytes_out,'completed':not bool(limit)},separators=(',',':')))
print('finished',batches,'parents',parents,'groups',groups,'bytes',bytes_out,'seconds',time.monotonic()-t0,flush=True)

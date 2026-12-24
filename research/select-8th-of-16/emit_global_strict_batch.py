"""Partial global-table batch fixture: all claim records are from the
single immutable full graph table. Exact per-group refutations are proved
conditionally on earlier global claims, not on a local reindexing."""
import sys,time,json,gzip
from projection_bound import bits,below
from benes_route import route,verify
from pullback_branch_cuts import cut,eligible
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
k=int(sys.argv[1]);N=1<<k;offset=int(sys.argv[2])if len(sys.argv)>2 else 0
index=json.load(open('global-claim-index.json'))
baseids={(tag,tuple(P),kk,v):id for tag,P,kk,v,id in index['bases']}
nodeids={(s,i):id for s,i,id in index['nodes']}
prev={};data=[];seen=0;parentsMode='--parents' in sys.argv;autoMode='--auto' in sys.argv or '--auto-cut' in sys.argv;autoCut='--auto-cut' in sys.argv;deltaMode='--delta' in sys.argv;parentWords={}
def pack(P):return sum(x<<(16*i)for i,x in enumerate(P))
for mode,obj in stream_items('root-topological-weighted.json.gz'):
    if mode!='node':continue
    sid,i,r=obj;P=tuple(r['P']);n=len(P);j=r['k'];b=r['b'];pid=nodeids[sid,i]
    if r['rule'][0]=='grouped':
        if parentsMode:
            groups=r['rule'][1]
            zeroCount=sum(not g[2] for g in groups)
            if seen<offset or any(g[2] for g in groups):
                seen+=zeroCount;prev[sid,i]=(P,j,b+1);continue
            if len(data)+len(groups)>N:
                if data:break
                raise ValueError('batch too small')
            parentWords[pid]=P
        for D,U,c,rev,f,ref,ps in r['rule'][1]:
            if c:continue
            seen+=1
            if seen<=offset:continue
            S,h,X,Y,cc,Q=cut(P,D,U,j);assert cc==0
            if ref[0]=='node':T,h0,v=prev[tuple(ref[1:])];qid=nodeids[tuple(ref[1:])]
            else:_,tag,T,h0,v=ref;T=tuple(T);qid=baseids[tag,T,h0,v]
            A=below(T)if rev else T;m=len(A)
            assert qid<pid
            perm=[None]*16
            for x,y in zip(bits(S),f):perm[x]=y
            unused=iter([x for x in range(16)if x not in f]);perm=[next(unused)if a is None else a for a in perm]
            rs=route(perm);verify(perm,rs)
            Aplus=list(A)+[0]*(16-m)
            for x in range(m):Aplus[x]|=1<<x
            W=sum(1<<(16*x+y)for x in range(16)for y in range(16)if Aplus[perm[x]]>>perm[y]&1)
            rect=lambda s,t:sum(t<<(16*x)for x in bits(s))
            E=sum(1<<(16*x+y)for x in range(n)for y in range(n)if x!=y and eligible(x,y,D,U,S,X,Y))
            aa=(W&rect(S,S))|E;cov=0
            for x,y in ps:
                if not aa>>(16*x+y)&1:x,y=y,x
                assert aa>>(16*x+y)&1;cov|=1<<(16*x+y)
            need=((pack(P)|cov)&rect(S,S))|sum(1<<(17*x)for x in bits(S))
            assert W&need==need
            assert h==j-D.bit_count() and h0==(m+1-h if rev else h) and b-1<=v-1
            data.append((pid,qid,D,U,S,cov,h-1,int(rev),rs))
            if len(data)==N:break
    prev[sid,i]=(P,j,b+1)
    if len(data)==N:break
if parentsMode:
    assert data
    data+= [data[-1]]*(N-len(data))
assert len(data)==N
def planes(vals,nplanes):
    p=[bytearray(N//8)for _ in range(nplanes)]
    for i,w in enumerate(vals):
        while w:
            l=w&-w;j=l.bit_length()-1;p[j][i//8]|=1<<(i%8);w^=l
    return int.from_bytes(b''.join(p),'little')
def pack_expr(v,bits):
    if bits<=2048:return '0x'+format(v,'x')
    h=bits//2
    if not v:return '0'
    return f'(joinWords {pack_expr(v&((1<<h)-1),h)} {pack_expr(v>>h,bits-h)} {h})'
def mk_run(seq):
    runs=[];start=0
    for i in range(1,len(seq)+1):
        if i==len(seq)or seq[i]!=seq[start]:
            cnt=i-start
            while cnt:
                a=cnt.bit_length()-1;runs.append(f'(.run {seq[start]} {a})');cnt-=1<<a
            start=i
    def join(r):
        if len(r)==1:return r[0]
        h=len(r)//2;return f'(.join {join(r[:h])} {join(r[h:])})'
    return join(runs),len(runs)
b=8;tb=k+b;f=[(i+b)%tb for i in range(tb)];seen2=set();stages=[]
for a in range(tb):
    if a in seen2:continue
    cyc=[];x=a
    while x not in seen2:seen2.add(x);cyc.append(x);x=f[x]
    for y in cyc[1:]:stages.append(tuple(sorted((a,y))))
o=['import GlobalCompactClaims'+('\nimport RunStarts' if parentsMode else '')+('\nimport AutoCoverage' if autoMode else '')+('\nimport DeltaRunTree' if deltaMode else ''),'namespace SelectionProjection.Certificate.WideGeneral.GlobalBatch',
   'open GlobalCompactClaims','set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000',
   'def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',f'def width : ℕ := {N}',
   'def coords : Route := ['+', '.join(f'({a},{c})'for a,c in stages)+']',
   f'theorem coordOK : coordTransposeCheck {k} 8 coords=true := by decide +kernel']
for tag,ix in [('P',0),('Q',1)]:
    ids=[x[ix]for x in data];ordering=sorted(range(N),key=lambda i:ids[i])
    if ordering==list(range(N)):rs=[]
    else:
        inv=[0]*N
        for a,i in enumerate(ordering):inv[i]=a
        rs=route(inv);verify(inv,rs)
    R,cnt=mk_run([ids[i]for i in ordering])
    if deltaMode:
        import re
        leaves=[(int(i),int(k))for i,k in re.findall(r'\(\.run (\d+) (\d+)\)',R)]
        last=0;codes=[]
        for id,log in leaves:
            assert id>=last and log<32
            codes.append((id-last)*32+log);last=id
        assert len(leaves)==cnt
        o.append(f'def {tag}R:RunTable := deltaRunTree {(cnt-1).bit_length()} {codes}')
    else:o.append(f'def {tag}R:RunTable := {R}')
    o.append(f'def {tag}route:Route := ['+', '.join(f'({d},{pack_expr(M,N)})'for d,M in rs)+']')
    o+= [f'theorem {tag}valid : {tag}R.idsValid T.count=true := by decide +kernel',
         f'theorem {tag}size : {tag}R.size=2^{k} := by decide +kernel',
         f'theorem {tag}routeOK : {tag}route.all (planeStageValid width)=true := by decide +kernel']
    print(tag,'run leaves',cnt,'distinct',len(set(ids)),flush=True)
for ix,name,nplane in [(2,'D',16),(3,'U',16),(4,'S',16),(5,'C',256),(6,'J',5),(7,'R',1)]:
    if autoMode and name=="C":continue
    if autoCut and name in ("S","J"):continue
    o.append(f'def {name} : ℕ := {pack_expr(planes([x[ix]for x in data],nplane),N*nplane)}')
rs=[]
for j in range(7):rs.append(f'({data[0][-1][j][0]}, {pack_expr(planes([x[-1][j][1]for x in data],16),N*16)})')
o.append('def rs : Route := ['+', '.join(rs)+']')
for tag in ('P','Q'):
    o+=[f'def {tag}C : ℕ := strictNat ({tag}R.packWith BT.fastRecord 256) fun v=>strictNat (coordRouteWord v ({k}+8) coords) fun w=>planeRoute w width 8 {tag}route',
        f'theorem {tag}record {{l:ℕ}} (hl:l<width) : planeWord {tag}C width l 256=T.record ({tag}R.lookup (bitRouteMap {tag}route l)) := by',
        f'  simp only [{tag}C,strictNat_eq]',
        f'  exact fastCompactGather_record (T:=T) (f:=BT.fastRecord) (R:={tag}R) (A:={tag}R.packWith BT.fastRecord 256) (B:=coordRouteWord ({tag}R.packWith BT.fastRecord 256) ({k}+8) coords) (k:={k}) (l:=l) (coords:=coords) (route:={tag}route) linked {tag}valid hCount {tag}size rfl coordOK rfl {tag}routeOK rfl hl']
if parentsMode:
    twin=[]
    for l,x in enumerate(data):
        if l==0 or data[l-1][0]!=x[0]:
            P=parentWords[x[0]];B=below(P);n=len(P)
            E=sum(1<<(16*i+j)for i in range(n)for j in range(n)if P[i]==P[j] and B[i]==B[j])
            twin.append(E)
        else:twin.append(0)
    if autoMode:
        if autoCut:
            o.append('def S : ℕ := compactAutoS PC D U width')
            o.append('def J : ℕ := compactAutoJ PC D width')
        o.append('def C : ℕ := compactAutoC PC QC S R width rs')
        o.append('def E : ℕ := compactAutoE PC width')
        if autoCut:
            o.append('theorem checkedCut : compactAutoCutBatchCheck PC QC D U R PR.starts width 7 rs=true := by decide +kernel')
            o.append('theorem checkedAuto : compactAutoBatchCheck PC QC D U S R J PR.starts width 7 rs=true := compactAutoCutBatchCheck_sound checkedCut')
        else:o.append('theorem checkedAuto : compactAutoBatchCheck PC QC D U S R J PR.starts width 7 rs=true := by decide +kernel')
        o.append('theorem checkedFull : compactStrictFullBatchCheck PC QC D U S C R J E PR.starts width 7 rs=true := compactAutoBatchCheck_sound checkedAuto')
    else:
        o.append(f'def E:ℕ := {pack_expr(planes(twin,256),N*256)}')
        o.append('theorem checkedFull : compactStrictFullBatchCheck PC QC D U S C R J E PR.starts width 7 rs=true := by decide +kernel')
    o.append('theorem checked : compactStrictCheck PC QC D U S C R J width rs=true := (compactStrictFullBatchCheck_sound checkedFull).1')
else:o.append('theorem checked : compactStrictCheck PC QC D U S C R J width rs=true := by decide +kernel')
o+=[
 'theorem completeGroup {l:ℕ} (hl:l<width) :',
 '    QR.lookup (bitRouteMap Qroute l)<PR.lookup (bitRouteMap Proute l) ∧ ((T.claim (QR.lookup (bitRouteMap Qroute l))).Sound→',
 '      ∀ i j:Fin (T.claim (PR.lookup (bitRouteMap Proute l))).n,i≠j→',
 '      (planeWord C width l 256).testBit (16*i.val+j.val)=true→',
 '      ∀ a t:Tree (T.claim (PR.lookup (bitRouteMap Proute l))).n,¬selectsWithin (.cmp i j a t)',
 '        (rel (wordMatrix (T.claim (PR.lookup (bitRouteMap Proute l))).n (T.claim (PR.lookup (bitRouteMap Proute l))).word))',
 '        (T.claim (PR.lookup (bitRouteMap Proute l))).k (T.claim (PR.lookup (bitRouteMap Proute l))).b) := by',
 '  have hp0:=planeRoute_index_bound hl ProuteOK',
 '  have hq0:=planeRoute_index_bound hl QrouteOK',
 '  have hp:=RunTable.lookup_idsBound Pvalid (j:=bitRouteMap Proute l) (by rw [Psize];exact hp0)',
 '  have hq:=RunTable.lookup_idsBound Qvalid (j:=bitRouteMap Qroute l) (by rw [Qsize];exact hq0)',
 '  exact compactStrictCheck_sound hl (Precord hl) (Qrecord hl) (hp.trans_le hCount) (hq.trans_le hCount) checked',
 '#print axioms completeGroup']
if parentsMode:
    o+= [
    'def parent (a:ℕ):ℕ := PR.lookup a',
    'theorem parentRecord {a:ℕ} (ha:a<width):planeWord PC width a 256=T.record (parent a) := by',
    '  simpa [Proute,bitRouteMap,parent] using Precord ha',
    'theorem parentBound (a:ℕ) (ha:a<width):parent a<2^32 :=',
    '  (RunTable.lookup_idsBound Pvalid (by rw [Psize];exact ha)).trans_le hCount',
    'theorem groupAt (a:ℕ) (ha:a<width):',
    '  ∀ i j:Fin (T.claim (parent a)).n,i≠j→',
    '    (planeWord C width a 256).testBit (16*i.val+j.val)=true→',
    '    ∃ ref,ref<parent a ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim (parent a)).n,',
    '      ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim (parent a)).n',
    '        (T.claim (parent a)).word)) (T.claim (parent a)).k (T.claim (parent a)).b) := by',
    '  intro i j hne hc',
    '  have hh:=completeGroup ha',
    '  exact ⟨QR.lookup (bitRouteMap Qroute a),hh.1,fun hs=>hh.2 hs i j hne hc⟩',
    'theorem parentStep {a:ℕ} (ha:a<width) (hs:PR.starts.testBit a=true)',
    '    (he:∀ j,j<parent a→(T.claim j).Sound):(T.claim (parent a)).Sound :=',
    '  compactParentBatch_sound ha hs (fun _ h=>parentRecord h) parentBound groupAt',
    '    (compactStrictFullBatchCheck_sound checkedFull).2 he',
    'theorem batchSound {i:ℕ} (hi:PR.idMask.testBit i=true)',
    '    (he:∀ j,j<i→(T.claim j).Sound):(T.claim i).Sound := by',
    '  obtain ⟨l,hl,heq,hs⟩:=RunTable.start_exists hi',
    '  have hlb:l<width:=by rw [Psize] at hl;exact hl',
    '  have heq2:parent l=i:=heq',
    '  have hh:=parentStep hlb hs (by rw [heq2];exact he)',
    '  rwa [heq2] at hh',
    '#print axioms batchSound']
o.append('end SelectionProjection.Certificate.WideGeneral.GlobalBatch')
open(f'GlobalStrictBatch{k}Offset{offset}'+('Parents'if parentsMode else '')+('AutoCut'if autoCut else 'Auto'if autoMode else '')+('Delta'if deltaMode else '')+'.lean','w').write('\n'.join(o)+'\n')
print('global records',index['count'],'lanes',N,'offset',offset,'source',sum(len(x)+1 for x in o),flush=True)

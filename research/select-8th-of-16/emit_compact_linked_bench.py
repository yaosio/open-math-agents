"""Actual chronological parent/target and zero-charge group benchmark.
The same generic Lean theorem is instantiated across all lanes.
It does not yet prove the parent claim because target Sound is an input."""
import sys,time,json,gzip
from projection_bound import below,bits
from benes_route import route,verify
from pullback_branch_cuts import cut,eligible
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
k=int(sys.argv[1]);N=1<<k;offset=next((int(a.split("=")[1])for a in sys.argv if a.startswith("--offset=")),0);total=N+offset;prev={};data=[];raw=[];full=[];base={};n0=0
def pack(P):return sum(x<<(16*i)for i,x in enumerate(P))
def record(P,j,b):
    u=0;off=0
    for i in range(15):
        row=P[i] if i<len(P) else 0
        assert row&((1<<(i+1))-1)==0
        u|=(row>>(i+1))<<off
        off+=15-i
    assert off==120
    r=u|(len(P)<<120)|((j-1)<<125)|(b<<130)
    full.append(pack(P))
    assert 0<=b<32 and 1<=j<=len(P)<=16
    raw.append(r);return len(raw)-1
for mode,obj in stream_items('root-topological-weighted.json.gz'):
    if mode!='node':continue
    sid,i,r=obj;P=tuple(r['P']);n=len(P);j=r['k'];b=r['b'];pending=[]
    if r['rule'][0]=='grouped':
        for D,U,c,rev,f,ref,ps in r['rule'][1]:
            S,h,X,Y,cc,Q=cut(P,D,U,j);assert c==cc
            if c:continue
            if ref[0]=='node':T,h0,v,qid=prev[tuple(ref[1:])]
            else:
                _,tag,T,h0,v=ref;T=tuple(T)
                key=tag,T,h0,v
                if key not in base:base[key]=record(T,h0,v-1)
                qid=base[key]
            A=below(T)if rev else T;m=len(A)
            assert all(not (row&((1<<(x+1))-1))for x,row in enumerate(P))
            assert all(not (row&((1<<(x+1))-1))for x,row in enumerate(T))
            perm=[None]*16
            for x,y in zip(bits(S),f):perm[x]=y
            unused=iter([x for x in range(16)if x not in f]);perm=[next(unused) if a is None else a for a in perm]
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
            need=((pack(P)|cov)&rect(S,S))|sum(1<<(17*x) for x in bits(S))
            assert W&need==need
            assert h==j-D.bit_count() and D.bit_count()+U.bit_count()+m==n
            assert h0==(m+1-h if rev else h) and b-1<=v-1
            pending.append((qid,D,U,S,cov,h-1,rev,rs))
            if len(data)+len(pending)==total:break
    # Budget-negative nodes need no record in this sample; ordinary prior
    # references to such nodes do not occur in positive-budget zero groups.
    if b>=0:
        pid=record(P,j,b);prev[sid,i]=(P,j,b+1,pid)
        data.extend((pid,*q)for q in pending)
    else:
        assert not pending
    if len(data)==total:break
assert len(data)==total
data=data[offset:]
if offset or '--local-table' in sys.argv:
    used=sorted(set(x for d in data for x in d[:2]))
    remap={x:i for i,x in enumerate(used)}
    raw=[raw[i]for i in used];full=[full[i]for i in used]
    data=[(remap[x[0]],remap[x[1]],*x[2:])for x in data]
assert len(data)==N
assert all(x[1]<x[0] for x in data)
def planes(vals,nplanes):
    p=[bytearray((N+7)//8)for _ in range(nplanes)]
    assert N%8==0
    for i,w in enumerate(vals):
        while w:
            l=w&-w;j=l.bit_length()-1;p[j][i//8]|=1<<(i%8);w^=l
    return int.from_bytes(b''.join(p),'little')
def pack_expr(v,bits):
    if bits<=2048:return '0x'+format(v,'x')
    h=bits//2
    if not v:return '0'
    return f'(joinWords {pack_expr(v&((1<<h)-1),h)} {pack_expr(v>>h,bits-h)} {h})'
def raw_record(idx):return raw[idx]|(idx<<144)
def mk_run(seq):
    runs=[];start=0
    for i in range(1,len(seq)+1):
        if i==len(seq)or seq[i]!=seq[start]:
            cnt=i-start
            while cnt:
                x=cnt.bit_length()-1;runs.append(f'(.run {seq[start]} {x})');cnt-=1<<x
            start=i
    def join(r):
        if len(r)==1:return r[0]
        h=len(r)//2;return f'(.join {join(r[:h])} {join(r[h:])})'
    return join(runs),len(runs)
# Coordinate transpose mapping, identical to the independent earlier benchmark
b=8;tb=k+b;f=[(i+b)%tb for i in range(tb)];seen=set();stages=[]
for a in range(tb):
    if a in seen:continue
    cyc=[];x=a
    while x not in seen:seen.add(x);cyc.append(x);x=f[x]
    for y in cyc[1:]:stages.append(tuple(sorted((a,y))))
for pos in (0,1,N-1,N*N%(N*256),N*256-1):
    x=pos
    for a,c in stages:
        if (x>>a^x>>c)&1:x^=(1<<a)|(1<<c)
    assert x==(pos%N)*256+pos//N
o=['import CompactLinkedGroup','namespace SelectionProjection.Certificate.WideGeneral.CompactLinkedBench',
   'set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000',
   'def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',f'def width : ℕ := {N}',
   'def coords : Route := ['+', '.join(f'({a},{c})'for a,c in stages)+']',
   f'theorem coordOK : coordTransposeCheck {k} 8 coords=true := by decide +kernel']
blocks=[]
for i in range(0,len(raw),256):
    vals=raw[i:i+256];v=sum(w<<(144*j)for j,w in enumerate(vals))
    blocks.append('0x'+format(v,'x'))
o.append('def T : CompactClaimTable := ⟨#['+', '.join(blocks)+f'], {len(raw)}⟩')
o.append('theorem hCount : T.count≤2^32 := by decide +kernel')
for tag,ix in [('P',0),('Q',1)]:
    ids=[x[ix]for x in data]
    if tag=='Q' and '--direct' not in sys.argv:
        ordering=sorted(range(N),key=lambda i:ids[i]);inverse=[0]*N
        for a,i in enumerate(ordering):inverse[i]=a
        gather=route(inverse);verify(inverse,gather)
    else:
        ordering=list(range(N));gather=[]
    sortedids=[ids[x]for x in ordering];R,cnt=mk_run(sortedids)
    o.append(f'def {tag}R : RunTable := {R}')
    combined='--combined' in sys.argv
    v=sum(raw_record(z)<<(256*i)for i,z in enumerate(sortedids))
    if combined:o.append(f'def {tag}Input : ℕ := {tag}R.packWith T.record 256')
    else:o.append(f'def {tag}Input : ℕ := {pack_expr(v,N*256)}')
    v=planes([raw_record(z)for z in sortedids],256)
    if gather:o.append(f'def {tag}Sorted : ℕ := {pack_expr(v,N*256)}')
    v=planes([raw_record(z)for z in ids],256)
    o.append(f'def {tag}C : ℕ := {pack_expr(v,N*256)}')
    if gather:o.append(f'def {tag}route : Route := ['+', '.join(f'({d},{pack_expr(mask,N)})'for d,mask in gather)+']')
    else:o.append(f'def {tag}route : Route := []')
    norm=f'{tag}Sorted' if gather else f'{tag}C'
    o+= [f'theorem {tag}valid : {tag}R.idsValid T.count=true := by decide +kernel',
         f'theorem {tag}size : {tag}R.size=2^{k} := by decide +kernel',
         f'theorem {tag}pack : {tag}R.packWith T.record 256={tag}Input := '+('rfl' if combined else 'by decide +kernel'),
         f'theorem {tag}transpose : coordRouteWord {tag}Input ({k}+8) coords={norm} := by decide +kernel',
         f'theorem {tag}routeOK : {tag}route.all (planeStageValid width)=true := by decide +kernel',
         f'theorem {tag}routed : planeRoute {norm} width 8 {tag}route={tag}C := by decide +kernel',
         f'theorem {tag}record {{l:ℕ}} (hl:l<width) : planeWord {tag}C width l 256=T.record ({tag}R.lookup (bitRouteMap {tag}route l)) := by',
         f'  exact compactGather_record (T:=T) (R:={tag}R) (A:={tag}Input) (B:={norm}) (C:={tag}C) (k:={k}) (l:=l) (coords:=coords) (route:={tag}route) {tag}valid hCount {tag}size {tag}pack coordOK {tag}transpose {tag}routeOK {tag}routed hl']
    print(tag,'run leaves',cnt,'distinct',len(set(ids)),'route stages',len(gather),flush=True)
for ix,name,nplane in [(2,'D',16),(3,'U',16),(4,'S',16),(5,'C',256),(6,'J',5),(7,'R',1)]:
    o.append(f'def {name} : ℕ := {pack_expr(planes([int(x[ix])for x in data],nplane),N*nplane)}')
rs=[]
for j in range(7):
    d=data[0][-1][j][0]
    rs.append(f'({d}, {pack_expr(planes([x[-1][j][1]for x in data],16),N*16)})')
o.append('def rs : Route := ['+', '.join(rs)+']')
# Use explicit normalization literals to avoid repeat gigantic kernel reduction
pfields=[('P','PC',0,256,lambda x:full[x[0]]),
         ('Qraw','QC',0,256,lambda x:full[x[1]]),
         ('N','PC',120,5,lambda x:(raw[x[0]]>>120)&31),
         ('M','QC',120,5,lambda x:(raw[x[1]]>>120)&31),
         ('K','PC',125,5,lambda x:(raw[x[0]]>>125)&31),
         ('RK','QC',125,5,lambda x:(raw[x[1]]>>125)&31),
         ('B','PC',130,5,lambda x:(raw[x[0]]>>130)&31),
         ('QB','QC',130,5,lambda x:(raw[x[1]]>>130)&31)]
for name,src,off,bits_,getter in pfields:
    val=planes([getter(x)for x in data],bits_)
    o.append(f'def {name}:ℕ := {pack_expr(val,N*bits_)}')
    expr=f'planeUpperDecode {src} width' if bits_==256 else f'planeField {src} width {off} {bits_}'
    o.append(f'theorem h{name} : {name}={expr} := by decide +kernel')
def trans(w):return sum(1<<(16*j+i)for i in range(16)for j in range(16)if w>>(16*i+j)&1)
qval=planes([trans(full[x[1]])if x[7]else full[x[1]]for x in data],256)
o.append(f'def Q : ℕ := {pack_expr(qval,N*256)}')
o.append('theorem hQ : Q=planeOrient Qraw R width := by decide +kernel')
o.append('theorem hR : R<2^width := by decide +kernel')
o.extend([
 'theorem hEarlier : planeLessAllCheck (QC>>>(width*144)) (PC>>>(width*144)) width 32 (planeFullMask width)=true := by decide +kernel',
 'def Sum : ℕ := (planeAddAux J RK width 0 5).1',
 'def Next : ℕ := (planeAddAux Sum (planeConst width 5 1) width 0 5).1',
 'def BudgetNext : ℕ := (planeAddAux QB (planeConst width 5 2) width 0 5).1',
 'theorem hRankAdd : planeAddCheck J RK Sum width 5=true := by decide +kernel',
 'theorem hRankNext : planeAddCheck Sum (planeConst width 5 1) Next width 5=true := by decide +kernel',
 'theorem hRankRev : planeEqMasked M Next R width 3=true := by decide +kernel',
 'theorem hRankFwd : planeEqMasked J RK (planeFullMask width^^^R) width 3=true := by decide +kernel',
 'theorem hBudgetNext : planeAddCheck QB (planeConst width 5 2) BudgetNext width 5=true := by decide +kernel',
 'theorem hBudgetLess : planeLessAllCheck B BudgetNext width 5 (planeFullMask width)=true := by decide +kernel',
 'theorem hCut : planeCutMasksCheck P (planeRange16 N width) D U S width=true := by decide +kernel',
 'theorem hAsc : P&&&planeAscendingMask width=P := by decide +kernel',
 'theorem hDiag : Q&&&planeDiagMask width=0 := by decide +kernel',
 'def Dcount : ℕ := planePop D width 16',
 'def Ucount : ℕ := planePop U width 16',
 'def DUcount : ℕ := (planeAddAux Dcount Ucount width 0 5).1',
 'theorem hDU : planeAddCheck Dcount Ucount DUcount width 5=true := by decide +kernel',
 'theorem hSize : planeAddCheck DUcount M N width 5=true := by decide +kernel',
 'theorem hRank : planeAddCheck Dcount J K width 5=true := by decide +kernel',
 'theorem hLess : planeLessAllCheck J M width 5 (planeFullMask width)=true := by decide +kernel',
 'theorem hRoute : rs.all (planeVertexValid width)=true := by decide +kernel',
 'theorem hFuse : planeFusedZeroCheck P S Q (planeRange16 M width) C width rs=true := by decide +kernel',
 'theorem hPsizeBound : planeLessAllCheck (planeField PC width 120 5) (planeConst width 5 17) width 5 (planeFullMask width)=true := by decide +kernel',
 'theorem hQsizeBound : planeLessAllCheck (planeField QC width 120 5) (planeConst width 5 17) width 5 (planeFullMask width)=true := by decide +kernel',
 'theorem completeGroup {{l:ℕ}} (hl:l<width) :',
 '    QR.lookup (bitRouteMap Qroute l)<PR.lookup (bitRouteMap Proute l) ∧ ((T.claim (QR.lookup (bitRouteMap Qroute l))).Sound→',
 '      ∀ i j:Fin (T.claim (PR.lookup (bitRouteMap Proute l))).n,i≠j→',
 '      (planeWord C width l 256).testBit (16*i.val+j.val)=true→',
 '      ∀ a t:Tree (T.claim (PR.lookup (bitRouteMap Proute l))).n,¬selectsWithin (.cmp i j a t)',
 '        (rel (wordMatrix (T.claim (PR.lookup (bitRouteMap Proute l))).n (T.claim (PR.lookup (bitRouteMap Proute l))).word))',
 '        (T.claim (PR.lookup (bitRouteMap Proute l))).k (T.claim (PR.lookup (bitRouteMap Proute l))).b) := by',
 f'  have hp0:=planeRoute_index_bound hl ProuteOK',
 f'  have hq0:=planeRoute_index_bound hl QrouteOK',
 f'  have hp:=RunTable.lookup_idsBound Pvalid (j:=bitRouteMap Proute l) (by rw [Psize];exact hp0)',
 f'  have hq:=RunTable.lookup_idsBound Qvalid (j:=bitRouteMap Qroute l) (by rw [Qsize];exact hq0)',
 '  have hvp:=compactSizeBound hl (Precord hl) hPsizeBound',
 '  have hvq:=compactSizeBound hl (Qrecord hl) hQsizeBound',
 '  exact planeCompactLinkedGroup_sound hl hR (Precord hl) (Qrecord hl) (hp.trans_le hCount) (hq.trans_le hCount)',
 '    hvp hvq hP (hQ.trans (congrArg (fun x=>planeOrient x R width) hQraw))',
 '    hN hM hK hRK hB hQB hEarlier hRankAdd hRankNext hRankRev hRankFwd hBudgetNext hBudgetLess',
 '    hDU hSize hRank hLess hCut hAsc hDiag hRoute hFuse',
 '#print axioms completeGroup','end SelectionProjection.Certificate.WideGeneral.CompactLinkedBench'])
# Python strings not f-strings on theorem literal
o=[x.replace('{{l:ℕ}}','{l:ℕ}') for x in o]
out=f'PlaneCompactLinkedBench{k}'+(f'Offset{offset}'if offset else '')+'.lean';open(out,'w').write('\n'.join(o)+'\n')
print('actual lanes',N,'global records',len(raw),'source bytes',sum(len(x)+1 for x in o),flush=True)

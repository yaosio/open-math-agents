"""Canonical exact global claim table for the ordinary verified graph.
All base claims precede the chronological inferred nodes. The Lean
data is checked by proof rules, not trusted as a certificate."""
import json,gzip,hashlib,time,sys
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
bases=[];nodes=[];t=time.monotonic();graph=sys.argv[1] if len(sys.argv)>1 else 'root-topological-weighted.json.gz';name=sys.argv[2] if len(sys.argv)>2 else 'GlobalCompactClaims';idxfile=sys.argv[3] if len(sys.argv)>3 else 'global-claim-index.json'
for mode,obj in stream_items(graph):
    if mode=='base':
        tag,P,k,v=obj;bases.append((tag,tuple(P),k,v))
    elif mode=='node':
        sid,i,r=obj;nodes.append((sid,i,tuple(r['P']),r['k'],r['b']))
raw=[];baseids={};nodeids={}
def encode(P,k,b):
    assert 0<=b<32 and 1<=k<=len(P)<=16
    off=0;v=0
    for i in range(15):
        row=P[i]if i<len(P)else 0
        assert not row&((1<<(i+1))-1)
        v|=(row>>(i+1))<<off;off+=15-i
    assert off==120
    return v|(len(P)<<120)|((k-1)<<125)|(b<<130)
for tag,P,k,v in bases:
    key=(tag,P,k,v);assert key not in baseids;baseids[key]=len(raw);raw.append(encode(P,k,v-1))
for sid,i,P,k,b in nodes:
    key=(sid,i);assert key not in nodeids;nodeids[key]=len(raw);raw.append(encode(P,k,b))
blocks=[]
for i in range(0,len(raw),256):
    vals=raw[i:i+256];v=sum(w<<(144*j)for j,w in enumerate(vals));blocks.append('0x'+format(v,'x'))
height=(len(blocks)-1).bit_length();blocks+=['0']*((1<<height)-len(blocks))
def tree(z):
    if len(z)==1:return '(.leaf '+z[0]+')'
    h=len(z)//2;return '(.node '+tree(z[:h])+' '+tree(z[h:])+')'
o=['import FastCompactBlocks',f'namespace SelectionProjection.Certificate.WideGeneral.{name}',
   'set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000',
   f'def BT : BlockTree {height} := {tree(blocks)}',
   f'def T : CompactClaimTable := BT.table {len(raw)}',
   f'theorem hCapacity : T.count≤2^{height}*256 := by decide +kernel',
   'theorem hCount : T.count≤2^32 := by decide +kernel',
   'theorem linked (i:ℕ) (hi:i<T.count):BT.fastRecord i=T.record i := BT.fastRecord_eq hCapacity hi',
   '#print axioms linked',f'end SelectionProjection.Certificate.WideGeneral.{name}']
open(name+'.lean','w').write('\n'.join(o)+'\n')
index={'bases':[[tag,list(P),k,v,baseids[tag,P,k,v]]for tag,P,k,v in bases],
       'nodes':[[sid,i,nodeids[sid,i]]for sid,i,*_ in nodes],
       'count':len(raw),'height':height,'rootID':nodeids[tuple(nodes[-1][:2])]}
open(idxfile,'w').write(json.dumps(index,separators=(',',':')))
print('records',len(raw),'base',len(bases),'nodes',len(nodes),'height',height,'source',sum(len(x)+1 for x in o),'rootID',index['rootID'],'seconds',time.monotonic()-t,flush=True)

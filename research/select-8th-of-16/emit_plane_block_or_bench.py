"""Check actual representative coverage for whole fixed-size parent blocks."""
import sys,gzip,json
k=int(sys.argv[1]);s=int(sys.argv[2]);N=1<<k;B=1<<s
src='root-regrouped-weighted.json.gz'
z=open('verify_grouped_graph.py').read();exec(z[z.index('def stream_items('):z.index('t=time.monotonic();prior=')])
from projection_bound import below,bits
from pullback_branch_cuts import cut,eligible
from benes_route import route,verify
prev={};W=[];R=[];count=0;real=0
for mode,obj in stream_items(src):
 if mode!='node':continue
 sid,i,r=obj;P=tuple(r['P']);k0=r['k'];n=len(P);v=r['b']+1
 if r['rule'][0]=='grouped':
  gs=r['rule'][1]
  if B//2<len(gs)<=B:
   masks=[];union=0
   for D,U,c,rev,f,ref,ps in gs:
    S,h,X,Y,cc,Q=cut(P,D,U,k0);assert c==cc
    if ref[0]=='node':T,_,__=prev[tuple(ref[1:])]
    else:_,tag,T,_,__=ref;T=tuple(T)
    if rev:T=below(T)
    em=dict(zip(bits(S),f))
    cov=0
    for x,y in ps:
     if x in em and y in em:
      if not (T[em[x]]>>em[y]&1):x,y=y,x
      assert T[em[x]]>>em[y]&1
     else:assert eligible(x,y,D,U,S,X,Y)
     cov|=1<<(16*x+y)
    masks.append(cov);union|=cov
   W+=masks+[0]*(B-len(masks));R+=[union]+[0]*(B-1)
   count+=1;real+=len(masks)
 prev[sid,i]=(P,k0,v)
 if len(W)==N:break
assert len(W)==N
def planes(vals):
 p=[bytearray(N//8)for _ in range(256)]
 for i,w in enumerate(vals):
  while w:
   b=w&-w;j=b.bit_length()-1;p[j][i//8]|=1<<(i%8);w^=b
 return int.from_bytes(b''.join(p),'little')
def expr(v,bits):
 if v==0:return '0'
 if bits<=2048:return '0x'+format(v,'x')
 h=bits//2
 return f'(joinWords {expr(v&((1<<h)-1),h)} {expr(v>>h,bits-h)} {h})'
o=['import PlaneBlockOr','namespace SelectionProjection.Certificate.WideGeneral.BlockOrBench','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',f'def W:ℕ := {expr(planes(W),N*256)}',f'def R:ℕ := {expr(planes(R),N*256)}',f'theorem ok : planeBlockOrCheck W R {s}=true := by decide +kernel','#print axioms ok','end SelectionProjection.Certificate.WideGeneral.BlockOrBench']
open(f'PlaneBlockOrBench{k}_{s}.lean','w').write('\n'.join(o)+'\n')
print('parents',count,'actual groups',real,'padded lanes',N,'source bytes',sum(len(x)+1 for x in o))

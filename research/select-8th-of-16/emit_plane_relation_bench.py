"""Actual group data for bulk vertex permutation and relation inclusion."""
import sys,gzip,json,collections,time
from projection_bound import below,bits
from benes_route import route,verify
from pullback_branch_cuts import cut,eligible
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
k=int(sys.argv[1]);N=1<<k;prev={};data=[];n0=0
def pack(P):return sum(x<<(16*i)for i,x in enumerate(P))
for mode,obj in stream_items('root-regrouped-weighted.json.gz'):
 if mode!='node':continue
 sid,i,r=obj;P=tuple(r['P']);n=len(P);j=r['k'];b=r['b']
 if r['rule'][0]=='grouped':
  for D,U,c,rev,f,ref,ps in r['rule'][1]:
   S,h,X,Y,cc,Q=cut(P,D,U,j);assert c==cc
   if ref[0]=='node':T,h0,v=prev[tuple(ref[1:])]
   else:_,tag,T,h0,v=ref;T=tuple(T)
   A=below(T)if rev else T;m=len(A)
   perm=[None]*16
   for x,y in zip(bits(S),f):perm[x]=y
   unused=iter([x for x in range(16)if x not in f])
   perm=[next(unused) if a is None else a for a in perm]
   rs=route(perm);verify(perm,rs)
   qword=pack(A);tmask=(1<<m)-1
   qplus=qword|sum(1<<(17*x)for x in range(m))
   Aplus=list(A)+[0]*(16-m)
   for x in range(m):Aplus[x]|=1<<x
   W=sum(1<<(16*x+y)for x in range(16)for y in range(16)if Aplus[perm[x]]>>perm[y]&1)
   rect=lambda s,t:sum(t<<(16*x)for x in bits(s))
   E=sum(1<<(16*x+y)for x in range(n)for y in range(n)if x!=y and eligible(x,y,D,U,S,X,Y))
   a=(W&rect(S,S))|E
   cov=0
   for x,y in ps:
    if not a>>(16*x+y)&1:x,y=y,x
    assert a>>(16*x+y)&1;cov|=1<<(16*x+y)
   assert (pack(P)&rect(S,S)|sum(1<<(17*x) for x in bits(S)))&W==(pack(P)&rect(S,S)|sum(1<<(17*x) for x in bits(S)))
   data.append((pack(P),S,tmask,qword,qplus,W,E,cov,rs))
   if len(data)==N:break
 prev[sid,i]=(P,j,b+1)
 if len(data)==N:break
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
 if v==0:return '0'
 return f'(joinWords {pack_expr(v&((1<<h)-1),h)} {pack_expr(v>>h,bits-h)} {h})'
o=['import PlaneVertex','namespace SelectionProjection.Certificate.WideGeneral.PlaneRelationBench','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)']
for j,(name,w) in enumerate([('P',256),('S',16),('T',16),('Q',256),('Qplus',256),('W',256),('E',256),('C',256)]):
 o.append(f'def {name}: ℕ := {pack_expr(planes([x[j]for x in data],w),N*w)}')
rs=[]
for j in range(7):
 d=data[0][-1][j][0]
 rs.append(f'({d}, {pack_expr(planes([x[-1][j][1]for x in data],16),N*16)})')
o.append('def rs:Route := ['+', '.join(rs)+']')
o.extend([f'theorem h0 : (Q|||planeDiag T {N})=Qplus := by decide +kernel',
 f'theorem h1 : rs.all (planeVertexValid {N})=true := by decide +kernel',
 f'theorem h2 : planeVertexRoute Qplus {N} rs=W := by decide +kernel',
 f'theorem h3 : planeRefCheck P S W {N}=true := by decide +kernel',
 f'theorem h4 : planeCoverCheck W S E C {N}=true := by decide +kernel',
 '#print axioms h4','end SelectionProjection.Certificate.WideGeneral.PlaneRelationBench'])
open(f'PlaneRelationBench{k}.lean','w').write('\n'.join(o)+'\n')
print('actual lanes',N,'source bytes',sum(len(x)+1 for x in o),flush=True)

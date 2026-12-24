"""Test actual reference-table lookup in bitplane order by a packed
Benes permutation, plus compact run-length input and bit transpose.
Not a full selection checker. External generation is not trusted:
the benchmark checks the entire final packed word in Lean.
"""
import sys,gzip,json,collections,time
from benes_route import route,verify
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
k=int(sys.argv[1]);N=1<<k;b=9;width=1<<b
data=[];prev={};ids={};t=time.monotonic()
for mode,obj in stream_items('root-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj;key=(sid,i);P=r['P'];pk=sum(x<<(16*h)for h,x in enumerate(P));rank=r['k']-1;n=len(P);budget=r['b']
 if r['rule'][0]=='grouped':
  for D,U,c,rev,f,ref,ps in r['rule'][1]:
   if ref[0]=='node':
    q=tuple(ref[1:]);w,qn,qk,qb=prev[q];rid=('n',*q)
   else:
    _,tag,T,qk,v=ref;qn=len(T);qk-=1;qb=v-1;w=sum(x<<(16*h)for h,x in enumerate(T));rid=('b',tag,tuple(T),qk)
   if rid not in ids:ids[rid]=len(ids)
   idx=ids[rid]
   record=w|(qn<<256)|(qk<<264)|(qb<<272)|(idx<<288)
   assert record.bit_length()<width
   data.append((idx,record))
   if len(data)==N:break
 prev[key]=(pk,n,rank,budget)
 if len(data)==N:break
assert len(data)==N
ordering=sorted(range(N),key=lambda i:data[i][0]);inverse=[0]*N
for a,i in enumerate(ordering):inverse[i]=a
# Faster inverse calculation in Benes implementation
s=open('benes_route.py').read();s=s[s.index('def apply_stage'):s.index('if __name__')]
s=s.replace('inv=[f.index(j) for j in range(n)]','inv=[0]*n\n for i,j in enumerate(f):inv[j]=i')
exec(s)
rs=route(inverse);verify(inverse,rs)
assert all(data[ordering[inverse[i]]]==data[i]for i in range(N))
# index-coordinate rotation output position -> original lane-major position.
tbits=k+b;f=[(i+b)%tbits for i in range(tbits)];seen=set();stages=[]
for a in range(tbits):
 if a in seen:continue
 cyc=[];x=a
 while x not in seen:
  seen.add(x);cyc.append(x);x=f[x]
 for y in cyc[1:]:stages.append(tuple(sorted((a,y))))
for pos in (0,1,N-1,N,N+1,N*width-1,123456%(N*width)):
 z=pos
 for a,c in stages:
  if (z>>a^z>>c)&1:z^=(1<<a)|(1<<c)
 assert z==(pos%N)*width+pos//N

def literal(v):return '0x'+format(v,'x')
def pack_expr(v,bits):
 if bits<=2048:return literal(v)
 h=bits//2
 return f'(joinWords {pack_expr(v&((1<<h)-1),h)} {pack_expr(v>>h,bits-h)} {h})'
def repeat_runs(seq):
 run=[];start=0
 for i in range(1,len(seq)+1):
  if i==len(seq)or seq[i]!=seq[start]:
   cnt=i-start
   while cnt:
    j=cnt.bit_length()-1;run.append((f'(repeatWord {literal(seq[start])} {width} {j})',width*(1<<j)));cnt-=1<<j
   start=i
 def join(lst):
  if len(lst)==1:return lst[0]
  h=len(lst)//2;a,x=join(lst[:h]);b,y=join(lst[h:]);return f'(joinWords {a} {b} {x})',x+y
 return join(run)
W0,nbits=repeat_runs([data[i][1]for i in ordering])
assert nbits==N*width
# Build exact independent expected bitplanes using bytes and bit packing.
planes=[bytearray(N//8)for _ in range(width)]
for i,(_,w)in enumerate(data):
 while w:
  l=w&-w;j=l.bit_length()-1;planes[j][i//8]|=1<<(i%8);w^=l
expected=int.from_bytes(b''.join(planes),'little')
sortedPlanes=[bytearray(N//8)for _ in range(width)]
for i,x in enumerate(ordering):
 w=data[x][1]
 while w:
  l=w&-w;j=l.bit_length()-1;sortedPlanes[j][i//8]|=1<<(i%8);w^=l
sortedWord=int.from_bytes(b''.join(sortedPlanes),'little')
o=['import PlaneRoute','namespace SelectionProjection.Certificate.PlaneBench','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',
'def idxZero (t p:ℕ):ℕ:=repeatWord (2^(2^p)-1) (2^(p+1)) (t-p-1)',
'def idxOne (t p:ℕ):ℕ:=idxZero t p<<<2^p',
'def idxSwap (W t a b:ℕ):ℕ:=swapMasked W (idxOne t a&&&idxZero t b) (2^b-2^a)',
'def idxRoute (W t:ℕ):List (ℕ×ℕ)→ℕ | []=>W | (a,b)::xs=>idxSwap (idxRoute W t xs) t a b',
f'def W0 : ℕ := {W0}',
f'def transposed : ℕ := idxRoute W0 {tbits} ['+', '.join(f'({a},{c})'for a,c in stages)+']',
'def routes : Route := ['+', '.join(f'({d},{pack_expr(M,N)})'for d,M in rs)+']',
f'def expected : ℕ := {pack_expr(expected,N*width)}',
f'theorem routesValid : routes.all (planeStageValid {N})=true := by decide +kernel',
f'theorem checkGather : planeRoute transposed {N} {b} routes=expected := by decide +kernel',
'#print axioms checkGather','end SelectionProjection.Certificate.PlaneBench']
# planeRoute is recursive on tail, matching bitRouteMap application order
out=f'PlaneGatherBench{k}.lean';open(out,'w').write('\n'.join(o)+'\n')
print('actual groups',N,'unique target ids',len(ids),'route stages',len(rs),'transpose swaps',len(stages),'source bytes',sum(len(x)+1 for x in o),'seconds',time.monotonic()-t,flush=True)

r=[x for x in o if not x.startswith('def W0') and not x.startswith('def idx')]
r=[f'def transposed : ℕ := {pack_expr(sortedWord,N*width)}'if x.startswith('def transposed')else x for x in r]
open(f'PlaneRouteOnlyBench{k}.lean','w').write('\n'.join(r)+'\n')
u=[x for x in o if not (x.startswith('def routes')or x.startswith('theorem routesValid')or x.startswith('def expected')or x.startswith('theorem checkGather'))]
u.insert(-2,f'def expected : ℕ := {pack_expr(sortedWord,N*width)}')
u.insert(-2,'theorem checkGather : transposed=expected := by decide +kernel')
open(f'PlaneTransposeOnlyBench{k}.lean','w').write('\n'.join(u)+'\n')

# Directly compute sorted run input from the packed claim table.
rawById={}
for i,record in data:
 raw=record&((1<<288)-1)
 assert rawById.get(i,raw)==raw
 rawById[i]=raw
blocks=[]
for i in range(0,len(ids),256):
 vals=[rawById[j]for j in range(i,min(len(ids),i+256))]
 v=sum(w<<(288*j)for j,w in enumerate(vals))
 blocks.append(pack_expr(v,288*256))
runs=[];start=0;seq=[data[i][0]for i in ordering]
for i in range(1,len(seq)+1):
 if i==len(seq)or seq[i]!=seq[start]:
  cnt=i-start
  while cnt:
   j=cnt.bit_length()-1;runs.append(f'(.run {seq[start]} {j})');cnt-=1<<j
  start=i
def joinruns(xs):
 if len(xs)==1:return xs[0]
 h=len(xs)//2
 return f'(.join {joinruns(xs[:h])} {joinruns(xs[h:])})'
v=sum(data[ordering[i]][1]<<(width*i)for i in range(N))
z=['import PackedRunTable','namespace SelectionProjection.Certificate.WideGeneral.RunBench','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',
'def T : PackedClaimTable := ⟨#['+', '.join(blocks)+f'],{len(ids)}⟩',
f'def R : RunTable := {joinruns(runs)}',
f'def expected : ℕ := {pack_expr(v,N*width)}',
f'theorem valid : R.valid T=true := by decide +kernel',
f'theorem checkPack : R.pack T=expected := by decide +kernel',
'#print axioms checkPack','end SelectionProjection.Certificate.WideGeneral.RunBench']
open(f'PackedRunBench{k}.lean','w').write('\n'.join(z)+'\n')
print('packed run benchmark groups',N,'unique',len(ids),'run leaves',len(runs),'source bytes',sum(len(x)+1 for x in z),flush=True)

funBlocks=[]
for i in range(0,len(ids),64):
 vals=[rawById[j]for j in range(i,min(len(ids),i+64))]
 v=sum(w<<(288*j)for j,w in enumerate(vals))
 funBlocks.append(literal(v))
def funTree(a,b):
 if a+1==b:return funBlocks[a]
 mid=(a+b)//2
 return f'(if i<{mid} then {funTree(a,mid)} else {funTree(mid,b)})'
zz=[x.replace('import PackedRunTable','import FunctionRunTable').replace('RunTable','FunctionRunTable').replace('FunctionFunctionRunTable','FunctionRunTable') for x in z if not x.startswith('def T :')]
zz.insert(5,'def blocks (i:ℕ):ℕ := '+funTree(0,len(funBlocks)))
zz.insert(6,f'def T : FunctionClaimTable := ⟨blocks,{len(ids)}⟩')
open(f'FunctionRunBench{k}.lean','w').write('\n'.join(zz)+'\n')
print('function table blocks',len(funBlocks),'source bytes',sum(len(x)+1 for x in zz),flush=True)

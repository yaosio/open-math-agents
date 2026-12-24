import json,gzip,sys
from pathlib import Path
from projection_bound import below,bits
from benes_route import route,verify
s=open('biclique_cover_profile.py').read();exec(s[:s.index('prior={};stats=')])
# Select exactly 8192 actual groups from original direct pilot with <=8
# verified rectangles (avoids an oversized rare target).
N=8192
idx=json.load(open('global-exact-index.json'));ids={(s,i):id for s,i,id in idx['nodes']}
target=[p for a in json.load(open('cluster8192-pilot-0.json'))for p in a];selected=set(target)
prior={};nodes={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 s,i,r=obj;prior[s,i]=tuple(r['P'])
 if ids[s,i]in selected:nodes[ids[s,i]]=r
data=[]
for pid in target:
 r=nodes[pid];n=len(r['P'])
 for D,U,c,rev,f,rr,ps in r['rule'][1]:
    S=((1<<n)-1)^(D|U);Q=tuple(rr[2])if rr[0]=='base'else prior[tuple(rr[1:])]
    if rev:Q=below(Q)
    rects=list(cover(Q))
    if len(rects)>8:continue
    m=len(Q);active=(1<<m)-1
    rects+= [(0,0)]*(8-len(rects))
    p=[None]*16
    for x,y in zip(bits(S),f):p[x]=y
    unused=iter([x for x in range(16)if x not in f]);p=[next(unused)if x is None else x for x in p]
    rs=route(p);verify(p,rs)
    W=sum(Q[x]<<(16*x)for x in range(m))|sum(1<<(17*x)for x in range(m))
    # Exact inverse-permutation pullback of source active reflexive relation.
    E=sum(1<<(16*x+y)for x in range(16)for y in range(16)if (W>>(16*p[x]+p[y]))&1)
    V=sum(a<<(32*j) | b<<(32*j+16) for j,(a,b)in enumerate(rects)) | (active<<256)
    data.append((W,E,V,rs))
    if len(data)==N:break
 if len(data)==N:break
assert len(data)==N,len(data)
def planes(vals,nplanes):
 p=[bytearray(N//8)for _ in range(nplanes)]
 for i,w in enumerate(vals):
  while w:
   l=w&-w;j=l.bit_length()-1;p[j][i//8]|=1<<(i%8);w^=l
 return int.from_bytes(b''.join(p),'little')
def lit(v,b):
 if b<=8192:return hex(v)
 if not v:return '0'
 h=b//2;return f'(joinWords {lit(v&((1<<h)-1),h)} {lit(v>>h,b-h)} {h})'
out=['import CachedMasks8192','import FastRectOps','namespace SelectionProjection.Certificate.WideGeneral.SparseRouteInput','set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000','def joinWords(a b d:ℕ):ℕ:=a|||(b<<<d)']
for f,ix,k in [('Q',0,256),('expected',1,256),('packed',2,272)]:
 out.append(f'def {f}:ℕ:={lit(planes([r[ix]for r in data],k),N*k)}')
rs=[]
for j in range(7):
 rs.append(f'({data[0][-1][j][0]},{lit(planes([r[-1][j][1]for r in data],16),16*N)})')
out+=['def route : Route := ['+', '.join(rs)+']','end SelectionProjection.Certificate.WideGeneral.SparseRouteInput']
Path('SparseRouteInput.lean').write_text('\n'.join(out)+'\n')
print('groups',len(data),'bytes',Path('SparseRouteInput.lean').stat().st_size)

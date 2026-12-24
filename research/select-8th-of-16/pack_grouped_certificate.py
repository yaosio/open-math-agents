"""Compact, lossless up to renumbering and strengthening analytic base claims.
Ordinary proof serialization only; no claim of fast Lean verification.
Each branch group uses two 16-bit cuts, flags, a 24-bit chronological ID,
a nibble-packed permutation and nibble-packed representative pairs.
The corresponding logical checker must still validate every inference.
"""
import sys,gzip,json,struct,time,collections
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
codes=['grouped','project','opening','adjacent-median']
bcodes=['static','extreme','budget']
def u24(i):assert 0<=i<2**24;return i.to_bytes(3,'little')
def arr(P):return struct.pack('<'+'H'*len(P),*P)
def pk(f):return sum(x<<(4*i)for i,x in enumerate(f)).to_bytes((len(f)+1)//2,'little')
def encode(inp,out):
 base={};N={};root=None;counts=collections.Counter();t=time.monotonic()
 for mode,obj in stream_items(inp):
  if mode=='root':root=tuple(obj)
  if mode=='node':N[tuple(obj[:2])]=len(N)
  if mode=='base':
   tag,P,k,v=obj;key=(tag,tuple(P),k);assert key not in base;base[key]=(len(base),v)
 with open(out,'wb')as f:
  f.write(b'SC16\x01'+struct.pack('<III',len(base),len(N),N[root]))
  for (tag,P,k),(i,v) in base.items():f.write(bytes([bcodes.index(tag),len(P),k,v])+arr(P))
  def idx(ref,cur):
   if ref[0]=='base':
    i,v=base[ref[1],tuple(ref[2]),ref[3]];assert v>=ref[4]
   else:
    q=N[tuple(ref[1:])];assert q<cur;i=len(base)+q
   return u24(i)
  for mode,obj in stream_items(inp):
   if mode!='node':continue
   sid,i,r=obj;cur=N[sid,i];P=r['P'];k=r['k'];b=r['b'];tag,*w=r['rule'];n=len(P)
   data=bytearray(bytes([codes.index(tag),n,k,b])+arr(P))
   if tag=='grouped':
    gs,fb=w;assert not fb;data.append(len(gs))
    for D,U,c,rev,perm,ref,ps in gs:
     assert c<32 and len(perm)==n-(D|U).bit_count()
     g=struct.pack('<HHB',D,U,c|(rev<<5))+idx(ref,cur)+pk(perm)+bytes([len(ps)])+bytes(16*x+y for x,y in ps)
     data+=g;counts['groupbytes']+=len(g);counts['groups']+=1
   elif tag=='project':
    D,U,c,ref=w;data+=struct.pack('<HHB',D,U,c)+idx(ref,cur)
   elif tag=='opening':
    path,ref=w;data+=bytes([len(path)])+bytes(16*x+y for x,y in path)+idx(ref,cur)
   else:data+=idx(w[0],cur)
   f.write(data);counts['nodes']+=1
 print('encoded',counts,'bytes',__import__('os').path.getsize(out),'seconds',time.monotonic()-t,flush=True)
def decode(inp,out):
 with open(inp,'rb')as f,gzip.open(out,'wt')as g:
  def get(n):
   x=f.read(n);assert len(x)==n;return x
  def uf(n):return int.from_bytes(get(n),'little')
  def pos(n):return list(struct.unpack('<'+'H'*n,get(2*n)))
  def pairs():return [list(divmod(x,16))for x in get(uf(1))]
  assert get(5)==b'SC16\x01';nb,nn,root=struct.unpack('<III',get(12));bases=[]
  for _ in range(nb):
   tag,n,k,v=get(4);bases.append([bcodes[tag],pos(n),k,v])
  def ref(i):
   r=uf(3)
   if r<nb:return ['base',*bases[r]]
   assert r-nb<i
   return ['node',0,r-nb]
  def write(obj):g.write(json.dumps(obj,separators=(',',':')))
  g.write('{"root":');write([0,root]);g.write(',"nodes":[')
  for i in range(nn):
   t,n,k,b=get(4);P=pos(n);tag=codes[t]
   if tag=='grouped':
    gs=[]
    for _ in range(uf(1)):
     D,U,z=struct.unpack('<HHB',get(5));assert z<64;c=z&31;rev=bool(z>>5)
     r=ref(i);m=n-(D|U).bit_count();p=uf((m+1)//2)
     perm=[(p>>(4*j))&15 for j in range(m)];ps=pairs()
     gs.append([D,U,c,rev,perm,r,ps])
    rule=[tag,gs,[]]
   elif tag=='project':
    D,U,c=struct.unpack('<HHB',get(5));rule=[tag,D,U,c,ref(i)]
   elif tag=='opening':rule=[tag,pairs(),ref(i)]
   else:rule=[tag,ref(i)]
   if i:g.write(',')
   write([0,i,dict(P=P,k=k,b=b,rule=rule)])
  assert f.read(1)==b''
  g.write('],"base":');write(bases);g.write('}')
 print('decoded',nn,nb,flush=True)
if __name__=='__main__':
 (encode if sys.argv[1]=='encode'else decode)(*sys.argv[2:])

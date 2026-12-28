"""Iterate exact cyclic forward image, allowing initial pure0 again each layer.
A cycle in a quotient via strong labeled bisimulation lifts to a power
of that cyclic walk (repeat to a repeated vertex), enough for termination.
Pure0 phase cycles added on purpose, since pure0 is the initial language.
"""
import collections,time,sys,json
def topo2(G):
 n=len(G);d=[0]*n
 for es in G:
  for v in es[2]:d[v]+=1
 Q=collections.deque(i for i,x in enumerate(d) if x==0);O=[]
 while Q:
  u=Q.popleft();O.append(u)
  for v in G[u][2]:
   d[v]-=1
   if d[v]==0:Q.append(v)
 return O if len(O)==n else None
def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x-=b
def fwd(G):
 n=len(G);O=topo2(G)
 if O is None:return None
 R=[[0]*3 for _ in G]
 for u in reversed(O):
  R[u][0]|=1<<u
  for v in G[u][2]:
   for r in range(3):R[u][(r+1)%3]|=R[v][r]
 H=[[set() for _ in range(3)] for _ in range(3*n)]
 for u in range(n):
  for c in range(3):H[3*u+c][0].add(3*u+(c+1)%3)
  for r in range(3):
   for v in bits(R[u][r]):
    for b in (0,1):
     H[3*u+(b-r)%3][b+1].update(3*w for w in G[v][b])
 return H
def quotient(G):
 n=len(G);p=[0]*n
 while True:
  D={};q=[]
  for es in G:
   z=tuple(tuple(sorted({p[v] for v in e})) for e in es)
   q.append(D.setdefault(z,len(D)))
  if p==q:break
  p=q
 H=[[set() for _ in range(3)] for _ in D]
 for u,es in enumerate(G):
  for a in range(3):H[p[u]][a].update(p[v] for v in es[a])
 return H
def sim(G,H):
 # greatest label preserving simulation relation, G->H: each transition from u
 # can be matched from v, successors related. All G states must simulate.
 a=len(G);b=len(H);M=[(1<<b)-1]*a
 inc=[[0]*b for _ in range(3)]
 for v,es in enumerate(H):
  for c in range(3):
   for u in es[c]:inc[c][u]|=1<<v
 while True:
  J=[]
  for u,es in enumerate(G):
   m=M[u]
   for c in range(3):
    for w in es[c]:
     v=0
     for x in bits(M[w]):v|=inc[c][x]
     m&=v
     if not m:break
    if not m:break
   J.append(m)
  if not all(J):return False
  if J==M:return True
  M=J
def run(maxk):
 G=[[{0},set(),set()]];t=time.monotonic();old=[]
 for i in range(1,maxk+1):
  H=fwd(G)
  if H is None:print('TERMINAL 2 CYCLE depth',i-1);return
  R=quotient(H)
  print('depth',i,'raw',len(H),'quotient',len(R),'edges',sum(len(x) for e in R for x in e),'t',time.monotonic()-t,flush=True)
  if topo2(R) is None:print('TERMINAL 2 CYCLE',i,flush=True);return
  if len(R)<10000 and sim(R,G):
   print('GLOBAL INDUCTIVE GRAPH CERTIFICATE',i-1,G,flush=True)
   json.dump([[sorted(x) for x in e] for e in G],open('srs-aaa-babb/source/forward-certificate.json','w'));return
  if len(R)>30000:print('STOP growth limit');return
  G=R
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 12)

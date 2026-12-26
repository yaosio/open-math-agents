"""Inductive constructive proof of minimum discrepancy 2 for every k>=5.
No search above the finite initial seed 6..11. Uses explicit Latin squares,
permutation-cycle joins, and Tuscan path products. Pure Python verifier."""
import json,time,itertools,sys

def cycles(p):
 seen=set();out=[]
 for i in range(len(p)):
  if i in seen:continue
  c=[];a=i
  while a not in seen:seen.add(a);c.append(a);a=p[a]
  assert a==i;out.append(c)
 return out
def sign(p):return (len(p)-len(cycles(p)))%2
def endpoint(P):
 f=[None]*len(P)
 for p in P:f[p[0]]=p[-1]
 assert sorted(f)==list(range(len(P)))
 return f
def tuscan(P,cyclic=False):
 m=len(P)
 assert all(sorted(p)==list(range(m)) for p in P)
 assert sorted(p[0] for p in P)==list(range(m))
 assert sorted(p[-1] for p in P)==list(range(m))
 assert len({e for p in P for e in zip(p,p[1:])})==m*(m-1)
 if cyclic:assert len(cycles(endpoint(P)))==1
 return P
def word(P):
 tuscan(P,True);Q={p[0]:p for p in P};k=len(P);s=0;w=[]
 for _ in range(k):w+=Q[s];s=Q[s][-1]
 assert s==0 and len(set(zip(w,w[1:]+w[:1])))==k*k
 return w
def zigzag(m):
 assert m%2==0;w=[0]
 for i in range(1,m//2+1):
  w.append(i)
  if i<m//2:w.append(-i)
 return tuscan([[(x+r)%m for x in w] for r in range(m)])
def latin(m):
 if m%2:
  L=[[(i+j)%m for j in range(m)] for i in range(m)]
  T=[(i,i) for i in range(m)]
 else:
  q=m-1;L=[[(i+j)*((q+1)//2)%q if i!=j else q for j in range(q)]+[i] for i in range(q)]+[list(range(m))]
  T=[(i,(i+1)%q) for i in range(q)]+[(q,q)]
 return L,T
def latin_check(L,T):
 m=len(L)
 assert all(sorted(r)==list(range(m)) for r in L)
 assert all(sorted(r)==list(range(m)) for r in zip(*L))
 assert sorted(i for i,j in T)==list(range(m))
 assert sorted(j for i,j in T)==list(range(m))
 assert sorted(L[i][j] for i,j in T)==list(range(m))
def mixed_latin(m):
 assert m>=7 and m%2
 q=m-2;L,T=latin(q+1)
 M=[r+[None] for r in L]+[[None]*m]
 for i,j in T:M[i][q+1]=L[i][j];M[q+1][j]=L[i][j];M[i][j]=q+1
 M[q+1][q+1]=q+1
 U=[(0,4),(1,q),(2,2),(q,3),(q+1,q+1)]+[(i,(i+2)%q) for i in range(3,q)]
 latin_check(M,U)
 assert sign(M[q])==1 and sign(M[q+1])==0
 return M,U
def alternating(m,LT=None):
 L,T=LT or latin(m);latin_check(L,T)
 T=dict(T);B={j:i for i,j in T.items()}
 R=[]
 for i,j in sorted(T.items()):
  r=L[i][j];f=[row.index(r) for row in L];p=[m+i]
  for z in range(1,m+1):
   a=(i+z)%m;p.append(a)
   if z<m:p.append(m+B[f[a]])
  R.append(p)
 assert all(sorted(p)==list(range(2*m)) and p[0]==m+i and p[-1]==i for i,p in enumerate(R))
 return R
def double(P,Q,LT=None):
 m=len(P);tuscan(P);tuscan(Q);by_start={p[0]:p for p in Q}
 R=[list(p)+[m+v for v in by_start[p[-1]]] for p in P]+alternating(m,LT)
 return tuscan(R)
def cut(P,Q):
 m=len(P);tuscan(P);assert sorted(Q)==list(range(m))
 color={e:i for i,p in enumerate(P) for e in zip(p,p[1:])}
 edges={color[e]:e for e in zip(Q,Q[1:])};miss=set(range(m))-set(edges)
 assert len(miss)==1;s=next(iter(miss));assert P[s][0]==Q[0]
 R=[]
 for i,p in enumerate(P):
  p=[m]+list(p)
  if i==s:j=0
  else:a,b=edges[i];j=p.index(a);assert p[j+1]==b
  R.append(p[j+1:]+p[:j+1])
 R.append([m]+Q)
 return tuscan(R,True)
def odd_from(P):
 m=len(P);u,v=P[0][-2:];lab={a:i for i,a in enumerate([u,v]+[a for a in range(m) if a not in (u,v)])}
 P=[[lab[a] for a in p] for p in P]
 Q=[[1-a if a<2 else a for a in p[::-1]] for p in P]
 R=double(P,Q)
 rainbow=[m,m+1]
 for a in range(2,m):rainbow.extend([a,m+a])
 rainbow.extend([0,1])
 return cut(R,rainbow)
def remove_other(P,v):
 n=len(P);R=[]
 for p in P:
  q=list(p)+[n];i=q.index(v);q=q[i+1:]+q[:i];q=[x-(x>v) for x in q];R.append(q)
 return tuscan(R)
def even_endpoint_from_odd(P):
 u=len(P);assert u>=7 and u%2
 L,T=mixed_latin(u);T=dict(T)
 s=sign(endpoint(remove_other(P,0)))
 # Desired s + row-sign(0) + row-sign(last) + 1 == 0 mod2
 for a,b in itertools.permutations(range(u),2):
  if (s+sign(L[a])+sign(L[b])+1)%2==0:break
 else:raise AssertionError
 order=[a]+[i for i in range(u) if i not in (a,b)]+[b]
 R=double(P,P,([L[i] for i in order],[(j,T[i]) for j,i in enumerate(order)]))
 Q=remove_other(R,0);assert sign(endpoint(Q))==0
 return Q
def compose(p,q):return [p[x] for x in q]
def cycle_partner(g):
 # Find f and h=g*f both full cycles, given an even permutation g.
 m=len(g);assert sign(g)==0
 parts=cycles(g);odds=[c for c in parts if len(c)%2];evens=[c for c in parts if not len(c)%2]
 f=list(g);h=compose(g,f)
 blocks=[set(c) for c in odds]
 def swap(a,b):f[a],f[b]=f[b],f[a]
 for a,b in zip(evens[::2],evens[1::2]):
  S=set(a+b);swap(a[0],b[0]);h=compose(g,f)
  cs=[c for c in cycles(h) if c[0] in S];assert len(cs)==3
  abc={c[0] for c in cs}
  c=next(c for c in cycles(f) if c[0] in S)
  x,y,z=[v for v in c if v in abc]
  f[x],f[y],f[z]=f[y],f[z],f[x]
  assert len([c for c in cycles(f) if c[0] in S])==1 and len([c for c in cycles(compose(g,f)) if c[0] in S])==1
  blocks.append(S)
 lead=next(iter(blocks[0]))
 for S in blocks[1:]:swap(lead,next(iter(S)))
 assert len(cycles(f))==len(cycles(compose(g,f)))==1
 return f
def relabel_endpoint(P,f):
 a=cycles(endpoint(P));b=cycles(f);assert len(a)==len(b)==1
 lab=dict(zip(a[0],b[0]));Q=[[lab[x] for x in p] for p in P]
 assert endpoint(Q)==f;return Q
def extend(P,Q):
 m=len(P);color={e:i for i,p in enumerate(P) for e in zip(p,p[1:])}
 cuts={color[e]:e for e in zip(Q,Q[1:])};missing=set(range(m))-set(cuts)
 assert len(missing)==1;s=next(iter(missing));assert P[s][-1]==Q[-1]
 R=[]
 for i,p in enumerate(P):
  p=list(p)
  if i==s:p.append(m)
  else:a,b=cuts[i];j=p.index(a);assert p[j+1]==b;p.insert(j+1,m)
  R.append(p)
 R.append([m]+Q);return tuscan(R,True)
D={}
def seeds():
 P=json.load(open('dbextend-seed.json'));cert=json.load(open('dbextend-certificate.json'))
 D[6]=tuscan(P,True)
 for m in range(6,11):D[m+1]=extend(D[m],cert[m-6])
 # Our all-k induction uses k6..11. m=6,10 ('2 mod4', half odd 3,5)
 # need finite even-endpoint alternatives from these known Tuscan rows.
def even_endpoint(m):
 if m%4==0:return zigzag(m)
 if m in (6,10):
  for v in range(m+1):
   P=remove_other(D[m],v)
   if sign(endpoint(P))==0:return P
  raise AssertionError
 return even_endpoint_from_odd(build(m//2))
def build(k):
 if k in D:return D[k]
 m=k//2
 P=build(m)
 if k%2:R=odd_from(P)
 elif m%2:R=double(P,P)
 else:
  Q=even_endpoint(m);g=endpoint(Q);f=cycle_partner(g);R=double(relabel_endpoint(P,f),Q)
 D[k]=tuscan(R,True);return R
if __name__=='__main__':
 seeds();st=time.perf_counter();lim=int(sys.argv[1]) if len(sys.argv)>1 else 201
 w5=json.load(open('dblayer-5-3.json'));assert len(w5)==25 and len(set(zip(w5,w5[1:]+w5[:1])))==25
 for a in range(5):
  for b in range(5):
   h=[0]
   for c in w5:h.append(h[-1]+(c==a)-(c==b))
   assert max(h)-min(h)<=2
 for k in range(6,lim+1):
  w=word(build(k))
  if k%20==0 or k==lim:print(k,'verified',round(time.perf_counter()-st,3),flush=True)
 print('ALL',5,lim,'verified')

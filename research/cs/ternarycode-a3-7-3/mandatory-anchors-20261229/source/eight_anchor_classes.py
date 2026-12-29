"""Independent exact 8-word anchor class enumeration, mark center and common coordinate.
No-full-triple branch uses disjoint red/blue degree<=2 triangle-free support graphs.
"""
import itertools,json,time,sys
from collections import Counter,defaultdict
E=list(itertools.combinations(range(6),2));ei={e:i for i,e in enumerate(E)}
P=list(itertools.permutations(range(6)))
maps=[tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in E) for p in P]
def trans(q,p):
 return sum(1<<p[i] for i in range(15) if q>>i&1)
def adj(q):
 A=[[] for _ in range(6)]
 for i,(a,b) in enumerate(E):
  if q>>i&1:A[a].append(b);A[b].append(a)
 return [sorted(a) for a in A]
def valid(q,tri):
 A=adj(q)
 if max(map(len,A))>2:return False
 return not tri or not any(len(a)==2 and a[1] in A[a[0]] for a in A)
def allgraphs(k,tri):
 return {sum(1<<i for i in q) for q in itertools.combinations(range(15),k) if valid(sum(1<<i for i in q),tri)}
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def full(a,b,c):
 return sum(len({x,y,z})==3 for x,y,z in zip(a,b,c))==3 and all(len({x,y,z})!=2 for x,y,z in zip(a,b,c))
def generate(no=True):
 result=[];stats=[]
 for k,l in ((4,3),(5,2),(6,1)):
  red=allgraphs(k,no);blue=allgraphs(l,no);rreps=[];seen=set()
  for q in sorted(red):
   if q in seen:continue
   orb={trans(q,g) for g in maps};seen|=orb;rreps.append(q)
  graphcount=0;start=len(result)
  for r in rreps:
   aut=[j for j,g in enumerate(maps) if trans(r,g)==r];Bs=set()
   for b in sorted(blue):
    if no and r&b:continue
    if b in Bs:continue
    Bs.update(trans(b,maps[j]) for j in aut);graphcount+=1
    A,B=adj(r),adj(b);I=[i for i in range(6) if A[i] and B[i]];idx={x:i for i,x in enumerate(I)}
    both=[j for j in aut if trans(b,maps[j])==b];seenx=set()
    def action(x,p):
     z=0
     for i in I:
      a=int(len(A[i])==2 and p[A[i][0]]>p[A[i][1]]);b=int(len(B[i])==2 and p[B[i][0]]>p[B[i][1]])
      z|=((x>>idx[i]&1)^a^b)<<idx[p[i]]
     return z
    for x in range(1<<len(I)):
     if x in seenx:continue
     seenx.update(action(x,P[j]) for j in both)
     W=[(0,)*7]
     for col,q,AA in ((1,r,A),(2,b,B)):
      for j,(i,h) in enumerate(E):
       if not q>>j&1:continue
       w=[0]*7;w[0]=col
       for a,z in ((i,h),(h,i)):w[a+1]=1+(AA[a].index(z)^(x>>idx[a]&1 if col==2 and a in idx else 0))
       W.append(tuple(w))
     if any(hd(a,b)<3 for a,b in itertools.combinations(W,2)):continue
     if no:assert not any(full(a,b,c) for a,b,c in itertools.combinations(W,3))
     result.append(W)
  stats.append((k,l,len(rreps),graphcount,len(result)-start))
 print('no-triples',no,'stats',stats,'total',len(result),flush=True)
 return result,stats
if __name__=='__main__':
 no=bool(int(sys.argv[1]));W,S=generate(no);json.dump(dict(classes=W,stats=S),open(f'/tmp/a373-eight-anchor-{int(no)}.json','w'))

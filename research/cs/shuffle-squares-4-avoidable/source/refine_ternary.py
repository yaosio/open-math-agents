from collections import Counter,deque
import sys
# Classical ternary square-free Thue word, 0->012,1->02,2->1.
n=int(sys.argv[1]) if len(sys.argv)>1 else 2000
limit=int(sys.argv[2]) if len(sys.argv)>2 else 36
w='0'
while len(w)<n:w=''.join({'0':'012','1':'02','2':'1'}[c] for c in w)
w=w[:n]
# parity DSU: val[i] XOR val[root]
class DSU:
 def __init__(self,n):self.p=list(range(n));self.x=[0]*n
 def find(self,i):
  if self.p[i]!=i:
   j=self.p[i];r,a=self.find(j);self.p[i]=r;self.x[i]^=a
  return self.p[i],self.x[i]
 def unite(self,i,j,c):
  r,a=self.find(i);s,b=self.find(j)
  if r==s:return a^b==c,False
  self.p[r]=s;self.x[r]=a^b^c
  return True,True
def constraints(w,i,j,sym):
    # each matching induces a forbidden conjunction of equality constraints; 
    # clauses use only projected matching occurrences of sym.
    out=set()
    def f(k,q,edges):
        if k==j:
            if not q:out.add(tuple(edges))
            return
        if len(q)>j-k:return
        c=w[k]
        if q and w[q[0]]==c:
            f(k+1,q[1:],edges+[(q[0],k)] if c==sym else edges)
        f(k+1,q+(k,),edges)
    f(i,(),[])
    return out
for sym in '012':
 idx={j:i for i,j in enumerate(j for j,x in enumerate(w) if x==sym)}
 d=DSU(len(idx));count=Counter();clauses=[];contr=None
 for j in range(1,n+1):
  p=0;ns=0
  for i in range(j-1,max(-1,j-limit-1),-1):
   p^=1<<int(w[i]);ns+=w[i]==sym
   if p or ns>8:continue
   for E in constraints(w,i,j,sym):
    count[len(E)]+=1
    L=[(idx[a],idx[b]) for a,b in E]
    if not L:contr=(i,j,'no split letter',w[i:j]);break
    if len(L)==1:
     ok,new=d.unite(*L[0],1)
     if not ok:contr=(i,j,'odd mandatory cycle',w[i:j]);break
    else: clauses.append((L,i,j))
   if contr:break
  if contr:break
 # repeated propagations
 while not contr:
  newclauses=[];changed=0
  for es,i,j in clauses:
   L=set();sat=False
   for a,b in es:
    ra,xa=d.find(a);rb,xb=d.find(b)
    if ra==rb:
     if xa^xb:sat=True;break
    else:
     r,s=sorted((ra,rb));L.add((r,s,1^xa^xb))
   if sat:continue
   if any((a,b,c^1) in L for a,b,c in L):continue
   if not L:contr=(i,j,'all edges forced equal',w[i:j]);break
   if len(L)==1:
    ok,new=d.unite(*next(iter(L)))
    if not ok:contr=(i,j,'unit conflict',w[i:j]);break
    changed+=new
   else:newclauses.append((es,i,j))
  clauses=newclauses
  if not changed:break
 print(sym,'prefix tested',j,'constraints',dict(count),'live',len(clauses),'component count',len(set(d.find(i)[0] for i in idx.values())),'contradiction',contr,flush=True)

# Independent Python replay: full words, split by exact occupancies,
# greedy independent-set recursion. Supplied by independent helper.
import numpy as np,itertools,functools,time
P=[w for w in itertools.product(range(3),repeat=3) if next((i for i in w if i),0)==1]; W=np.array(list(itertools.product(range(3),repeat=7)))
data={}
for l in open('/tmp/a373-seven-nested-row-survivors.txt'):
 _,h,m,a,b,A,*C=l.split();h,m,a,b,A=map(int,(h,m,a,b,A));data.setdefault((h,m,a,b),[]).append((A,list(map(int,C))))
assert sum(map(len,data.values()))==55
def bits(v):return sum(1<<int(i) for i in np.flatnonzero(v))
def els(p):
 while p:
  x=p&-p;p^=x;yield x.bit_length()-1
def B(p,k):
 for _ in range(k-1):
  r=p
  if not r:return 0
  while r:
   t=r&-r;x=t.bit_length()-1;p^=t;r^=t;r&=~G[x]
 return p
def has(p,k):
 if k<=0:return True
 if p.bit_count()<k:return False
 r=B(p,k)
 while r:
  t=r&-r;r^=t;p^=t
  if has(p&G[t.bit_length()-1],k-1):return True
 return False
def gen(p,k,C=0):
 if k==0:yield C;return
 if p.bit_count()<k:return
 r=B(p,k)
 while r:
  t=r&-r;r^=t;p^=t
  yield from gen(p&G[t.bit_length()-1],k-1,C|t)
def filt(p,A):
 for x in els(A):p&=G[x]
 return p
def pop(p):return p.bit_count()
t0=time.monotonic();allrows=0;closed=0
for (h,m,a,b),lst in data.items():
 H=np.array(P[:6]+[P[6+h]]);sy=W@H%3@np.array([9,3,1]);V=W[np.array([bool(m>>int(s)&1) for s in sy])];assert len(V)==567
 D=np.count_nonzero(V[:,None,:]!=V[None,:,:],axis=2);G=[bits(x>=3) for x in D];full=(1<<len(V))-1
 M=[bits((V[:,a]==i)&(V[:,b]==j)) for i,j in itertools.product(range(3),repeat=2)];assert all(pop(z)==63 for z in M)
 labels=[list(els(z)) for z in M];cat=[list(gen(p,12)) for p in M];print('class',h,m,'catalog sizes',list(map(len,cat)),flush=True)
 assert all(not has(p,13) for p in M)
 for A,C in lst:
  anchor=sum(1<<labels[0][i] for i in range(63) if A>>i&1);assert pop(anchor)==12 and all((anchor^(1<<x))&~G[x]==0 for x in els(anchor))
  base=filt(full,anchor)|anchor;dir=int(sum(x>=34 for x in C[3:])<sum(x>=34 for x in C[:3]));linecount=0
  for v in range(3):
   line=[i*3+v if dir else v*3+i for i in range(3)];L=sum(M[i] for i in line);target=C[3*dir+v];seen=set()
   for c in line:
    u,w=[i for i in line if i!=c]
    for r in cat[c]:
     if r&base!=r or (c==0 and r!=anchor):continue
     q=filt(base,r);start=anchor if 0 in line and c!=0 else 0
     if start&q!=start:continue
     q=filt(q,start);fixed=r|start
     for k in (10,11,12):
      x=k-pop(start&M[u]);y=22-k-pop(start&M[w])
      if x<0 or y<0:continue
      if x>pop(q&M[u]) or y>pop(q&M[w]):continue
      U,T=q&M[u],q&M[w]
      if pop(U)-x>pop(T)-y:U,T,x,y=T,U,y,x
      if not has(U,x) or not has(T,y):continue
      for R in gen(U,x):
       for S in gen(filt(T,R),y):
        row=fixed|R|S;assert pop(row)==34 and row&L==row
        if row in seen:continue
        seen.add(row);assert target>=34,('invalid row cap',h,m,A,v,target)
        chosen=row|anchor;Q=filt(full,chosen);cn=pop(chosen);caps=[];pools=[]
        for i in range(9):
         z=Q&M[i];pools.append(z);k0=min(12-pop(chosen&M[i]),pop(z));assert k0>=0
         while k0 and not has(z,k0):k0-=1
         caps.append(k0)
        if cn+sum(caps)<100:continue
        cc=caps+[0];pools2=pools+[0];cap={}
        for i,j in itertools.combinations(range(10),2):
         k0=cc[i]+cc[j]
         if cc[i] and cc[j]:
          z=pools2[i]|pools2[j]
          while k0 and not has(z,k0):k0-=1
         cap[i,j]=k0
        @functools.lru_cache(None)
        def match(p):
         if not p:return 0
         i,*j=p;return min(cap[min(i,k),max(i,k)]+match(tuple(x for x in j if x!=k)) for k in j)
        upper=cn+match(tuple(range(10)));assert upper<100,('unresolved',h,m,A,v,upper)
   allrows+=len(seen);linecount+=len(seen)
  closed+=1;print('closed',closed,h,m,A,'row34',linecount,'total rows',allrows,'secs',round(time.monotonic()-t0,2),flush=True)
print('FINAL',closed,allrows,'seconds',time.monotonic()-t0)

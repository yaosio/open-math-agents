from itertools import product,permutations
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b));I={p:i for i,p in enumerate(V)}
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
def bits(S):
 while S:
  z=S&-S;S^=z;yield z.bit_length()-1
def enum(P,k,S=0):
 if k==0:yield S;return
 while P.bit_count()>=k:
  q=P&-P;P^=q;i=q.bit_length()-1;yield from enum(P&A[i],k-1,S|q)
todo=set(enum(A[0],4,1));assert len(todo)==2320
reps=[]
while todo:
 S=min(todo);W=[V[i] for i in bits(S)]
 orbit={sum(1<<I[tuple((s*(w[j]-o[j]))%3 for s,j in zip(sign,pi))] for w in W) for o in W for pi in permutations(range(4)) for sign in product((1,2),repeat=4)}
 assert orbit<=todo
 todo-=orbit;reps.append(S)
 print('rep',*bits(S),'orbit',len(orbit))
print('root types',len(reps))

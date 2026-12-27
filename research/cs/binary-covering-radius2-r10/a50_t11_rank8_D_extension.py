import itertools,collections,json
def p(x):return x.bit_count()&1
def basis(vals):
 B=[];S={0}
 for x in vals:
  if x not in S:B.append(x);S|={y^x for y in S}
 return B
def run(a,b):
 col=[1]*a+[2]*b+[3]
 rel=[sum(int(bool(c&(1<<j)))<<i for i,c in enumerate(col))for j in range(2)]
 E=[x for x in range(2048)if all(not p(x&r)for r in rel)]
 bs=basis([2047]+E);assert len(bs)==9 and bs[0]==2047
 D=[sum(((r>>i)&1)<<j for j,r in enumerate(bs[1:]))for i in range(11)]
 # translate D first point to zero, triple sums transform identically to D
 D=[x^D[0]for x in D];assert len(set(D))==11
 dif=collections.Counter(x^y for x,y in itertools.combinations(D,2));S=set(dif)
 cand=[]
 for x in range(256):
  if x in D:continue
  blk={x^d for d in D};cost=len(blk&S)
  if cost<=9-(55-len(S)):cand.append((x,cost,sorted(blk)))
 print(a,b,'D',D,'Ddiff',len(S),'cost hist',collections.Counter(x[1]for x in cand))
 zero=[x for x,c,_ in cand if c==0];adj={x:{y for y in zero if x!=y and x^y not in S}for x in zero}
 # maximum clique via greedy coloring (Tomita), return only max and witness.
 best=[]
 def rec(P,C):
  nonlocal best
  # color compatibility graph to get upper bound
  U=set(P);order=[];bounds=[];c=0
  while U:
   c+=1;V=set(U)
   while V:
    x=max(V,key=lambda x:len(adj[x]&U));U.remove(x);V.remove(x);V-=adj[x];order.append(x);bounds.append(c)
  for i in range(len(order)-1,-1,-1):
   if len(C)+bounds[i]<=len(best):break
   x=order[i];Q=P&adj[x]
   if len(C)+1>len(best):best=C+[x]
   if Q:rec(Q,C+[x])
   P.remove(x)
 rec(set(zero),[])
 print('max zero-cost disjoint',len(best),best,flush=True)
 json.dump({'D':D,'dif':sorted(S),'candidates':cand,'bestzero':best},open(f'a50-t11-rank8-D-extension-{a}-{b}.json','w'))
for a,b in [(5,5),(7,3)]:run(a,b)

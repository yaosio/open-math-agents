"""Combine disjoint refined Fourier coset costs with local simplex geometry."""
import json,sys,itertools,collections
P=json.load(open(sys.argv[1]));rows=collections.defaultdict(dict);bad=set()
for l in open(sys.argv[2]):
 p=l.split();i,bit,row,cost,cap=int(p[0]),int(p[2]),tuple(map(int,p[4].split(','))),int(p[6]),int(p[8])
 rows[i][(bit,*row)]=cost
 if cap:bad.add(i)
energy=int(sys.argv[3]);X={1<<i for i in range(6)};V=[i for i in range(64)if i.bit_count()in(3,5)]
G=[i for i in range(64)if i.bit_count()%2]
out=[];stats=collections.Counter()
for i,(B,T,g,E,co,n)in enumerate(P):
 if i in bad:out.append(i);stats['cap']+=1;continue
 a,b=B[0]-6,T[0]-6;wanted=(1 if g else 2)*(a+1)*(b+1)
 if len(rows[i])!=wanted:out.append(i);stats['unfinished']+=1;continue
 best=999;num=0;w=None
 for u in itertools.combinations(V,a):
  for v in itertools.combinations(V,b):
   if set(u)&set(v):continue
   BB=X|set(u);TT=X|set(v);C=collections.Counter(x^y for x in BB for y in TT)
   if max(C.values())>6 or sum(max(0,x-1)for x in C.values())>E:continue
   for gamma in ([0]if g else G):
    cost=co;ok=True
    for j in range(6):
     row=(0 if g else gamma>>j&1,sum(k>>j&1 for k in u),sum(k>>j&1 for k in v))
     c=rows[i].get(row,999);cost+=c
    eb=0 if g else sum(max(0,C[x^gamma]-1)for x in BB)
    eb+=eb%2
    score=98+2*eb+cost
    if score<best:best=score;w=(u,v,gamma,eb,cost)
    if score<=energy:num+=1
 if best<=energy:
  # Special residual Plotkin equality root, independent of E
  in0=sum(x*(x-1)//2 for x in B+T)
  if (a,b)==(0,0) and in0==46 and any(x==4 for x in B[1:]+T[1:]):
   stats['plotkin']+=1;continue
  out.append(i);stats['survivor']+=1;print('KEEP',i,'B/T/g/e/co',B[0],T[0],g,E,co,'score',best,'placements',num,'example',w)
 else:stats['local-cost']+=1
print('ROOTS',len(P),'KEEP',len(out),'stats',stats,'ids',out)

import itertools,collections,time,json
R=[]
for l in open('a50-rank9-zero23-packing.log'):
 a=l.split();i=int(a[0]);z=int(a[2]);r=int(a[4]);T=list(map(int,a[8:]))
 if z==3 and r==2:R.append((i,T))
def test(T):
 N=set(range(64));r=collections.Counter(x^y for x,y in itertools.combinations(T,2))
 P=[[],[]]
 for a,b,c in itertools.combinations(range(1,64),3):
  p=(0,a,b,c);v=sum(r[x^y]for x,y in itertools.combinations(p,2))
  if v<=1:P[v].append(p)
 def canon(p):return min(tuple(sorted(x^a for x in p))for a in p)
 E=set(map(canon,P[0]));Q=E|set(map(canon,P[1]));assert E
 E=list(E);Q=list(Q)
 lim=[[max(len({x^y for x in p for y in q})for p in A for q in B)for B in [E,Q]]for A in [E,Q]]
 results=[]
 for sep in range(4):
  e=[0,(1<<sep)-1];b=[4+e.count(y)for y in range(8)]
  # exact if cross slack <2 for nonextra, near otherwise.
  near=[int(sum((x^y).bit_count()==1 for x in e)>=2)for y in range(8)]
  vals=[]
  for d in range(1,8):
   n=13 if d.bit_count()==1 else 1 if d.bit_count()==2 else 0
   for y in range(8):
    z=y^d
    if y>z:continue
    n+=b[y]*b[z]if b[y]>4 or b[z]>4 else lim[near[y]][near[z]]
   vals.append(n)
  results.append(min(vals))
 return len(E),len(Q),lim,results
h=collections.Counter();t=time.time();out=[]
for i,T in R:
 a,b,l,v=test(T);h[sum(x>=64 for x in v)]+=1;out.append([i,T,a,b,l,v]);print(i,a,b,l,v,'sec',round(time.time()-t,2),flush=True)
print(h,flush=True);json.dump(out,open('a50-rank9-zero3-cross.json','w'))

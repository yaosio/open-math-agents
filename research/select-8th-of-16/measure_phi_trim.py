from projection_bound import below,bits
import random,sys,time
rows=[]
for l in open(sys.argv[1]):
 a=l.split();_,n,k,v=map(int,a[:4]);p=tuple(map(int,a[4:4+n]));tag=a[4+n]
 if tag=='S':rows.append((p,k,v))
r=random.Random(42);r.shuffle(rows)
rows=rows[:int(sys.argv[2])]
total=retained=keys=0;t=time.time()
for p,k,v in rows:
 n=len(p);B=below(p);full=(1<<n)-1;lower=[];upper=[];key=False
 for L in range(full+1):
  if L.bit_count()not in(k-1,k)or any(B[i]&~L for i in bits(L)):continue
  if L.bit_count()==k:upper.append(L);continue
  lower.append(L);mins=[i for i in bits(full^L)if not B[i]&~L]
  for e in mins:
   A=L|1<<e
   if len(mins)-1+sum(not(p[i]&A)for i in bits(A))-1>=v:key=True;break
  if key:break
 if key:keys+=1;continue
 weights=[]
 for L in lower:
  b=sum(not(B[i]&~L)for i in bits(full^L))-1;weights.append(2**b-b-1)
 for A in upper:
  a=sum(not(p[i]&A)for i in bits(A))-1;weights.append(2**a)
 s=0;c=0
 for w in sorted(weights,reverse=True):
  s+=w;c+=1
  if s>2**(v-1):break
 assert s>2**(v-1)
 total+=len(weights);retained+=c
print('sample',len(rows),'key witness',keys,'phi full terms',total,'retained',retained,'saving',round(100*(1-retained/total),2),'sec',round(time.time()-t,2))

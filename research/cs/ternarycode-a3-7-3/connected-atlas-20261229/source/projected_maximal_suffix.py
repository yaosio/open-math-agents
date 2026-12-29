"""Find only maximal feasible suffix-distance vectors: all weaker vectors are redundant."""
import itertools,time,json,sys
k=int(sys.argv[1]);E=list(itertools.combinations(range(k),2));m=len(E)
part=sorted({sum(1<<j for j,(a,b) in enumerate(E) if p[a]!=p[b]) for p in itertools.product(range(3),repeat=k)})
S=sorted({(a|b,a&b) for i,a in enumerate(part) for b in part[i:]});n=len(S);t=time.monotonic()
# Build bitsets in byte arrays rather than repeated huge additions.
B1=[];B2=[]
for i in range(m):
 a=bytearray((n+7)//8);b=bytearray((n+7)//8)
 for j,(x,y) in enumerate(S):
  if x>>i&1:a[j//8]|=1<<(j%8)
  if y>>i&1:b[j//8]|=1<<(j%8)
 B1.append(int.from_bytes(a,'little'));B2.append(int.from_bytes(b,'little'))
ALL=(1<<n)-1;out=[]
for i,(a,b) in enumerate(S):
 q=ALL
 while a:
  v=a&-a;a-=v;j=v.bit_length()-1;q&=B2[j] if b&v else B1[j]
  if q==1<<i:break
 if q==1<<i:out.append(S[i])
print(k,'all',n,'maximal',len(out),'seconds',time.monotonic()-t,flush=True)
json.dump(out,open(f'/tmp/a373-suffix{k}-maximal.json','w'))

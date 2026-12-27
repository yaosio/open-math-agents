import a50_mod3_seed_structured_flats as M,json,collections
A=json.load(open('a50-order3-seven-holes.json'));B=M.bb;mp=M.span(B);inv={v:i for i,v in enumerate(mp)};pop=[0]*16
for a in A:pop[inv[a]>>6]+=1
w=[sum(n*(1-2*M.parity(u&i))for i,n in enumerate(pop))for u in range(16)]
z=[i for i,x in enumerate(w)if x%3 and i];assert len(z)==5
rows=[]
for k in range(1<<len(z)):
 w3=[0]*16;w3[0]=2
 for j,u in enumerate(z):w3[u]=1+(k>>j&1)
 rows.append([sum(n*(1-2*M.parity(u&i))for u,n in enumerate(w3))%3 for i in range(16)])
m=[0]*1024
for i,a in enumerate(A):
 for b in A[:i]:m[a^b]+=1
need=[0]*16
for d in range(1,1024):
 q=inv[d]>>6
 if q:need[q]+=1+(m[d]-1)%3
print(*need);S=set(map(tuple,rows))
while S:
 r=min(S);o={tuple(r[i^x]for i in range(16))for x in range(16)};assert o<=S;S-=o;print(*r)

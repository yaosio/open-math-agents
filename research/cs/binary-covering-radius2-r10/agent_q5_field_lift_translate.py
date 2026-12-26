import json,itertools,collections
P=json.load(open('q5-18profiles.json'))
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&32:a^=37
 return r
def power(x,k):
 y=1
 for i in range(k):y=mul(y,x)
 return y
M=[[mul(a,b)for b in range(32)]for a in range(32)]
pw=[[power(x,k)for x in range(32)]for k in range(31)]
U=sorted({tuple(sorted((a,b,a^b)))for a,b in itertools.combinations(range(1,32),2)})
assert len(U)==155
survive=[]
for r,p in enumerate(P):
 S=p['support'];L=set(p['low']);Q={i:3-(i in L)for i in S}
 pairs={g:[(i,j)for i,j in itertools.combinations(S,2)if i^j==g]for g in range(1,32)}
 tight={g for g,ps in pairs.items()if sum(Q[i]*Q[j]for i,j in ps)==33}
 high=[(i,j)for g in tight for i,j in pairs[g]if i not in L and j not in L];cross=[(i,j)if i in L else(j,i)for g in tight for i,j in pairs[g]if (i in L)!=(j in L)]
 ct=0
 for shift in sorted(set(range(32))-set(S)):
  for k in range(1,31):
   for V in U:
    dirs={x:frozenset(M[pw[k][x^shift]][a]for a in V)for x in S}
    if any(dirs[i]&dirs[j]for i,j in high):continue
    opts={i:sorted(dirs[i]-set.union(set(),*(set(dirs[j])for a,j in cross if a==i)))for i in L}
    if any(not x for x in opts.values()):continue
    survive.append({'profile':r,'shift':shift,'k':k,'dir':V,'options':opts});ct+=1
 print(r,'survive',ct)
json.dump(survive,open('q5-field-translate-survivors.json','w'),indent=2)

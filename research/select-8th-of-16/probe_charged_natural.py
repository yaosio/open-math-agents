"""Check whether the already verified natural topological order
suffices for charged-group coverage in the exact certificate."""
import collections,time,json,gzip
from projection_bound import bits,below
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
counts=collections.Counter();good=[];t=time.monotonic();prior={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;P=tuple(r['P']);k=r['k'];n=len(P);rule=r['rule'];prior[sid,i]=(P,k)
 if rule[0]!='grouped' or not any(g[2]for g in rule[1]):continue
 allmask=(1<<n)-1;B=below(P);classes=[(P[a],B[a])for a in range(n)]
 need={tuple(sorted((classes[a],classes[b])))for a in range(n)for b in range(a+1,n)if not((P[a]|B[a])>>b&1)}
 got=set();retOnly=set()
 for D,U,c,rev,f,rr,ps in rule[1]:
  S=allmask^(D|U);X=sum(1<<a for a in bits(D)if not P[a]&~U);Y=sum(1<<a for a in bits(U)if not B[a]&~D)
  assert X.bit_count()+Y.bit_count()==c
  T=prior[tuple(rr[1:])][0]if rr[0]=='node'else tuple(rr[2]);Tb=below(T)
  em={a:j for j,a in enumerate(bits(S))}
  for a in range(n):
   for b in range(a+1,n):
    if (P[a]|B[a])>>b&1:continue
    a1,b1=sorted((a,b),key=lambda x: ((0 if D>>x&1 else 2 if U>>x&1 else 1),x))
    cl=tuple(sorted((classes[a],classes[b])))
    if S>>a&1 and S>>b&1:
     u,v=f[em[a]],f[em[b]]
     if (T[u]|Tb[u])>>v&1:got.add(cl);retOnly.add(cl)
    else:
     if not c:got.add(cl);retOnly.add(cl)
     elif not(X>>a1&1 and not U>>b1&1)and not(Y>>b1&1 and not D>>a1&1):got.add(cl)
 counts['mixed']+=1;counts['groups']+=len(rule[1]);counts['natural_pass']+=need<=got;counts['ret_only_pass']+=need<=retOnly
 if need<=got:good.append([sid,i]);counts['natural_groups']+=len(rule[1])
 if counts['mixed']%1000==0:print(counts,round(time.monotonic()-t,1),flush=True)
print(counts,round(time.monotonic()-t,1),flush=True)
json.dump(good,open('charged-natural-keys.json','w'),separators=(',',':'))

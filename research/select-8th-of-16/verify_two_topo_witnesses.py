"""Check two explicit linear-order leaf counterexamples for every
nonterminal grouped state in a proof graph. Uses no numerical oracle."""
import sys,json,gzip,collections,time
from projection_bound import below,bits
s=open('verify_unconditional_root.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
cnt=collections.Counter();t=time.monotonic()
for mode,obj in stream_items(sys.argv[1]):
 if mode!='node':continue
 _,_,R=obj
 if R['rule'][0]!='grouped':continue
 P=tuple(R['P']);B=below(P);n=len(P);k=R['k'];order=sorted(range(n),key=lambda x:(B[x].bit_count(),x));pivot=order[k-1]
 if B[pivot].bit_count()!=k-1:
  cat=lambda x:0 if B[pivot]>>x&1 else (1 if x==pivot else 2)
  cnt['earlier']+=1
 else:
  assert n-1-P[pivot].bit_count()!=k-1
  cat=lambda x:2 if P[pivot]>>x&1 else (1 if x==pivot else 0)
  cnt['later']+=1
 order2=sorted(range(n),key=lambda x:(cat(x),B[x].bit_count(),x))
 assert order2[k-1]!=pivot
 for order0 in (order,order2):
  assert sorted(order0)==list(range(n))
  z=[order0.index(x)for x in range(n)]
  assert all(z[x]<z[y]for x,row in enumerate(P)for y in bits(row))
 cnt['parents']+=1
 if cnt['parents']%20000==0:print(cnt,'sec',round(time.monotonic()-t,2),flush=True)
print('VERIFIED leaf counterexamples',cnt,'sec',round(time.monotonic()-t,2),flush=True)

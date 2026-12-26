from near_symbolic_bases import *
from nohead_symbolic import *
def sources(S):
 d=len(S[0][2]);b=S[0][0];T0=tuple(x for x,l,P in S[1:])
 for I in(-1,0):
  L={a%5:a for a in range(I,I+4)}
  if any(a not in L for a in T0):continue
  T=[(L[x],l,P)for x,l,P in S[1:]]
  A=1-sum((x-1)*l for x,l,P in T)
  if not I<=A<=I+3 or A%5==b:continue
  if any(sum((x-1)*P[j]for x,l,P in T)for j in range(d)):continue
  W=(A,)+tuple(x for x,l,P in T)
  if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
  if free(tuple(x%5 for x in W)):continue
  yield canonseg([(A%5,1,(0,)*d)]+list(S[1:]))
def main():
 Q0=json.load(open('collision-symbolic-bases.json'));H={canonseg([(a,l,tuple(P))for a,l,P in S])for pair in Q0 for S in pair}
 Q=set()
 for S in H:
  W=list(sources(S));assert W,S;Q.update(W)
 print('collision forced source families',len(Q),'pump dims',Counter(len(s[0][2])for s in Q),'max base',max(sum(l for a,l,P in s)for s in Q),flush=True)
 json.dump(sorted(Q),open('collision-source-symbolic-bases.json','w'),separators=(',',':'))
 P=json.load(open(prev/'rare_collision_patterns.json'))
 from verify_sorted_symbolic import expansions
 for n in(8,12,20,30):
  old={key(f)for p in P for h,g,F,G in make(p,n,oriented=True)for f in(F,G)};new={key(w)for s in Q for w in expansions(s,n)}
  assert old<=new,(n,len(old),len(new),len(old-new))
  print(n,len(old),len(new),'all explicit collision sources covered',flush=True)
if __name__=='__main__':main()

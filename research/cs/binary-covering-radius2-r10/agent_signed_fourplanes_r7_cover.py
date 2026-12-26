from agent_signed_fourplanes_r8_cover import readcases,cover,dif
from itertools import combinations
from collections import Counter
import time
def can(T):return min(tuple(sorted(x^a for x in T))for a in T)
def sumset(A,B):return sum(1<<x for x in {a^b for a in A for b in B})
N=128;MASK=(1<<N)-1
def shift(M,d):
    return sum(1<<(x^d)for x in range(N)if M>>x&1)
def case(B,F,C,cap=1000000):
    DB=dif(B);rootS=[]
    def rootvisit(T):rootS.append(T);return False
    s,n,r=cover(B,F,C,N,rootvisit,cap)
    if s is None:return None,n,r,0,0,0
    if not rootS:return False,n,r,0,0,0
    C1=[x for x in range(1,N)if not(DB>>x&1)]
    tileS=set()
    def tc(T):
        tileS.add(can(T));return False
    s2,n2,r2=cover(B,[0],C1,N,tc,cap)
    if s2 is None:return None,n,r,n2,r2,0
    tileS=sorted(tileS)
    D=[dif(t)for t in tileS]
    rootS=[t for t in rootS if (DB|dif(t)).bit_count()>=127-3*28]
    # Ordinary pair sum must have ≥56 points, so no duplicated normalized shape,
    # and any remaining valid triple is a triangle.
    m=len(tileS);adj=[set()for _ in tileS];S={}
    for i,j in combinations(range(m),2):
        ss=sumset(tileS[i],tileS[j])
        if ss.bit_count()>=56:
            adj[i].add(j);adj[j].add(i);S[i,j]=ss
    tested=0
    for root in rootS:
        dr=DB|dif(root);sr=[sumset(root,t)for t in tileS];good={i for i,s in enumerate(sr)if s.bit_count()>=64}
        for i in good:
            for j in adj[i]&good:
                if j<=i:continue
                for k in adj[i]&adj[j]&good:
                    if k<=j:continue
                    if dr|D[i]|D[j]|D[k] != MASK^1:continue
                    tested+=1
                    # relative translation is same in all three opposite-pair sums:
                    # d=s1+s2+s3. Enumerate d and require all three shifts covered.
                    for d in range(N):
                        if sr[i]|shift(S[j,k],d)!=MASK:continue
                        if sr[j]|shift(S[i,k],d)!=MASK:continue
                        if sr[k]|shift(S[i,j],d)!=MASK:continue
                        print('SOLUTION',B,root,tileS[i],tileS[j],tileS[k],d,flush=True)
                        return True,n,r,n2,r2,tested
    return False,n,r,n2,r2,tested
if __name__=='__main__':
    start=time.time();h=Counter();total=[0]*5
    for i,(B,F,C) in enumerate(readcases('radius2/agent-signed-fourplanes-r7.txt')):
        s,*n=case(B,F,C);h[str(s)]+=1
        for j,x in enumerate(n):total[j]+=x
        print(i,s,n,'total',total,'secs',round(time.time()-start,3),flush=True)
        if s:break
    print(h,flush=True)

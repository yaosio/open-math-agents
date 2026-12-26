"""Two standard rotating pairs for odd K, actual/collision pilot."""
from itertools import product
from collections import defaultdict,Counter
def key(w,k):
 d=((w[-1]-w[0]-1)%k,)+tuple((x-y)%k for x,y in zip(w,w[1:]))
 return min(d[j:]+d[:j]for j in range(len(d)))
def free(w,k):
 S=set(w);F={};L={}
 for i,a in enumerate(w):F.setdefault(a,i);L[a]=i
 return all(x in S or ((x-1)%k in S and (x+1)%k in S and F[(x-1)%k]<L[(x+1)%k])for x in range(k))
def family(k,T):
 a=k-5;A=a+2;C=a+3;D=a+4;d=a-1
 i=T.index(1);T1=T[:i]+(0,)+T[i+1:]
 j=T1.index(d);T2=T1[:j]+(A,)+T1[j+1:]
 W={
 'X':(a,0)+T,'Y':(A,0)+T,'W':(a+1,0)+T,
 'P':(D,)+T+(A,),'Q':(1,)+T+(A,),
 'R':(a+1,1)+T1,'V':(a+1,C)+T1,'U':(a+1,C)+T2}
 assert all(free(W[s],k)for s in ('V','U')) and all(not free(W[s],k)for s in ('X','Y','W','P','Q','R'))
 return W
def test(k,n):
 a=k-5;d=a-1;D={};cnt=0;bad=[]
 for T in product(range(1,a+1),repeat=n-2):
  if set(T)!=set(range(1,a+1)) or T.count(1)<2 or T.count(d)<2+(d==1):continue
  S=family(k,T);cnt+=1
  H={s:key(w,k)for s,w in S.items()}
  if len(set(H.values()))!=len(H):bad.append(('within',T,H));break
  for s,h in H.items():
   if h in D:
    t,U=D[h]
    if s in ('V','U')and s==t:continue
    bad.append(('cross',s,T,t,U));break
   D[h]=(s,T)
  if bad:break
 print(k,n,'tails',cnt,'orbits',len(D),'bad',bad[:1],flush=True)
 return not bad
if __name__=='__main__':
 for k in (7,9,11):
  for n in range(k-1,k+4):
   if not test(k,n):break

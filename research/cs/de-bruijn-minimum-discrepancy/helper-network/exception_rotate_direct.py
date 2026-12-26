from exception_symbolic_direct import *
def rotated_route(S):
 w,P=expand_base(S);d=len(P[0]);N=len(w);NN=tuple(sum(B[j]for B in P)for j in range(d));pref=(0,)*d
 for i,x in enumerate(w):
  if i:pref=tuple(a+b for a,b in zip(pref,P[i-1]))
  if any(P[i]):continue # head edit must not touch a pump carrier
  vv=w[i:]+tuple((a+1)%5 for a in w[:i]);Q=P[i:]+P[:i]
  for q in range(5):
   if (i+q*N)%5 or any((r+q*n)%5 for r,n in zip(pref,NN)):continue
   v=tuple((a+q)%5 for a in vv)
   for b in (3,4):
    if b==v[0]:continue
    h=(b,)+v[1:];H=tuple((a,1,p)for a,p in zip(h,Q))
    if b==3 and good(h):return H,'coherent rotated'
    if rich_forall(h,Q)and source_forall(h,Q)and audit(H)[0]:return H,'private rotated'
 return None
def main():
 for name in('nohead','collision-source'):
  S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))];C=Counter();A=[]
  for s in S:
   r=route(s) or rotated_route(s);C[r[1]if r else 'unresolved']+=1
   if r:A.append((s,r[0]))
  print(name,C,flush=True)
  json.dump(A,open(name+'-exception-rotated.json','w'),separators=(',',':'))
if __name__=='__main__':main()

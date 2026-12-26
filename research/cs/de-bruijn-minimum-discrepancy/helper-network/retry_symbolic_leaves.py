from symbolic_partition_attach import *
def main():
 Q=set()
 for name in ('sorted','near'):
  Q.update(tuple((a,l,tuple(P))for a,l,P in s)for s,z in json.load(open(name+'-symbolic-partition-unresolved.json'))if s[0][2])
 st=time.monotonic();C=Counter();ok=[];no=[]
 for j,s in enumerate(sorted(Q)):
  A,B,D=partition(s,20,6);ok.extend(A);no.extend(B);C.update(D)
  if j%20==0:print(j,len(Q),C,'sec',round(time.monotonic()-st,3),flush=True)
 print('retry',len(Q),'families',C,'sec',round(time.monotonic()-st,3),flush=True)
 json.dump(ok,open('symbolic-retry-attached.json','w'),separators=(',',':'));json.dump(no,open('symbolic-retry-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':main()

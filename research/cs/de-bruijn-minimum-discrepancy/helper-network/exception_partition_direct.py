from exception_symbolic_direct import *
def part(S,depth=4):
 W=[(S,0)];ok=[];no=[]
 while W:
  s,d=W.pop();r=route(s)
  if r is not None:ok.append((s,r[0]));continue
  k=len(s[0][2])
  if not k or d>=depth:no.append(s);continue
  w,P=expand_base(s);deficit=[max(0,2-w[1:].count(a))for a in(0,1,2)]
  j=max(range(k),key=lambda i:(sum(min(deficit[a],sum(p[i]for x,p in zip(w,P)if x==a))for a in range(3)),sum(p[i]for p in P)))
  Z=canonseg([(a,l,B[:j]+B[j+1:])for a,l,B in s]);T=canonseg([(a,l+B[j],B)for a,l,B in s])
  W.extend([(Z,d+1),(T,d+1)])
 return ok,no
def main():
 for name in('nohead','collision-source'):
  S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))];A=[];B=[];whole=0
  for s in S:
   ok,no=part(s);A.extend(ok);B.extend(no);whole+=not no
  print(name,len(S),'fully attached',whole,'proof leaves',len(A),'remaining leaves',len(B),'infinite',sum(bool(s[0][2])for s in B),flush=True)
  json.dump(A,open(name+'-exception-partition-attached.json','w'),separators=(',',':'));json.dump(B,open(name+'-exception-partition-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':main()

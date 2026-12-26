"""One-edit all-parameter exceptional source certificates.
Only accept structural hub or a universally normalized compatible
private rich helper. The search reports unresolved, not false."""
from symbolic_attach_sorted import *
from weak_hub_test import good
from near_symbolic_bases import canonseg
def route(S):
 a,l,P=S[0];d=len(P);Z=(0,)*d
 if l==1 and any(P):return None
 for b in (3,4):
  if b==a:continue
  H=canonseg([(b,1,Z),(a,l-1,P)]+list(S[1:]))
  w,Q=expand_base(H)
  if b==3 and good(w):return H,'coherent hub'
  if rich_forall(w,Q)and source_forall(w,Q)and audit(H)[0]:return H,'private hub'
 return None
def main():
 C=Counter();D=Counter();Q=set()
 for name in ('nohead','collision-source'):
  S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))]
  for s in S:
   r=route(s)
   if r is not None:Q.add((s,r[0]))
   C[name,r[1]if r else 'unresolved']+=1
   if r is None:D[name,len(s[0][2])]+=1
 print(C,'unresolved dimension',D,'certified pairs',len(Q),flush=True)
 json.dump(sorted(Q),open('exception-symbolic-direct.json','w'),separators=(',',':'))
if __name__=='__main__':main()

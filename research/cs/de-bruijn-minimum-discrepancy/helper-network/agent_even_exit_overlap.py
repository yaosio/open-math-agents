from marker_language_overlap import *
from time import monotonic
def make(k,beta,head,end):
 A=Language(k,beta,'V');A.kind=f'E{head},{end}';A.move[0]={head:(1,0)}
 last=len(A.move)-2
 e=k-3
 if e in A.move[last]:del A.move[last][e]
 A.move[last][end]=(last+1,0)
 return A
def test(k,head,end):
 beta=k//2-2;names=('X','Y','W00','W01','W10','W11','V')
 A=[Language(k,beta,z)for z in names]+[make(k,beta,head,end)];bad=[]
 for i,j in product(range(len(A)),repeat=2):
  if i<6 and j<6:continue
  a,b=A[i],A[j];P=[Product(a,b,q)for q in range(k)]
  for q in range(k):
   for cut in (False,True):
    if not cut and q==0 and i==j:continue
    if collide(a,b,q,cut,P[q],P[(q+1)%k]):bad.append((a.kind,b.kind,q,cut))
 return bad
for k in(6,8,10,12,14,16,20,30):
 a=k-5;A=a+2;C=a+3;D=a+4
 bad=test(k,C,A)
 print(k,'direct exit E(C,A)',bad,flush=True)

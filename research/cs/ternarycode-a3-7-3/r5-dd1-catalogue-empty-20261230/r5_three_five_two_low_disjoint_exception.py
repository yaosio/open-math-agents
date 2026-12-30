"""Independent exact exclusion of the sole DD1 leaf with three disjoint marked residual pairs."""
import pathlib,sys,itertools,json
from collections import Counter,defaultdict
_src=pathlib.Path('r5_four_five_one_low_lift.py').read_text()
exec(compile(_src.split('seen=set()')[0],'r5_four_five_one_low_lift.py','exec'))
exec(compile(_src[_src.index('def canoncol'):_src.index('hist=Counter();sur=')],'r5_signature_helpers','exec'))
maps=[[sum(1<<p[i] for i in range(3) if m>>i&1) for m in range(8)] for p in itertools.permutations(range(3))]
owners=set()
for A in itertools.combinations_with_replacement(range(1,7),6):
 if sorted(m.bit_count() for m in A)!=[1,1,1,2,2,2]:continue
 if any(sum(m>>h&1 for m in A)!=3 for h in range(3)):continue
 owners.add(min(tuple(sorted(p[m] for m in A)) for p in maps))
print('owner shapes',sorted(owners))
total=pairbad=cliquebad=0;sur=[]
for M in sorted(owners):
 H=[{i:0 for i,m in enumerate(M) if m>>h&1} for h in range(3)]
 for a in range(6):
  if M[a].bit_count()!=1:continue
  T=set(H[M[a].bit_length()-1]);outside=sorted(set(range(7))-T);assert len(outside)==4
  for b in outside[1:]:
   P={outside[0],b};Q=set(outside)-P;assert len(Q)==2
   L1={a:0};L2={a:0}
   extra=[i for i in outside if i!=6]
   for labels in itertools.product((0,1),repeat=len(extra)):
    lab=dict(zip(extra,labels));lab[6]=0
    L1={a:0,**{str(i):lab[i] for i in P}};L1={int(i):v for i,v in L1.items()}
    L2={a:0,**{str(i):lab[i] for i in Q}};L2={int(i):v for i,v in L2.items()}
    rows=H+[L1,L2]
    leaves=[i for i,m in enumerate(M) if m.bit_count()==1]
    d=[sum(L.get(i)==0 for L in (L1,L2)) for i in leaves]
    assert d.count(2)==1
    if d.count(0)>2 or d.count(1)>1 or (d.count(0)==2 and d.count(1)>0):continue
    K=[];KIND={};OWN={}
    for i,m in enumerate(M):
     hs=[h for h in range(3) if m>>h&1];ls=[h for h in (3,4) if rows[h].get(i)==0]
     if len(hs)==1 and not ls:k=1
     elif len(hs)==2 and not ls:k=2
     elif len(hs)==1 and len(ls)==1:k=3
     else:continue
     K.append(i);KIND[i]=k;OWN[i]=hs+ls
    total+=1;C={}
    for i,j in itertools.combinations(K,2):
     ki,kj=KIND[i],KIND[j];X=[rows[h] for h in OWN[i]];Y=[rows[h] for h in OWN[j]]
     if ki==2 and kj==3:V={(b,a) for a,b in E[kj,ki,sig(Y,X,j,i,kj,ki)]}
     else:V=E[ki,kj,sig(X,Y,i,j,ki,kj)]
     if not V:break
     C[i,j]=V;C[j,i]={(b,a) for a,b in V}
    else:
     if csp(K,C):sur.append((M,a,L1,L2))
     else:cliquebad+=1
     continue
    pairbad+=1
print('cases',total,'pair failures',pairbad,'type failures',cliquebad,'survivors',len(sur))
assert not sur

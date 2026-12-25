"""Nonoverlapping exact graph count for conditional-DAG theorem plus
bridge-block incidence exclusions and disconnected task decomposition.
Counts acyclic conditional subgraphs within each weak literal bin via
source-set inclusion-exclusion with internal complete/half pairs/singles.
"""
from functools import lru_cache
from math import comb,factorial,prod
from collections import Counter
from complement_incidence_topologies import connected_topologies,bins,total,connected,count,bound
# Do not import conditional_acyclic_count main (it runs controls).
@lru_cache(None)
def dag_total(p,q):
 @lru_cache(None)
 def F(a,b,z):
  c=p-a-b;w=q-z
  if not b and not c and not w:return 1
  half=3**a*2**(b+z-1)+1 if b else 0
  whole=3**a*2**(b+z)+1
  ans=0
  for i in range(b+1):
   for j in range(c+1):
    for k in range(c-j+1):
     for l in range(w+1):
      m=i+2*j+k+l
      if not m:continue
      ways=comb(b,i)*comb(c,j)*comb(c-j,k)*2**k*comb(w,l)
      ans+=(-1)**(m+1)*ways*half**i*whole**(2*j+k+l)*F(a+i+j,b-i+k,z+l)
  return ans
 return F(0,0,0)
def shape(B):
 c=Counter(e//2 for e in B);return sum(v==2 for v in c.values()),sum(v==1 for v in c.values())
@lru_cache(None)
def dag_conn(p,q):
 d=2*p+q
 if d<=1:return dag_total(p,q)
 # all subsets of a distinguished literal, group by resulting pair types.
 B=tuple(range(2*p))+tuple(2*i for i in range(p,p+q));ans=dag_total(p,q)
 h=Counter()
 for m in range(1,(1<<d)-1,2):
  A=tuple(B[i]for i in range(d)if m>>i&1);C=tuple(B[i]for i in range(d)if not(m>>i&1));h[shape(A),shape(C)]+=1
 for (a,b),m in h.items():ans-=m*dag_conn(*a)*dag_total(*b)
 return ans
def dag_count(E,aut):
 V=bins(E);m=len(E);div=aut*prod(factorial(k)for k in Counter(E).values())*2**sum(u==v for u,v in E)
 z=factorial(m)*2**m;assert z%div==0
 return z//div*prod(dag_conn(*shape(B))for B in V)

def refined_bound(E):
 m=len(E);n=max(max(x)for x in E)+1
 if m-n+1<=2:return 50
 def reach(s,excluded):
  R={s}
  while True:
   B=R|{v for i,(u,v)in enumerate(E)if i not in excluded and u in R}|{u for i,(u,v)in enumerate(E)if i not in excluded and v in R}
   if B==R:return R
   R=B
 bridges={i for i,(u,v)in enumerate(E)if u!=v and v not in reach(u,{i})}
 M=[0,1,3,7,15,29,39,127];ring=[0,1,3,5,7,9,11,50];rank2=[0,0,3,7,13,17,22,50]
 ans=2*len(bridges);U=set(range(n))
 while U:
  C=reach(min(U),bridges);U-=C
  edges=[(u,v)for i,(u,v)in enumerate(E)if i not in bridges and u in C and v in C];k=sum(int(u in C)+int(v in C)for i,(u,v)in enumerate(E)if i in bridges);r=len(edges);rank=r-len(C)+1
  ans+=(k+1)*(ring[r]if rank==1 else rank2[r]if rank==2 else M[r])
 return ans
if __name__=='__main__':
 total_all=[1]+[(3**(n-1)+1)**(2*n)for n in range(1,8)]
 total_dag=[dag_total(n,0)for n in range(8)]
 C=[0];D=[0]
 for n in range(1,8):
  C.append(total_all[n]-sum(comb(n-1,k-1)*C[k]*total_all[n-k]for k in range(1,n)))
  D.append(total_dag[n]-sum(comb(n-1,k-1)*D[k]*total_dag[n-k]for k in range(1,n)))
  A=connected_topologies(n);assert C[n]==sum(count(E,a)for E,a in A.items())
  assert D[n]==sum(dag_count(E,a)for E,a in A.items())
  print(n,'connected',C[n],'conditional DAG connected',D[n],flush=True)
 A=connected_topologies(7);excluded=[(E,a)for E,a in A.items()if refined_bound(E)<51]
 all_inc=sum(count(E,a)for E,a in excluded);dag_inc=sum(dag_count(E,a)for E,a in excluded)
 disconnected=total_all[7]-C[7];disconnected_dag=total_dag[7]-D[7]
 union=total_dag[7]+all_inc-dag_inc+disconnected-disconnected_dag
 print('Refined excluded topology shapes',len(excluded),'of',len(A),'rank<=2 connected mass',sum(count(E,a)for E,a in A.items()if len(E)-len(set(x for e in E for x in e))+1<=2));print('DAG all',total_dag[7],'incidence excluded',all_inc,'overlap DAG',dag_inc,'disconnected all',disconnected,'disconnected DAG',disconnected_dag,'exact disjoint union excluded',union,'fraction',float(union/total_all[7]))

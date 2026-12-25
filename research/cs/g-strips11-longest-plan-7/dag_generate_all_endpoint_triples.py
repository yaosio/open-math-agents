"""Recreate full order/terminal/start cases for independent DAG proof."""
import sys
with open(sys.argv[2],'w')as f:
 for i,l in enumerate(open(sys.argv[1])):
  a=list(map(int,l.split()));v=[0]*14;k=0
  for j in range(14):
   if j<a[j]:v[j]=2*k;v[a[j]]=2*k+1;k+=1
  for z in a[15:]:
   goal=sum(1<<(v[j]//2)for j in range(14)if z>>j&1 and v[j]&1)
   for s in range(0,128,2):
    if (s^goal).bit_count()%2:print(i,z,s,file=f)

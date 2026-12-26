from random import Random
from agent_k6_trailing_verify import free,orbit,star,safe,key
def route(T,m,n):
 assert n>=120 and m<120 and T.count(1)>=2
 i=T.index(1);T1=T[:i]+(4,)+T[i+1:]
 H=(2,)+(0,)*n+(5,)+T1+(0,)+(2,)*m;r=sum(H)%6;j=3*r+2;w=list(H);out=[H]
 def edit(i,a):
  assert w[i]!=a;w[i]=a;out.append(tuple(w))
 edit(1,5)
 for p in range(2,2+j):edit(p,3)
 edit(n,4)
 for p in range(2+j,n):
  if (p-(2+j))%2:edit(p,1)
 for p in range(len(w)-m,len(w)):edit(p,(p-(len(w)-m))%2)
 edit(1,0)
 assert (w.count(3),w.count(4),w.count(5))==(j,2,1) and w.count(2)==1
 assert min(w.count(0),w.count(1))>=25
 assert all(w[:i].count(0)>=4 for i,a in enumerate(w)if a in(4,5))
 return r,out
if __name__=='__main__':
 R=Random(18);palette={};num=0
 for t in range(12):
  n=120+R.randrange(12);m=R.randrange(10);T=(1,1) if t%3==0 else tuple(R.randrange(2)for _ in range(16))+(1,1)
  r,Q=route(T,m,n)
  for w in Q:
   z=star(6,1,(sum(w)-r)%6);assert free(w)
   assert len(orbit(w,6))==6*len(w)
   assert all(safe(v,z,6)for v in orbit(w,6))
   q=key(w);assert q not in palette or palette[q]==z;palette[q]=z
  for w,v in zip(Q,Q[1:]):
   i,= [i for i,(a,b)in enumerate(zip(w,v))if a!=b]
   z=star(6,1,(sum(w)-r)%6);z1=star(6,1,(sum(v)-r)%6)
   w=orbit(w,6)[i];v=orbit(v,6)[i];assert w[1:]==v[1:]
   found=False
   for q in range(6):
    a=(w[0]+q+1)%6;b=(v[0]+q+1)%6;u=list(z);u[a]+=1;u[b]-=1
    if tuple(u)==z1:found=True;break
   assert found;num+=1
 print('routes',12,'edges',num,'unique orbit palettes',len(palette),'verified')

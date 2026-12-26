"""Direct independent phase-and-palette replay of internal zero and
arbitrary abundant binary-tail routes."""
from random import Random
from agent_k6_trailing_verify import free,orbit,star,safe,key
def route(n,m,p,q,B):
 H=(2,)+(0,)*n+(5,)+(0,)*p+(4,)+(0,)*q+(1,)+tuple(B)+(0,)+(2,)*m
 r=sum(H)%6;j=3*r+2;w=list(H);out=[H]
 i5=n+1;i4=n+2+p;end=len(H)-m
 def edit(i,a):
  if w[i]!=a:w[i]=a;out.append(tuple(w))
 def tail():
  for x in range(end,len(w)):edit(x,(x-end)%2)
 def richzero(start,length,move4):
  edit(start,5)
  for x in range(start+1,start+1+j):edit(x,3)
  edit(start+length-1,4)
  for x in range(start+j+1,start+length-1):edit(x,(x-start-j-1)%2)
  tail();g=start+j+1+10
  edit(g,5);edit(i5,0);edit(start,0)
  if move4:edit(g+2,4);edit(i4,0)
 if p>=120:richzero(n+2,p,False)
 elif q>=120:richzero(i4+1,q,True)
 else:
  b=0 if B.count(0)>=120 else 1
  assert B.count(b)>=120
  start=i4+q+2;D=[start+i for i,a in enumerate(B)if a==b]
  if b==0:
   edit(D[0],5)
   for x in D[1:j+1]:edit(x,3)
   edit(D[j+1],4);last=D[j+1];tmp5=D[0];orig5=i5;extra4=last
  else:
   edit(D[0],4);edit(i5,3)
   for x in D[1:j]:edit(x,3)
   edit(D[j],5);last=D[j];tmp5=None;orig5=last;extra4=D[0]
  for x in range(last+1,last+101):edit(x,(x-last-1)%2)
  tail();g=last+11
  edit(g,5);edit(orig5,0)
  if tmp5 is not None:edit(tmp5,0)
  edit(g+2,4);edit(i4,0);edit(g+4,4);edit(extra4,0)
 assert (w.count(3),w.count(4),w.count(5))==(j,2,1)and w.count(2)==1
 assert min(w.count(0),w.count(1))>=25
 assert all(w[:i].count(0)>=4 for i,a in enumerate(w)if a in(4,5))
 return r,out
if __name__=='__main__':
 R=Random(19);palette={};num=0;N=0
 for kind in range(4):
  for t in range(3):
   n,m,p,q=[R.randrange(8)for _ in range(4)];B=[R.randrange(2)for _ in range(8)]
   if kind==0:p=120+R.randrange(6)
   elif kind==1:q=120+R.randrange(6)
   else:B=[kind-2]*120+([3-kind]*20 if t else []);R.shuffle(B)
   r,Q=route(n,m,p,q,B);N+=1
   for w in Q:
    z=star(6,1,(sum(w)-r)%6);assert free(w)
    assert len(orbit(w,6))==6*len(w)
    assert all(safe(v,z,6)for v in orbit(w,6))
    q=key(w);assert q not in palette or palette[q]==z;palette[q]=z
   for w,v in zip(Q,Q[1:]):
    i,=[i for i,(a,b)in enumerate(zip(w,v))if a!=b]
    z=star(6,1,(sum(w)-r)%6);z1=star(6,1,(sum(v)-r)%6)
    w=orbit(w,6)[i];v=orbit(v,6)[i];assert w[1:]==v[1:];found=False
    for t in range(6):
     a=(w[0]+t+1)%6;b=(v[0]+t+1)%6;u=list(z);u[a]+=1;u[b]-=1
     if tuple(u)==z1:found=True;break
    assert found;num+=1
   print('branch',kind,'route',N,'PASS',flush=True)
 print('routes',N,'edges',num,'unique orbit palettes',len(palette),'verified')

from itertools import product
roots=[]
for W in range(-16,17,2):
 R=(W*W-246)//2
 if abs(R)>103 or W< -10 or (103+R)%2:continue
 F=((50+W)//2,(50-W)//2);M=((103+R)//2,(103-R)//2)
 if F[0]<20:continue
 roots.append((W,F,M))
print('root profiles',roots)
with open('a50-t10-rank8-joint-options.in','w')as out:
 print(len(roots),file=out)
 for W,F,M in roots:
  g=int(W%4==0);N=(F[0]-20,F[1]);print(g,*M,*N,file=out)
  for k in range(11):
   X=10-2*k
   for ga in [0,1]:
    S=set()
    for a,b in product(*(range(-m,m+1,2)for m in N)):
     w0=2*X+a+b;w1=2*X+a-b
     if abs(w0)>16 or abs(w1)>16 or w0%4!=(0 if ga else 2)or w1%4!=(0 if ga^g else 2):continue
     r=(w0*w0-2*X*X-46)//2;s=(w1*w1-2*X*X-46)//2
     if (r+s)%2 or (r-s)%2:continue
     u=(r+s)//2;v=(r-s)//2
     if any(abs(x)>m or (x-m)%2 for x,m in zip((u,v),M)):continue
     S.add((u,v,a,b))
    print(len(S),*(x for v in sorted(S)for x in v),file=out)

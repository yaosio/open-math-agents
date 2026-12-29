"""Diagnostic of square-block sign rows, not general existence.
Baseline dyadic chains 1+s_a x^a: row a odd geometric s_a, even rows
alternating. Each distinct k can be multiplied by theta4((s_k x^k)^m),
m>=1, which preserves its +/-1 coefficients. Greedy correct current
coefficient by +/-2 theta starts when unused rows allow it. All updates
integer exact; no search over long prefixes."""
import sys,math
N=int(sys.argv[1]) if len(sys.argv)>1 else 500
c=[1]+[0]*N;sg={};used={}
for a in range(1,N+1,2):
 for i in range(N,a-1,-1): c[i]+=c[i-a]
def orient(n):
 global c
 o=c[:]
 # (1-x^n)/(1+x^n)=1+2*sum_j>=1 (-1)^j x^(jn)
 for j in range(1,N//n+1):
  w=j*n
  for i in range(w,N+1):o[i]+=2*(-1)**j*c[i-w]
 c=o;sg[n]=-1
def flip(k,n):
 global c
 s=sg.get(k,1 if k%2 else -1);m=n//k;o=c[:]
 for j in range(1,math.isqrt(N//n)+1):
  w=n*j*j
  z=2*(-1)**j*s**(m*j*j)
  for i in range(w,N+1):o[i]+=z*c[i-w]
 c=o;used[k]=m
for n in range(1,N+1):
 if n%2 and c[n]>1: orient(n)
 while abs(c[n])>1:
  choices=[k for k in range(1,n+1) if n%k==0 and k not in used and (-sg.get(k,1 if k%2 else -1)**(n//k))*c[n]<0]
  if not choices:
   print("blocked",n,c[n],"flips",used,"negative orientations",list(sg));sys.exit()
  flip(max(choices),n)
print("flat through",N,"flips",used,"negative orientations",list(sg))

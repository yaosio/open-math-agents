from collections import Counter,defaultdict
def rotate(a):
 return a[1:]+((a[0]+1)%4,)
def canon(a):
 d=((a[-1]-a[0]-1)%4,)+tuple((x-y)%4 for x,y in zip(a,a[1:]))
 return min(d[i:]+d[:i] for i in range(len(d)))
def orbit(a):
 for _ in range(len(a)):
  for q in range(4):yield tuple((x+q)%4 for x in a)
  a=rotate(a)
def free(a):
 return not any(set(w)<={0,1} or set(w)<={1,2} or len(set(w))==1 for w in orbit(a))
def marker_color(a):
 # use right position of adjacent swap, preceding digit determines color
 for w in orbit(a):
  if w[-1]==0 and w.count(2)==1 and w.count(3)==0 and w.count(0)>=2 and w.count(1)>=2:
   j=w.index(2)
   if j>0:return 2-w[j-1]
 return None
def core(n):
 return {canon(tuple((s//4**(n-1-i))%4 for i in range(n)))for s in [0,4,8,12,3,16,19]}
def path(n,w):
 a=(1,)*w+(0,)*(n-w)
 def edit(a,j,v):return a[:j]+(v,)+a[j+1:]
 A=edit(a,0,2)
 B=edit(A,w+1,2)
 C=edit(B,w,1)
 D=edit(C,0,3)
 z=edit(D,w+1,1)
 return [(a,3),(A,2),(B,0),(C,3),(D,2),(z,3)]
if __name__=='__main__':
 for n in range(7,21):
  d={};bad=Counter()
  for w in range(3,n-3):
   p=path(n,w)
   for a,c in p[1:-1]:
    if not free(a):bad['forced']+=1;continue
    k=canon(a);r=marker_color(a)
    if k in core(n):bad['core']+=1
    if r is not None and r!=c:bad['marker']+=1
    if k in d and d[k]!=c:bad['collision']+=1
    d[k]=c
  print(n,bad,'spine states',len(d))

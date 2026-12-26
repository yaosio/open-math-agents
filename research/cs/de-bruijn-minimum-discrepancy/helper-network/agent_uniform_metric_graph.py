"""Construct all normalized integer metrics in coprime uniform-contact class.
v[0]=n, v[1]=0, v[-j]=v[j+1]; v[a]=d[1][a] is in [0,n].
"""
from collections import defaultdict
from itertools import product
import sys,time,json

def metric(v):
 k=len(v);H=[[sum(v[(a-l)%k]for l in range(j))for a in range(k)]for j in range(k)]
 return [[H[a][b]-H[a][a]for b in range(k)]for a in range(k)]

def catalogue(k,n=3):
 for w in product(range(n+1),repeat=(k-1)//2):
  v=[n,0]+list(w)+list(w[-2::-1]if k%2 else w[::-1]);assert len(v)==k
  d=metric(v)
  if any(not 0<=d[a][b]<=n or d[a][b]+d[b][a]!=n for a in range(k)for b in range(k)if a!=b):continue
  if any(d[a][c]>d[a][b]+d[b][c]for a in range(k)for b in range(k)for c in range(k)):continue
  yield v,d

def graph(v,d=None,n=3):
 k=len(v);d=metric(v)if d is None else d
 lo=[[max(-d[(a+j)%k][(b+j)%k]-d[j][(a+j)%k]+d[j][(b+j)%k]for j in range(k))for b in range(k)]for a in range(k)]
 hi=[[min(n-d[(a+j)%k][(b+j)%k]-d[j][(a+j)%k]+d[j][(b+j)%k]for j in range(k))for b in range(k)]for a in range(k)]
 O=(0,)*k;Q=[O];G={};seen={O};rev=defaultdict(set)
 for H in Q:
  E=[]
  for a in range(k):
   T=tuple(H[b]+int(a==b)-int(a==0)for b in range(k))
   if all(lo[a][b]<=T[a]-T[b]<=hi[a][b]for a in range(k)for b in range(k)):
    E.append((a,T));rev[T].add(H)
    if T not in seen:seen.add(T);Q.append(T)
  G[H]=E
 back={O};Q=[O]
 for H in Q:
  for T in rev[H]:
   if T not in back:back.add(T);Q.append(T)
 V=set();E=[];root=(O,0,0)
 for H in Q:
  for a,X in G[H]:
   if X not in back:continue
   for b,Y in G[X]:
    if Y not in back:continue
    for c,Z in G[Y]:
     if Z not in back:continue
     s=(H,a,b);t=(X,b,c);l=((b-a)%k)*k+(c-b)%k
     if not l and s!=root:continue
     V.update([s,t]);E.append((s,t,l))
 pairs=[]
 for s in V:
  H,a,b=s
  u=(tuple(H[(x+1)%k]-H[1]-v[(x+1)%k]for x in range(k)),(a-1)%k,(b-1)%k)
  if u in V:pairs.append((s,u))
 I={s:i for i,s in enumerate(sorted(V))}
 return len(Q),I,E,pairs

if __name__=='__main__':
 k=int(sys.argv[1]);t=time.monotonic();B=[]
 for v,d in catalogue(k):
  h,V,E,P=graph(v,d);labels=len({l for s,t,l in E});B.append([v,h,len(V),len(E),len(P),labels])
 print('k',k,'metrics',len(B),'all labels + contact',sum(z[-1]==k*k and z[-2]>0 for z in B),'seconds',time.monotonic()-t)
 for z in sorted(B,key=lambda z:(z[-1]!=k*k,z[-2]==0,-z[-2],z[-3]))[:15]:print(z)
 json.dump(B,open(f'agent-uniform-metric-catalogue-{k}.json','w'))

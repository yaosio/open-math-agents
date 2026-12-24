"""Exact target-only classification for odd prime pairs through 151,
exponents 1..48, plus one canonical hard target per pair.
Only target support is considered; failure is not nonattainment.
Bound: f(y)<=C_f+log2(y+1), g(x)<=C_g+log2(x+1)
by LTE. With M=max(x,y), B=max(a,b)+max(Cf,Cg)+2, a fixed
point satisfies M<=2B: for M>=2B+1>=7, log2(M+1)<=M/2,
contradicting M<=B-2+M/2. All possible target-only witnesses tested.
Uses Python standard library only."""
import csv,collections,math,json
from pathlib import Path
def primes(N):return [p for p in range(3,N+1,2) if all(p%d for d in range(2,math.isqrt(p)+1))]
def v(n,p):
 e=0
 while n and n%p==0:n//=p;e+=1
 return e
def gate(base,r):
 if base%r==1:return r,0
 d=1;x=base%r
 while x!=1:d+=1;x=x*base%r
 # d prime to r; exact lifting offset
 return d,v(base**d-1,r)
def credit(length,d,C,r):
 if length%d:return 0
 if C==0:return v(length,r)
 return C+v(length//d,r)
MAXP=151; E=48
counts=collections.Counter();classes=collections.defaultdict(collections.Counter);phase=collections.Counter();max_joint=0
rows=[]
for p in primes(MAXP):
 for q in primes(MAXP):
  if q<=p:continue
  d,C=gate(q,p);e,D=gate(p,q)
  pairs={(a,b) for a in range(1,E+1) for b in range(1,E+1)}
  if e>=3:pairs.add((e-2,d-1))
  cap=2*(max(E,e-2,d-1)+max(C,D)+2)
  F=[credit(y+1,d,C,p) for y in range(cap+1)]
  H=[credit(x+1,e,D,q) for x in range(cap+1)]
  for a,b in sorted(pairs):
   bound=2*(max(a,b)+max(C,D)+2)
   fp=F[b];gq=H[a]
   serialq=(a+fp<=bound and H[a+fp]==0)
   serialp=(b+gq<=bound and F[b+gq]==0)
   sols=[]
   for x in range(a,bound+1):
    y=b+H[x]
    if y<=bound and x==a+F[y]:sols.append((x,y))
   if not sols:kind='none'
   elif any(x==a and y==b for x,y in sols):kind='direct'
   elif serialq or serialp:kind='serial'
   else:kind='mutual_only'
   counts[kind]+=1
   classes[(d,e,C,D)][kind]+=1
   # Exact initial/one-step phase classification, independent of x,y search.
   ph=(fp>0,gq>0,H[a+fp]>0,F[b+gq]>0)
   phase[(str(ph),kind)]+=1
   if kind in ('none','mutual_only'):
    rows.append((p,q,a,b,d,e,C,D,fp,gq,H[a+fp],F[b+gq],kind,len(sols),';'.join(f'{x}:{y}' for x,y in sols)))
   if kind=='mutual_only':max_joint=max(max_joint,max(max(x-a,y-b) for x,y in sols))
with open('revisit-target-fixedpoint-exceptions.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','gate_q_to_p','gate_p_to_q','offset_q_to_p','offset_p_to_q','initial_p_credit','initial_q_credit','q_credit_after_p_step','p_credit_after_q_step','class','num_solutions','solutions']);w.writerows(rows)
print('counts',dict(counts));print('largest joint excess',max_joint)
print('phase table',json.dumps({p:{k:n for (pp,k),n in phase.items() if pp==p} for p,_ in phase},indent=1))
print('gate classes by failures',sorted([(x,c['none'],c['mutual_only'],sum(c.values())) for x,c in classes.items()],key=lambda x:x[1],reverse=True)[:30])
print('example rows',rows[:20])

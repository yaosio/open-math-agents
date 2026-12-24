"""Independent constructive certificate checker for marked comparison budget.
Uses previously independently checked ordinary upper contracts, or exact
published corpus; never trusts DFPN proof numbers or mark-isomorphism hashes."""
import json,sys,collections
from backward_contracts import U
from projection_bound import add,TABLE,solved,below,bits
from disk_oracle import normalize,colors
D=json.load(open(sys.argv[1]));A=D['nodes'];weight=D['weight']
U0=U()
for P,k,v,src in json.load(open('combined-upper.json')):U0.insert(tuple(P),k,v,src)
def norm(P,k,marks,b):
 n=len(P);B=below(P)
 kept=[];newmark=0;newk=k
 for i in range(n):
    if P[i].bit_count()>n-k:
        newk-=1
        if marks>>i&1:b-=weight
    elif B[i].bit_count()>=k:
        pass
    else:
        if marks>>i&1 and B[i].bit_count()<k-1:newmark|=1<<len(kept)
        kept.append(i)
 Q=tuple(sum(1<<j for j,x in enumerate(kept) if P[i]>>x&1) for i in kept)
 if newmark==0 and newk>len(Q)+1-newk:Q=below(Q);newk=len(Q)+1-newk
 return Q,newk,newmark,b
def colored_iso(P,Q,m,p):
 if len(P)!=len(Q) or m.bit_count()!=p.bit_count():return False
 if P==Q and m==p:return True
 c,s=colors(P);d,t=colors(Q)
 if s!=t:return False
 n=len(P)
 cand=[[j for j in range(n) if c[i]==d[j] and (m>>i&1)==(p>>j&1)] for i in range(n)]
 seq=sorted(range(n),key=lambda i:len(cand[i]))
 M={}
 def rec(j,used):
    if j==n:return True
    i=seq[j]
    for q in cand[i]:
       if used>>q&1:continue
       if any(bool(P[i]>>x&1)!=bool(Q[q]>>y&1) or bool(P[x]>>i&1)!=bool(Q[y]>>q&1) for x,y in M.items()):continue
       M[i]=q
       if rec(j+1,used|1<<q):return True
       del M[i]
    return False
 return rec(0,0)
def same(S,T):
 P,k,m,b=S;Q,j,p,c=T
 return k==j and b==c and (colored_iso(P,Q,m,p) or (not m and not p and k==len(P)+1-k and colored_iso(below(P),Q,0,0)))
def row(i):
 a=A[i];return tuple(a['P']),a['k'],a['mark'],a['b']
def upper(P,k):
 if solved(P,k):return 0
 v,src=U0.get(P,k)
 fb=TABLE[len(P)][min(k,len(P)+1-k)-1]
 return fb if v is None else min(fb,v)
done=set();active=set();types=collections.Counter()
def verify(i):
 assert 0<=i<len(A)
 if i in done:return
 assert i not in active;active.add(i)
 P,k,m,b=row(i);n=len(P)
 assert b>=0 and 1<=k<=n and m<1<<n
 assert all((P[x]>>x&1)==0 and all(P[y]&~P[x]==0 for y in bits(P[x])) for x in range(n))
 assert norm(P,k,m,b)==(P,k,m,b),(i,row(i),norm(P,k,m,b))
 a=A[i]
 if 'pair' in a:
    x,y=a['pair'];assert x!=y and not ((P[x]>>y&1) or (P[y]>>x&1))
    for u,v,j in [(x,y,a['children'][0]),(y,x,a['children'][1])]:
       S=norm(add(P,u,v),k,m,b-1)
       assert same(S,row(j)),(i,j,S,row(j))
       verify(j)
    types['joins']+=1
 else:
    assert upper(P,k)<=b-weight*m.bit_count(), (i,row(i),upper(P,k))
    types['ordinary upper anchors']+=1
 active.remove(i);done.add(i)
root=D['root'];n,k,m,b=map(int,sys.argv[2:6]);assert same(row(root),norm((0,)*n,k,m,b))
verify(root);assert len(done)==len(A)
print('VERIFIED conditional marked upper certificate',len(done),dict(types),'root',row(root),'weight',weight)

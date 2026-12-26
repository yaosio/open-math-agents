from itertools import combinations
N=64
planes={tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,N),2)}
def mask(p):
 return sum(1<<v for v in p)
def ann(p):
 return sum(1<<j for j in range(N) if not any((j&x).bit_count()%2 for x in p))
U=(1,2,3);W=(4,8,12);V=(16,32,48);X=(21,42,63)
PA=ann(U)^ann(W);PB=ann(V)^ann(X);P=PA&PB
print(len(planes),P.bit_count(),[d for d in range(N) if all(((P>>i)^(P>>(i^d)))&1==0 for i in range(N))])
occupied=mask(U)|mask(W)|mask(V)|mask(X)
cand=[(p,mask(p),ann(p)) for p in planes if not mask(p)&occupied]
cnt=0
for (p,mp,ap),(q,mq,aq) in combinations(cand,2):
 if mp&mq:continue
 pc=ap^aq
 if pc&PA==P and pc&PB==P:
  cnt+=1
  assert {p,q}=={(17,34,51),(20,40,60)}
  if cnt<=10: print(p,q)
print('count',cnt)
C1=(17,34,51);C2=(20,40,60)
for j in range(N):
 a,b,c=[(bool(ann(p)>>j&1),bool(ann(q)>>j&1)) for p,q in [(U,W),(V,X),(C1,C2)]]
 # number of rank5 small mag4 and potentially mag8
 k=sum(x!=y for x,y in (a,b,c));l=sum(x and y for x,y in (a,b,c))
 from collections import Counter
 if j==0: ct=Counter()
 ct[k,l]+=1
print(ct)
p=[i for i in range(64) if P>>i&1]
a={0}
for x in p:
 a|={y^(x^p[0]) for y in a}
print('affine span P',len(a),p)
assert cnt==1
assert len(a)==64
assert [d for d in range(N) if all(((P>>i)^(P>>(i^d)))&1==0 for i in range(N))]==[0]
# Affine-rank6 eight-point spectrum (zero XOR)
DD={i for i in range(1,64) if i.bit_count() in (1,2,5,6)}
for d,target in [(1,16),(2,10)]:
    mx=0
    for bs in combinations(range(1,64),d):
        for t in range(1,2**d):
            pts={x for x in range(64) if all((x&b).bit_count()%2==((t>>j)&1) for j,b in enumerate(bs))}
            mx=max(mx,len(DD.intersection(pts)))
    assert mx==target
    print('affine dim',6-d,'max spectral intersection',mx)
for n,target in [(6,12),(7,13)]:
    basis=[0,1,2,4,8]
    mn=100
    for ext in combinations(set(range(16))-set(basis),n-5):
        mn=min(mn,len({x^y for x,y in combinations(basis+list(ext),2)}))
    assert mn==target
    print('rank4 population',n,'min distinct differences',mn)

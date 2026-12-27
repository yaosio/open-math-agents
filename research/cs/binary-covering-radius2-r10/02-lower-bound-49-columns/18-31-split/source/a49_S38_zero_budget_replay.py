"""Independent check: no 12/19 simplex-containing pair with all 36 collisions confined to the simplex."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
X=(0,1,2,4,8,16,32,64,128)
D={x^y for x,y in combinations(X,2)}
def search(vertices,adj,k):
    # Recursive maximum-clique decision, no coloring or heuristic pruning.
    if k==0:return True
    while vertices.bit_count()>=k:
        bit=vertices&-vertices
        vertices^=bit
        v=bit.bit_length()-1
        if search(vertices&adj[v],adj,k-1):return True
    return False
count=0
for cuts in combinations_with_replacement(range(9),3):
    a,b,c,d=cuts[0],cuts[1]-cuts[0],cuts[2]-cuts[1],8-cuts[2]
    if not a<=b<=c:continue
    masks=[1]*a+[2]*b+[4]*c+[7]*d
    p=[sum(1<<i for i,m in enumerate(masks) if m&(1<<j)) for j in range(3)]
    if len(set(p))!=3 or set(p)&set(X):continue
    B=X+tuple(p)
    pairs=Counter(x^y for x,y in combinations(B,2))
    if sum(pairs[h] for h in D)!=36:continue
    V=[z for z in range(256) if z not in X and all((z^x) not in pairs for x in X)]
    adj=[sum(1<<j for j,w in enumerate(V) if w!=z and (z^w) not in pairs) for z in V]
    count+=1
    assert not search((1<<len(V))-1,adj,10), (a,b,c,d)
    print((a,b,c,d),len(V),'excluded')
assert count==2
print('PASS',count)

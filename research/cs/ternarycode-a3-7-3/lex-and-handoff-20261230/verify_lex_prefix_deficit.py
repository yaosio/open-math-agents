"""All 3^9 assignments to distinct D1 hidden tail cells: 0 unused, 1 later, 2 earlier/protected."""
import itertools as I
W=list(I.product(range(3),repeat=2));N=[[j for j,v in enumerate(W) if sum(a!=b for a,b in zip(w,v))<=1] for w in W]
D=[[99]*10 for _ in range(10)]
for t in I.product(range(3),repeat=9):
 a=t.count(2);b=t.count(1);v=sum(max(0,2-sum(t[j] for j in S)) for S in N);D[a][b]=min(D[a][b],v)
for a in range(10):print(a,D[a][:10-a])
assert D[0][:5]==[18,13,8,3,0] and D[1][:4]==[8,5,2,0] and D[2][:3]==[2,1,0]
assert all(D[a][b]>=max(0,18-10*a-5*b) for a in range(10) for b in range(10-a))
assert all(D[a][b]>=D[c][d] for a in range(10) for b in range(10-a) for c in range(a,10) for d in range(b,10-c))
print('all 19683 cases and monotone threshold implications verified')

"""Exact seed-uniform obstruction for the carry automaton."""
g=[0,4,-1,3,-2,2,-3,1,-4,0]
def sig(n):return sum(g[int(d)] for d in f"{n:03d}")
r=13;res=[];G=[]
for i in range(36):
    res.append(r);G.append(sig(r));r=5*r%999
assert r==13 and len(set(res))==36
P=[7,-1,4,-7,10,-4,-2,-1,-5,2,1,-4]
assert G==P*3 and sum(P)==0 and sum(z<0 for z in P)==7
print("Exact residues",res)
print("Zero mean 12-cycle; 7 negative, 5 positive",P)
def ca(a):return [5*(d%2)+a[(i-1)%len(a)]//2 for i,d in enumerate(a)]
a=[5,0]
for i in range(3):a=ca(a)
assert a==[1,3]
print("Period-two 3-step: [5,0] to",a)

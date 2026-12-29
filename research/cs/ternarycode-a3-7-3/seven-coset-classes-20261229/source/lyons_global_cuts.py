"""Attribution: Cameron Lyons issue401103 pinned Gist 50442eb4.
For a 100-code, each symbol count 30..37 (reported no71/no38; no38
targeted exact replay, 480 supplied no71 completion cases independently
replayed; full 480 catalogue not regenerated). Reported N(2,5,3)<=52
(review and independent partial replay) gives cell <= row+col−48.
Use these attributed cuts in constructive search; negative certificates
relying on not-fully-replayed bounds are conditional on Lyons's results.
"""
from itertools import combinations,product
from binary_count import binsum,le,ge,full,xor2
from direct_five_anchor import le_bits
def add_bits(C,a,b):
 n=max(len(a),len(b));out=[];carry=-C.true
 for i in range(n):
  x=a[i] if i<len(a) else -C.true;y=b[i] if i<len(b) else -C.true
  z,carry=full(C,x,y,carry);out.append(z)
 return out+[carry]
def const(C,k):
 return [C.true if k>>i&1 else -C.true for i in range(max(1,k.bit_length()))]
def apply(C,X,positions=None,pair=True):
 # X maps words to literals. Total count100 supplied by caller.
 V=list(X);pos=list(range(len(V[0]))) if positions is None else list(positions);M={}
 for i in pos:
  for a in range(3):
   q=[X[w] for w in V if w[i]==a];b=binsum(C,q);M[i,a]=b;ge(C,b,30);le(C,b,37)
 if pair:
  for i,j in combinations(pos,2):
   for a,b in product(range(3),repeat=2):
    q=[X[w] for w in V if w[i]==a and w[j]==b];v=binsum(C,q);le(C,v,18)
    le_bits(C,add_bits(C,v,const(C,48)),add_bits(C,M[i,a],M[j,b]))
 return M

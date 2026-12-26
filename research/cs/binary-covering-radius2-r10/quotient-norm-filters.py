from math import comb
for N,t,expected in [(47,7,{0,4,8,10}),(48,10,{0,5,6}),(49,12,{4,6,10}),(50,14,{1,6,7})]:
 E=comb(N,2)-1023; L=E+1-t*t;s=N-2*t
 valid={}
 for X in range(-t,t+1,2):
  for Y in range(-s,s+1,2):
   for j in range(L+1):
    W=2*X+Y
    if W*W-2*X*X==N-4+2*L-4*j:
     valid.setdefault(j,set()).add((abs(X),abs(W)))
 # expected N50 set comes from Rhat=7−2j, possible norm values:
 # Rhat in {-7,-5,5} gives j=7,6,1.
 assert set(valid)==expected,(N,valid,expected)
 print(N,t,'L=',L, sorted((j,sorted(v)) for j,v in valid.items()))

from math import comb
# D is all-circuit length10; characters have |X|=6 or2.
# I rank8: all words; rank7: unique parity check of weight l.
allowed2={1,2,4,5,6,7,8}
for l in [0]+list(range(2,9)):
 if l==0:hist=[comb(8,w)-(w==0)for w in range(9)]
 else:
  hist=[2*sum(comb(l,k)*comb(8-l,w-k)for k in range(0,min(l,w)+1,2)if 0<=w-k<=8-l)-(w==0)for w in range(9)]
 assert sum(hist)==255
 if l>=7:assert hist[0]>0
 else:assert sum(hist[w]for w in allowed2)<210
 print(l,hist,'excluded')

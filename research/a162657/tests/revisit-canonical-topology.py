"""Exact structural diagnostic on ten previously found witnesses.
No search cutoff or universal claim. Python standard library only.
The data are the previously recorded canonical binary/helper witnesses;
each reduced denominator is recomputed exactly.
"""
import math
data={(3, 7): (6, 2, 1, [19]), (3, 19): (18, 2, 1, [127]), (19, 37): (35, 2, 17, [3, 5, 7, 13, 67, 109, 127]), (31, 61): (59, 2, 4, []), (37, 73): (7, 2, 8, [3, 5, 7]), (103, 109): (108, 101, 50, [3, 5, 7, 11, 61, 193, 571, 2143, 11119, 131071, 31, 97, 13, 67, 139]), (109, 113): (7, 17, 35, [3, 5, 7, 11, 13, 19, 37, 41, 73, 457, 523, 991, 4219, 12173653, 229, 131, 31]), (127, 131): (129, 7, 6, []), (331, 661): (659, 2, 29, [3, 5, 7, 11, 13, 19, 23, 29, 31, 61, 67, 83, 89]), (101, 107): (53, 9, 79, [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 103, 131, 181, 211, 239, 251, 257, 743, 823, 1571, 2203, 2851, 10303, 21397, 30841, 34607, 61681, 222269, 627091, 10589741, 1954915507, 2139127681, 4278255361, 27934767919, 55869535837])}
expected={(3, 7): (4, 2), (3, 19): (16, 2), (19, 37): (34, 1), (31, 61): (58, 1), (37, 73): (7, 1), (101, 107): (51, 9), (103, 109): (106, 101), (109, 113): (5, 17), (127, 131): (128, 6), (331, 661): (658, 1)}
extra=[((19,37),(36,1,14,[3,5,7,31,149,151])),((19,37),(34,2,8,[3,7,13,17,41,67,71,73,701,11807,70841])),((127,131),(130,6,6,[3,5,7,13,23,31,59,353,383,189967,211093]))]
def geom(p,e): return (p**(e+1)-1)//(p-1)
def graph(R):
 g={p:{q for q in R if geom(p,e)%q==0} for p,e in R.items()}
 def reach(p):
  X={p};todo=[p]
  while todo:
   s=todo.pop()
   for t in g[s]-X:X.add(t);todo.append(t)
  return X
 return g,reach
for (p,q),(x,y,h,H) in sorted(data.items())+extra:
 R={p:x,q:y,2:h,**{r:1 for r in H}}
 m=math.prod(p**e for p,e in R.items());s=math.prod(geom(p,e) for p,e in R.items());n=m//math.gcd(m,s)
 aa,bb=expected[p,q];assert n==p**aa*q**bb
 g,reach=graph(R);P,Q=reach(p),reach(q)
 U={r for r in R if p in reach(r)};V={r for r in R if q in reach(r)}
 # remove all sink rows; retain full target ancestry
 K=U|V;R1={r:e for r,e in R.items() if r in K}
 m1=math.prod(r**e for r,e in R1.items());s1=math.prod(geom(r,e) for r,e in R1.items())
 assert m1//math.gcd(m1,s1)==n
 print(p,q,'target_directions',('p->q' if q in P else '-'),('q->p' if p in Q else '-'),'rank',len(R),'pruned rank',len(R1),'p ancestor rank',len(U),'q ancestor rank',len(V),'pure source?',dict(p=U=={p},q=V=={q}))

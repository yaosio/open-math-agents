import json,itertools
A=json.load(open('a50-order3-seven-holes.json'))
W=[sum(1-2*((x&u).bit_count()%2)for x in A)for u in range(1024)]
g=[1 if w%3==0 else -1 for w in W];g[0]=1
F=[sum(g[x]*(1-2*((x&u).bit_count()%2))for x in range(1024))for u in range(1024)]
tops=[i for i,v in enumerate(F)if abs(v)==154]
def span(v):
 s={0}
 for x in v:s|={y^x for y in s}
 return s
def main():
 print('top',tops,'dimension',len(span([x^tops[0]for x in tops])).bit_length()-1)
 flats=set()
 for a,b,c,d in itertools.combinations(tops,4):
  H=span([a^b,a^c,a^d])
  if len(H)==8:flats.add(tuple(sorted(a^x for x in H)))
  elif len(H)==4:
   for x in range(1024):
    if x not in H:flats.add(tuple(sorted(a^y for y in H|{y^x for y in H})))
 print('candidate spectral flats',len(flats))
 live=[L for L in flats if sum(abs(F[x])for x in L)>=1024]
 print('magnitude survivors',len(live))
 valid=[]
 for L in live:
  H=[L[0]^x for x in L];seen=set()
  for x in range(1024):
   sig=tuple((x&u).bit_count()%2 for u in H)
   if sig in seen:continue
   seen.add(sig)
   val=sum(F[y]*(1-2*s)for y,s in zip(L,sig))
   if abs(val)==1024:
    # g restricted to x+H^perp affine, spectral representative L[0].
    if not any((x&u).bit_count()%2 for u in H):continue # coset contains0, unusable since augmentation fixed.
    valid.append((L,x,val))
 print('valid nonzero affine modes',len(valid))
 json.dump({'top':tops,'flats':len(flats),'survivors':live,'valid':valid},open('a50-mod3-seed-fourier-flats.json','w'))
if __name__=='__main__':main()

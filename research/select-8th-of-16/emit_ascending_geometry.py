import json,sys
from projection_bound import bits
limit=int(sys.argv[1]) if len(sys.argv)>1 else 1000
freq=json.load(open('ascending-geo-frequencies.json'))[:limit]
def arr(xs):return '#['+', '.join(map(str,xs))+']'
out=['import CutGeometry','namespace SelectionProjection.Certificate.WideGeneral.AscendingGeometry',
     'set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
for i,((n,D,U),v) in enumerate(freq):
 S=((1<<n)-1)^(D|U);em=list(bits(S));m=len(em);ke=[em.index(x)if x in em else m for x in range(n)]
 out.append(f'def cg{i} : CheckedGeometry := ⟨⟨{n},{m},{D},{U},{arr(ke)},{arr(em)}⟩,by decide +kernel⟩')
out.append('end SelectionProjection.Certificate.WideGeneral.AscendingGeometry')
open('AscendingGeometry.lean','w').write('\n'.join(out)+'\n')
json.dump(freq,open('ascending-geometry-index.json','w'))
print('geometries',limit,'coverage',sum(v for _,v in freq))

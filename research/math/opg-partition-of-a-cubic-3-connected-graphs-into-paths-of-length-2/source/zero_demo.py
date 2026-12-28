from flow_construct import *
from zero_cover import construct
def main():
 rng=random.Random(41);full={};weak={}
 for t in json.load(open('p3/results/testers.json')):
  p=local_witnesses(decode(t['g6'].encode()),t['v'])
  (full if p['full'] else weak).setdefault(p['r'],p)
 for k in (8,100,5000):
  frame=[[((v%k)-1)%k+v//k*k,((v%k)+1)%k+v//k*k,(v+k)%(2*k)] for v in range(2*k)]
  # Checkerboard full/weak. Full induced components are individual isolated vertices.
  W={v for v in range(2*k) if (v%k+v//k)%2==0}
  poles=[(weak if v in W else full)[rng.randrange(3)] for v in range(2*k)]
  f=next(v for v in range(2*k) if v not in W)
  poles[f]=full[(poles[f]['r']-sum(p['r'] for p in poles))%3]
  path=list(range(k))+list(range(2*k-1,k-1,-1))
  keep={tuple(sorted((v,w))) for v,w in zip(path,path[1:])}
  Z={(v,w) for v in range(2*k) for w in frame[v] if v<w}-keep
  assert all(any(v in e for e in Z) for v in W)
  start=time.monotonic();t=construct(frame,[p['r'] for p in poles],Z);a,f=materialize(frame,poles,t)
  print('full isolated components',k,'weak',len(W),'vertices',len(a),'triples',len(f),'total seconds',round(time.monotonic()-start,6))
if __name__=='__main__':main()

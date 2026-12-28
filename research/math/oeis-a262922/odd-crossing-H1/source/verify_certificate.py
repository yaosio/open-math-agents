"""Independent plain replay. No lattice optimizer and no state merging reused."""
import json,math,hashlib,sys,time
from pathlib import Path
E=int(sys.argv[1]);p=Path(f'gcdloop/results/certificate-{E}.json')
d=json.loads(p.read_text());assert d['exponent']==E and not d['failed']
expected=[tuple(map(int,line.split())) for line in Path('gcdloop/results/merged-independent.txt').read_text().splitlines()]
assert len(d['certificates'])==len(expected)==745
seen=set();maxlen=0;start=time.monotonic()
for R,y,l,bh,db,vb,dhash in d['certificates']:
 assert (R,y) not in seen;seen.add((R,y));assert (R,y) in expected
 assert 2048+l<=2**180
 C=y;S=0;D=1;adds=0
 for i in range(2048,2048+l):
  g=math.gcd(C,i)
  if g>1:
   S+=adds*D;adds=0;D*=g;C//=g
  else:
   adds+=1;C+=i+R
 S+=adds*D
 b=int(bh,16);value=(S*b)%D+6*b
 assert b>0 and (1<<E)*value<D
 assert D.bit_length()==db and value.bit_length()==vb
 assert hashlib.sha256(hex(D).encode()).hexdigest()==dhash
 maxlen=max(maxlen,l)
assert seen==set(expected)
print('Independent grouped-add verifier:',E,'all',len(seen),'exact witnesses checked; max prefix',maxlen,'time',time.monotonic()-start,'certificate sha256',hashlib.sha256(p.read_bytes()).hexdigest())

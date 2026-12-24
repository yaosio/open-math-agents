"""Build C++ symmetry oracle from audited symmetric_openings.py outputs."""
import struct,json
with open('sym-oracle.bin','wb') as f:
 for n in range(13,17):
  for P,t,path in json.load(open(f'symmetric-{n}.json')):
   assert len(P)==n and len(path)==t
   f.write(struct.pack('<BB16H',n,t,*P,*([0]*(16-n))))

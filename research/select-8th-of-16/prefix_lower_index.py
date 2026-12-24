"""Export lower facts only from independently verified prefix refutations.
Optional one-cover deletion weakens the poset without reducing its
selection complexity; Lean theorem noSelection_weaken. Reconstructs
the indexes, not a fresh proof. Do not include unverified DAGs."""
import json,struct,sys,collections,gzip
from pathlib import Path

def load(i):
 for s in ('witness.json.gz','no.json.gz','augmented.json.gz','witness.json','no.json','augmented.json'):
  p=Path(f'prefix-case-{i}-{s}')
  if p.exists():
   with (gzip.open(p,'rt') if s.endswith('.gz') else p.open()) as f:return json.load(f)
 raise FileNotFoundError(i)
def store(jout,bout,D):
 with open('forward-combined.bin','rb') as f:data=f.read()
 with open(bout,'wb') as f:
  f.write(data)
  for (P,k),(v,src) in D.items():
   f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
 json.dump([[P,k,v,src] for (P,k),(v,src) in D.items()],open(jout,'w'),separators=(',',':'))
def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b
D={}
for i in range(41 if '--depth13' in sys.argv else 43,52):
 for r in load(i)['nodes']:
  P=tuple(r['P']);k=r['k'];v=r['b']+1
  if v>0 and v>D.get((P,k),(-1,''))[0]:D[P,k]=v,f'verified-prefix-case-{i}'
print('base facts',len(D),flush=True)
store('forward-all-prefix.json','forward-all-prefix.bin',D)
if '--weaken' in sys.argv:
 E=D.copy()
 for (P,k),(v,src) in D.items():
  if len(P)<=12:continue
  for x,row in enumerate(P):
   noncover=0
   for y in bits(row):noncover|=P[y]
   for y in bits(row&~noncover):
    Q=list(P);Q[x]^=1<<y;Q=tuple(Q)
    if v>E.get((Q,k),(-1,''))[0]:
     E[Q,k]=v,src+f':weaken-{x}-{y}'
 print('base plus one-cover-deletion facts',len(E),flush=True)
 store('forward-weakened-prefix.json','forward-weakened-prefix.bin',E)

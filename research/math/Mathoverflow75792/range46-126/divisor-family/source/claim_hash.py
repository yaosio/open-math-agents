"""Exact three-choice augmenting placement. Hashes are only hints; keys checked."""
import json,sys,collections
p=2411;sys.set_int_max_str_digits(0)
rows=[{k:r[k] for k in ("m","k","fs","c")} for r in json.load(open(sys.argv[1]))]
cs=(1,43,87)
def hashes(m):return [((m%p)+c*((m//p)%p)+c*c*((m//p**2)%p))%p for c in cs]
slots=[None]*p
def add(row,seen):
 for j in hashes(row['m']):
  if j in seen:continue
  seen.add(j)
  if slots[j] is None or add(slots[j],seen):
   slots[j]=row;return True
 return False
sys.setrecursionlimit(10000)
for r in rows:assert add(r,set()),r['m']
assert sum(r is not None for r in slots)==len(rows)
probes=collections.Counter()
for r in rows:
 for j,i in enumerate(hashes(r['m']),1):
  rr=slots[i]
  if rr is not None and rr['m']==r['m']:
   assert rr['k']==r['k'];probes[j]+=1;break
 else:raise Exception(r['m'])
print(len(rows),'claims',p,'slots',probes,'average',sum(i*n for i,n in probes.items())/len(rows))
json.dump(slots,open('intcomplexity/hash-slots-m243b30.json','w'))

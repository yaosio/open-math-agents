"""Export contract records from a DAG already independently verified.
The supplied log MUST be the corresponding verification output; this
does not replace independent checking. Record hashes and node counts
for durable audit and reproducibility."""
import argparse,re,hashlib,json,pathlib
from checkpoint_merge import load,read_index,write_index
p=argparse.ArgumentParser();p.add_argument('kind',choices=['no','yes']);p.add_argument('proof');p.add_argument('log');p.add_argument('--prior-lower',required=True);p.add_argument('--prior-upper');p.add_argument('--output',required=True);a=p.parse_args()
d=load(a.proof);log=pathlib.Path(a.log).read_text()
pat=r'VERIFIED conditional refutation (\d+) nodes' if a.kind=='no' else r'VERIFIED conditional upper proof: (\d+)'
m=list(re.finditer(pat,log));assert m and int(m[-1].group(1))==len(d['nodes'])
L=read_index(a.prior_lower);U=read_index(a.prior_upper);l0,u0=len(L),len(U)
for r in d['nodes']:
 P,k,b=tuple(r['P']),r['k'],r['b']
 if a.kind=='no' and b+1>L.get((P,k),(-1,''))[0]:L[P,k]=b+1,pathlib.Path(a.proof).name
 if a.kind=='yes' and b<U.get((P,k),(999,''))[0]:U[P,k]=b,pathlib.Path(a.proof).name
for x,(v,_) in U.items():assert L.get(x,(-1,''))[0]<=v
write_index(L,a.output+'-lower.json',a.output+'-lower.bin','forward-combined.bin')
write_index(U,a.output+'-upper.json',a.output+'-upper.bin','combined-upper.bin')
manifest={'proof':pathlib.Path(a.proof).name,'proof_sha256':hashlib.sha256(pathlib.Path(a.proof).read_bytes()).hexdigest(),'log_sha256':hashlib.sha256(pathlib.Path(a.log).read_bytes()).hexdigest(),'nodes':len(d['nodes']),'kind':a.kind,'lower_records':[l0,len(L)],'upper_records':[u0,len(U)]}
json.dump(manifest,open(a.output+'-manifest.json','w'),indent=2)
print('Indexed previously independently verified DAG',manifest)

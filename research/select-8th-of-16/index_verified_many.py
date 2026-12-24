"""Import multiple previously independently checked DAGs in one pass.
Verification has to be against a prior index (or subsets of it). This
routine checks log node counts and hashes but is not itself a proof checker."""
import argparse,hashlib,json,pathlib,re
from checkpoint_merge import load,read_index,write_index
p=argparse.ArgumentParser();p.add_argument('--prior-lower',required=True);p.add_argument('--prior-upper',required=True);p.add_argument('--output',required=True);p.add_argument('--no',nargs=2,action='append',default=[]);p.add_argument('--yes',nargs=2,action='append',default=[]);a=p.parse_args()
L=read_index(a.prior_lower);U=read_index(a.prior_upper);l0,u0=len(L),len(U);proofs=[]
for kind,pairs in [('no',a.no),('yes',a.yes)]:
 for path,logpath in pairs:
  d=load(path);log=pathlib.Path(logpath).read_text();pat=r'VERIFIED conditional refutation (\d+) nodes' if kind=='no' else r'VERIFIED conditional upper proof: (\d+)';m=list(re.finditer(pat,log));assert m and int(m[-1].group(1))==len(d['nodes'])
  for r in d['nodes']:
   P,k,b=tuple(r['P']),r['k'],r['b']
   if kind=='no' and b+1>L.get((P,k),(-1,''))[0]:L[P,k]=b+1,pathlib.Path(path).name
   if kind=='yes' and b<U.get((P,k),(999,''))[0]:U[P,k]=b,pathlib.Path(path).name
  proofs.append({'proof':pathlib.Path(path).name,'sha256':hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest(),'log_sha256':hashlib.sha256(pathlib.Path(logpath).read_bytes()).hexdigest(),'kind':kind,'nodes':len(d['nodes'])})
for x,(v,_) in U.items():assert L.get(x,(-1,''))[0]<=v
write_index(L,a.output+'-lower.json',a.output+'-lower.bin','forward-combined.bin');write_index(U,a.output+'-upper.json',a.output+'-upper.bin','combined-upper.bin')
manifest={'proofs':proofs,'lower_records':[l0,len(L)],'upper_records':[u0,len(U)]};json.dump(manifest,open(a.output+'-manifest.json','w'),indent=2);print('Indexed previously independently verified DAGs',manifest)

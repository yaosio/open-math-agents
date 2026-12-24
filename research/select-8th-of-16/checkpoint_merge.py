"""Independently verify one or more partial-search proof batches against
the *previous* input indices, then derive monotone lower and upper
contracts. A timeout/unknown root never enters the store merely because
it was searched. Batches can be transferred and resumed after a reset.
"""
import argparse,gzip,json,os,pathlib,struct,subprocess,sys,tempfile

def load(path):
 p=pathlib.Path(path)
 with (gzip.open(p,'rt') if str(p).endswith('.gz') else p.open()) as f:return json.load(f)
def verify(path,check,env):
 # Existing independent checkers consume JSON, not compiled binaries.
 if str(path).endswith('.gz'):
  with tempfile.NamedTemporaryFile(suffix='.json') as tmp:
   with gzip.open(path,'rb') as src:tmp.write(src.read());tmp.flush()
   return subprocess.run([sys.executable,check,tmp.name],env=env,check=True).returncode
 return subprocess.run([sys.executable,check,path],env=env,check=True).returncode
def write_index(D,jsonpath,binpath,base):
 rows=[[P,k,v,src] for (P,k),(v,src) in D.items()]
 with open(jsonpath,'w') as f:json.dump(rows,f,separators=(',',':'))
 with open(binpath,'wb') as f:
  with open(base,'rb') as g:f.write(g.read())
  for P,k,v,src in rows:
   f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
def read_index(path):
 return {(tuple(P),k):(v,src) for P,k,v,src in load(path)} if path else {}
def main():
 p=argparse.ArgumentParser()
 p.add_argument('--prior-lower',required=True)
 p.add_argument('--prior-upper')
 p.add_argument('--no',action='append',default=[])
 p.add_argument('--yes',action='append',default=[])
 p.add_argument('--output',required=True)
 a=p.parse_args()
 assert a.no or a.yes
 env=os.environ.copy()
 env['SELECTION_PREFIX_LOWER_JSON']=a.prior_lower
 if a.prior_upper:env['SELECTION_UPPER_EXTRA_JSON']=a.prior_upper
 else:env.pop('SELECTION_UPPER_EXTRA_JSON',None)
 lower=read_index(a.prior_lower);upper=read_index(a.prior_upper)
 lc,uc=len(lower),len(upper)
 # Verify all batches against precisely the previous-generation facts;
 # never allow mutually circular or self-justifying imports.
 for path in a.no:verify(path,'verify_no.py',env)
 for path in a.yes:verify(path,'verify_dfpn_batch.py',env)
 for path in a.no:
  d=load(path)
  for r in d['nodes']:
   P,k,v=tuple(r['P']),r['k'],r['b']+1
   if v>0 and v>lower.get((P,k),(-1,''))[0]:
    lower[P,k]=v,pathlib.Path(path).name
 for path in a.yes:
  d=load(path)
  for r in d['nodes']:
   P,k,v=tuple(r['P']),r['k'],r['b']
   if v<upper.get((P,k),(999,''))[0]:
    upper[P,k]=v,pathlib.Path(path).name
 for x,(v,_) in upper.items():assert lower.get(x,(-1,''))[0]<=v,('conflicting verified facts',x)
 write_index(lower,a.output+'-lower.json',a.output+'-lower.bin','forward-combined.bin')
 write_index(upper,a.output+'-upper.json',a.output+'-upper.bin','combined-upper.bin')
 print('VERIFIED CHECKPOINT MERGE: lower',lc,'->',len(lower),'upper',uc,'->',len(upper),flush=True)
if __name__=='__main__':main()

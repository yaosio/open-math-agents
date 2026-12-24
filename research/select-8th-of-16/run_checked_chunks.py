"""Resume actual kernel checks of the unconditional graph in small chunks.

Each generated chunk is conditional on the precise previous claim list.
assemble_packed_chunks.py discharges those inputs from actual previous
chunk proofs. A chunk pass is not the entire problem; only the eventual
full assembly with exact final root is the full formal proof.
"""
import sys,subprocess,pathlib,re,json,time
graph=pathlib.Path(sys.argv[1]).resolve()
start=int(sys.argv[2]);stop=int(sys.argv[3]);size=int(sys.argv[4])
generator=sys.argv[5]if len(sys.argv)>5 else 'emit_fast_block_chunk.py'
root=pathlib.Path.cwd()
records=[]
for lo in range(start,stop,size):
 count=min(size,stop-lo);name=f'ProofChunk{lo:06d}';p=root/(name+'.lean');oo=root/(name+'.olean');log=root/(name+'.log')
 t=time.monotonic()
 # Regenerate source and check, never treat file presence alone as a proof.
 subprocess.run(['python',generator,str(graph),str(count),str(p),str(lo)],check=True)
 with open(log,'w')as f:
  proc=subprocess.run(['./runlean-2500.sh','-o',str(oo),str(p)],stdout=f,stderr=subprocess.STDOUT)
 txt=log.read_text()
 if proc.returncode or 'sorryAx'in txt or 'error:'in txt or not oo.is_file():
  print('FAILED',lo,count,proc.returncode,txt[-2000:],flush=True);sys.exit(1)
 allowed=set(re.findall(r'\b(?:propext|Classical\.choice|Quot\.sound)\b',txt))
 # Every generated theorem prints its axiom audit; unexpected names
 # need manual inspection instead of being silently accepted.
 m=re.search(r'depends on axioms: \[([^\]]*)\]',txt,re.S)
 if not m or set(x.strip()for x in m[1].split(','))!=allowed:
  print('AUDIT FAILED',lo,txt[-1000:],flush=True);sys.exit(2)
 rec={'start':lo,'count':count,'file':name+'.lean','seconds':round(time.monotonic()-t,3),'index':json.load(open(str(p)+'.index.json'))}
 records.append(rec)
 print('CHECKED',lo,count,'inputs',len(rec['index']['external']),'seconds',rec['seconds'],flush=True)
 with open(f'checked-chunks-{start}-{stop}.json','w')as f:json.dump(records,f)

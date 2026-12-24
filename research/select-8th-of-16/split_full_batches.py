"""Produce independent validation modules from generated source.
Proofs in every batch depend only on the immutable global table and
the generic checker; no previous batch proof is imported."""
import sys,re,json,pathlib
path=pathlib.Path(sys.argv[1]);kind=sys.argv[2];per=int(sys.argv[3])if len(sys.argv)>3 else 8
s=path.read_text()
start=s.index('namespace SelectionProjection.Certificate.WideGeneral.Global')
imports=s[:start]
blocks=re.split(r'(?=^namespace SelectionProjection\.Certificate\.WideGeneral\.Global)',s[start:],flags=re.M)
blocks=[x for x in blocks if x.strip()]
mods=[]
for i in range(0,len(blocks),per):
    name=f'Exact{kind}Chunk{i//per:04d}'
    out=pathlib.Path(name+'.lean');out.write_text(imports+''.join(blocks[i:i+per]))
    mods.append({'module':name,'start':i,'count':len(blocks[i:i+per]),'bytes':out.stat().st_size})
pathlib.Path('Exact'+kind+'ChunkManifest.json').write_text(json.dumps(mods,separators=(',',':')))
print(kind,'modules',len(mods),'batches',len(blocks),'bytes',sum(x['bytes']for x in mods))

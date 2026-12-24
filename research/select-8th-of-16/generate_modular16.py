"""Generate independently kernel-checkable lower-bound modules.
The mathematical theorem per module is a collection of chronological
implications: every claim in its explicit mask follows from claims
with strictly smaller IDs. The final proof joins the modules and uses
one ordinary induction. No theorem is assumed or trusted from a file
until its local kernel compilation succeeds. This is NOT the official
LTS single-file submission format."""
from pathlib import Path
import json,re,contextlib,io,hashlib,sys
from collections import Counter
s=Path('emit_block_gather_pilot.py').read_text()
exec(s[s.index('def group'):s.index('for i in (0,1)')])
sets=[
 ('Wide','ClusterWideSlimBatches.lean','ClusterWideZeroBatches.json',8),
 ('Charged','ChargedFullSlimBatches.lean','ChargedFullZeroBatches.json',12),
 ('Project','ProjectFullSlimBatches.lean','ProjectFullZeroBatches.json',12),
 ('Other','ExactProjectOtherBatches.lean','ExactProjectOtherBatches.json',12)]
pref='SelectionProjection.Certificate.WideGeneral.'
ix=json.load(open('global-exact-index.json'));N=ix['count'];rid=ix['rootID']
allids=[];manifest=[]
def tree(xs):
 assert xs
 if len(xs)==1:return xs[0]
 h=len(xs)//2;return '(.join '+tree(xs[:h])+' '+tree(xs[h:])+')'
def wide_rewrite(ss):
 a,b=ss.split('def batchData : GlobalAutoBatch :=')
 runs=list(re.finditer(r'deltaRunTree \d+ \[[^]]+\]',b));assert len(runs)==2
 with contextlib.redirect_stderr(io.StringIO()):
  a+='def pGroups : BlockRunTree := '+group(runs[0][0])+'\n'
  a+='def qGroups : BlockRunTree := '+group(runs[1][0])+'\n'
 b=b[:runs[0].start()]+'pGroups.runs'+b[runs[0].end():runs[1].start()]+'qGroups.runs'+b[runs[1].end():]
 ss=a+'def batchData : GlobalAutoBatch :='+b
 ss=ss.replace('checkDirect BT T.count=true','checkBlock CachedMasks8192.masks BT T.count pGroups qGroups=true')
 ss=ss.replace('proofDirect BT hCapacity hCount checked','proofBlock CachedMasks8192.masks BT hCapacity hCount pGroups qGroups rfl rfl checked')
 assert 'checkBlock' in ss and 'proofBlock' in ss
 return ss
for kind,source,mfile,per in sets:
 src=Path(source).read_text()
 rx=re.compile(r'namespace (SelectionProjection\.Certificate\.WideGeneral\.Global(?:Batch|Other)_\d+)\n(.*?)end \1',re.S)
 blocks=list(rx.finditer(src));meta=json.load(open(mfile))['batches']
 assert len(blocks)==len(meta),(kind,len(blocks),len(meta))
 header=src[:blocks[0].start()]
 if kind=='Wide':
  header='import GlobalExactClaims\nimport CachedMasks8192\nimport BlockLocalGather\n'
 header+='\nset_option Elab.async false\n'
 for start in range(0,len(blocks),per):
  name=f'Mod16{kind}{start//per:03d}';out=[header];selection=blocks[start:start+per];ms=meta[start:start+per]
  leaves=[];ids=[]
  for m,dat in zip(selection,ms):
   full=m[1]
   assert full==pref+dat['name'],(full,dat['name'])
   ss=m[0]
   if kind=='Wide':ss=wide_rewrite(ss)
   ss=re.sub(r'^#print axioms .*\n','',ss,flags=re.M)
   out.append(ss+'\n')
   if kind=='Other':leaves.append(f'(.leaf ⟨CompactOther.globalOtherMask {full}.entries,fun i hi he=>{full}.batchSound hi he⟩)')
   else:leaves.append(f'(.leaf {full}.batchProof)')
   ids+=dat['parents']
  assert len(set(ids))==len(ids);allids+=ids
  mask=sum(1<<i for i in ids)
  out += [f'''namespace {pref}{name}
open GlobalExactClaims
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000

def localProofTree : GlobalProofTree T := {tree(leaves)}

theorem localCover : localProofTree.cover={hex(mask)} := by decide +kernel

def chunkProof : GlobalBatchProof T :=
  ⟨{hex(mask)},fun i hi he=>localProofTree.sound
    (by rw [localCover];exact hi) he⟩

#print axioms chunkProof
end {pref}{name}
''']
  f=Path(name+'.lean');f.write_text(''.join(out))
  manifest.append({'module':name,'kind':kind,'start':start,'count':len(ms),'claims':len(ids),'groups':sum(x.get('groups',0)for x in ms),'mask':hex(mask),'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'bytes':f.stat().st_size})
assert sorted(allids)==list(range(N))
leaves=[f"(.leaf {pref}{m['module']}.chunkProof)"for m in manifest]
out=''.join('import '+m['module']+'\n'for m in manifest)+'''import WordRoot
namespace SelectionProjection.Certificate.WideGeneral.Mod16Root
open GlobalExactClaims
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
'''+f'''def proofTree : GlobalProofTree T := {tree(leaves)}
theorem coverCheck : proofTree.cover&&&(2^T.count-1)=2^T.count-1 := by decide +kernel

theorem rootIdentity : T.claim {rid}=⟨16,7,28,0⟩ := by
  have h:=linked {rid} (by decide)
  have hr:T.raw {rid}=BT.fastRecord {rid}%2^144:=by rw [h,T.record_raw]
  have hraw:BT.fastRecord {rid}%2^144={hex((16<<120)|(7<<125)|(28<<130))}:=by decide +kernel
  unfold CompactClaimTable.claim
  rw [hr,hraw]
  rfl

theorem rootSound : (⟨16,7,28,0⟩:WordClaim).Sound := by
  rw [←rootIdentity]
  exact proofTree.tableSound coverCheck {rid} (by decide)

theorem no28 : ¬ ∃ t:LTSSelect16Statement.Tree,t.Selects8∧t.depth≤28 :=
  wordRoot_no28 rootSound

#print axioms no28
end SelectionProjection.Certificate.WideGeneral.Mod16Root
'''
Path('Mod16Root.lean').write_text(out)
Path('Mod16-manifest.json').write_text(json.dumps({'root':rid,'claims':N,'modules':manifest,'rootsha256':hashlib.sha256(out.encode()).hexdigest()},separators=(',',':')))
print('Modules',len(manifest),Counter(x['kind']for x in manifest),'cover',len(allids),'source bytes',sum(x['bytes']for x in manifest),'root',rid)

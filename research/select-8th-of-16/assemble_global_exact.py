"""Assemble the generated *candidate* proof. This does not assert that
Lean has checked it; use the official checker/linter after completion."""
import json,pathlib,hashlib,sys
root=pathlib.Path('.');wide='--wide' in sys.argv;project='--project' in sys.argv or wide;charged='--charged' in sys.argv or project;partitioned='--partitioned' in sys.argv or charged;slim='--slim' in sys.argv or partitioned
ix=json.load(open('global-exact-index.json'))
z=json.load(open('ClusterWideZeroBatches.json'if wide else ('PartitionedZeroBatches.json'if partitioned else 'ExactZeroBatches.json')));o=json.load(open('ExactProjectOtherBatches.json'if project else ('ExactChargedOtherBatches.json'if charged else ('ExactCompactOtherBatches.json'if slim else 'ExactOtherBatches.json'))))
if charged:
    zc=json.load(open('ChargedFullZeroBatches.json'));assert zc['completed'];z['batches']+=zc['batches']
if project:
    zp=json.load(open('ProjectFullZeroBatches.json'));assert zp['completed'];z['batches']+=zp['batches']
assert z['completed'] and o['completed']
ids=[i for m in (z,o)for b in m['batches']for i in b['parents']]
assert len(ids)==len(set(ids))==ix['count']
assert sorted(ids)==list(range(ix['count']))
prefix='SelectionProjection.Certificate.WideGeneral.'
leaves=[]
for b in z['batches']:
    n=prefix+b['name'];leaves.append(f'(.leaf {n}.batchProof)'if slim else f'(.leaf ⟨{n}.PR.idMask,fun i hi he=>{n}.batchSound hi he⟩)')
for b in o['batches']:
    n=prefix+b['name'];mask='CompactOther.globalOtherMask'if slim else 'globalOtherMask';leaves.append(f'(.leaf ⟨{mask} {n}.entries,fun i hi he=>{n}.batchSound hi he⟩)')
def tree(xs):
    if len(xs)==1:return xs[0]
    h=len(xs)//2;return '(.join '+tree(xs[:h])+' '+tree(xs[h:])+')'
rid=ix['rootID']
s=f'''import ExactZeroBatches
import ExactOtherBatches
import WordRoot
namespace SelectionProjection.Certificate.WideGeneral.ExactGlobalRoot
open GlobalExactClaims
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
def proofTree : GlobalProofTree T := {tree(leaves)}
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
end SelectionProjection.Certificate.WideGeneral.ExactGlobalRoot
'''
if slim:s=s.replace('import ExactZeroBatches','import ExactSlimZeroBatches').replace('import ExactOtherBatches','import ExactCompactOtherBatches')
if partitioned:s=s.replace('import ExactSlimZeroBatches','import PartitionedSlimZeroBatches')
if charged:s=s.replace('import ExactCompactOtherBatches','import ChargedFullSlimBatches\nimport ExactChargedOtherBatches')
if project:s=s.replace('import ExactChargedOtherBatches','import ProjectFullSlimBatches\nimport ExactProjectOtherBatches')
if wide:s=s.replace('import PartitionedSlimZeroBatches','import ClusterWideSlimBatches')
name='ExactWideGlobalRoot.lean'if wide else ('ExactProjectGlobalRoot.lean'if project else ('ExactChargedGlobalRoot.lean'if charged else ('ExactPartitionedGlobalRoot.lean'if partitioned else ('ExactSlimGlobalRoot.lean'if slim else 'ExactGlobalRoot.lean'))))
(root/name).write_text(s)
print('native dispatch complete:',ix['count'],'claims',len(z['batches']),'group batches',len(o['batches']),'other batches','root ID',rid)
sizes={f:(root/f).stat().st_size for f in ['GlobalExactClaims.lean','ClusterWideSlimBatches.lean'if wide else ('PartitionedSlimZeroBatches.lean'if partitioned else ('ExactSlimZeroBatches.lean'if slim else 'ExactZeroBatches.lean')),'ExactProjectOtherBatches.lean'if project else ('ExactChargedOtherBatches.lean'if charged else ('ExactCompactOtherBatches.lean'if slim else 'ExactOtherBatches.lean')),name]}
print('component sizes bytes',sizes,'subtotal',sum(sizes.values()),'MiB',sum(sizes.values())/1048576)

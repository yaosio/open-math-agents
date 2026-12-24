import random
r=random.Random(1024);pairs=[(p:=r.getrandbits(256),p|r.getrandbits(256))for _ in range(1024)]
# use closed Boolean check, not native_decide
for n in (128,1024):
 for mode in ('nat','u64','bv'):
  out=['import Mathlib','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','namespace MachineWordBench']
  if mode=='nat':
   out.append('def xs : List (ℕ×ℕ) := ['+', '.join(f'(0x{p:x},0x{q:x})'for p,q in pairs[:n])+']')
   out.append('theorem checked : xs.all (fun (p,q)=>decide (p&&&q=p))=true := by decide +kernel')
  elif mode=='bv':
   out.append('def xs : List (BitVec 256×BitVec 256) := ['+', '.join(f'(0x{p:x},0x{q:x})'for p,q in pairs[:n])+']')
   out.append('theorem checked : xs.all (fun (p,q)=>decide (p&&&q=p))=true := by decide +kernel')
  else:
   words=[((p>>(64*j))&((1<<64)-1),(q>>(64*j))&((1<<64)-1))for p,q in pairs[:n]for j in range(4)]
   out.append('def xs : List (UInt64×UInt64) := ['+', '.join(f'(0x{p:x},0x{q:x})'for p,q in words)+']')
   out.append('theorem checked : xs.all (fun (p,q)=>decide (p&&&q=p))=true := by decide +kernel')
  out.append('#print axioms checked\nend MachineWordBench')
  open(f'MachineBench{mode}{n}.lean','w').write('\n'.join(out)+'\n')

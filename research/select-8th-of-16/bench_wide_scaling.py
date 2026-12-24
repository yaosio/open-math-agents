s=open('bench_wide_benes.py').read();exec(s[:s.index('for mode in')])
import random
for log in (5,7,9):
 rng=random.Random(180+log)
 src=[sample[rng.randrange(len(sample))]for _ in range(1<<log)]
 WP=pack([p for n,m,p,q,S,em,st in src]);WQ=pack([q for n,m,p,q,S,em,st in src])
 WS=pack([S for n,m,p,q,S,em,st in src]);WT=pack([(1<<m)-1 for n,m,p,q,S,em,st in src])
 xs=[]
 for z in range(7):
  d=src[0][-1][z][0]
  sw=pack([x[-1][z][1]for x in src]);xs.append(f'({d},0x{sw:x})')
 out=['import WideSetRef','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000',
 f'def WP : ℕ := 0x{WP:x}',f'def WQ : ℕ := 0x{WQ:x}',f'def WS : ℕ := 0x{WS:x}',f'def WT : ℕ := 0x{WT:x}',
 'def xs : DirectRoute := ['+',\n'.join(xs)+']',
 f'theorem full : wideDirectInclusionCheck WP WQ WS {log} xs=true := by decide +kernel',
 f'theorem hv : xs.all (wideStageValid {log})=true := by decide +kernel',
 f'theorem hr : wideSetRangeCheck WS WT {log} xs=true := by decide +kernel',
 '#print axioms full','#print axioms hv','#print axioms hr','end SelectionProjection.Certificate']
 open(f'WideScale{1<<log}.lean','w').write('\n'.join(out)+'\n')

s=open('bench_wide_benes.py').read();exec(s[:s.index("for mode in")])
import random
def pack_expr(v,n,g):
 if n<=g:return '0x'+format(v,'x')
 h=n//2;mask=(1<<(256*h))-1
 return f'(joinWords {pack_expr(v&mask,h,g)} {pack_expr(v>>(256*h),h,g)} {256*h})'
for log in (9,11,13):
 rng=random.Random(180+log)
 src=[sample[rng.randrange(len(sample))]for _ in range(1<<log)]
 n=len(src)
 WP=pack([p for a,m,p,q,S,em,st in src]);WQ=pack([q for a,m,p,q,S,em,st in src]);WS=pack([S for a,m,p,q,S,em,st in src]);WT=pack([(1<<m)-1 for a,m,p,q,S,em,st in src])
 xs=[]
 for z in range(7):
  d=src[0][-1][z][0];sw=pack([x[-1][z][1]for x in src]);xs.append(f'({d},{pack_expr(sw,n,16)})')
 out=['import WideSetRef','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000',
 'def joinWords (a b d : ℕ) : ℕ := a ||| (b<<<d)',
 f'def WP : ℕ := {pack_expr(WP,n,16)}',f'def WQ : ℕ := {pack_expr(WQ,n,16)}',
 f'def WS : ℕ := {pack_expr(WS,n,16)}',f'def WT : ℕ := {pack_expr(WT,n,16)}',
 'def xs : DirectRoute := ['+',\n'.join(xs)+']',
 f'theorem full : wideDirectInclusionCheck WP WQ WS {log} xs=true := by decide +kernel',
 f'theorem hv : xs.all (wideStageValid {log})=true := by decide +kernel',
 f'theorem hr : wideSetRangeCheck WS WT {log} xs=true := by decide +kernel',
 '#print axioms full','#print axioms hv','#print axioms hr','end SelectionProjection.Certificate']
 data='\n'.join(out)+'\n';open(f'WideChunkScale{n}.lean','w').write(data)
 if n==512:open('WideChunkScale512Data.lean','w').write(data[:data.index('theorem full')]+'end SelectionProjection.Certificate\n')
 print(n,len(data),flush=True)

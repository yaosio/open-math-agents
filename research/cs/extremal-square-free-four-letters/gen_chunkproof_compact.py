import sys,runpy
B,L,K,CUT=map(int,sys.argv[1:5]);old=sys.argv;sys.argv=['gen_lean_checker.py',str(B),str(L),str(K)];D=runpy.run_path('gen_lean_checker.py');sys.argv=old
N,A,H,S,P,Eq,Const,NoneMask=[D[x]for x in ['N','A','H','S','P','Eq','Const','NoneMask']]
defs=open(f'PackedPrefix{B}.lean').read().split('set_option maxRecDepth')[0]
stateDef="""def aliveOf (d : Data) : Nat → Nat → Nat → Nat
  | 0, _, _ => d.init
  | p+1, x, y =>
    let mask := (1 <<< p)-1
    let X := x &&& mask
    let Y := y &&& mask
    let c := ((x >>> p) &&& 1)+2*((y >>> p) &&& 1)
    aliveOf d p X Y &&& keep d p c X Y
"""
helper=open('PackedStep.lean').read().split('theorem step ',1)[1].split('end PackedPrefix')[0]
proofs=[];states={}
def sf_append(w):
 return not any(w[-2*l:-l]==w[-l:]for l in range(1,len(w)//2+1))
def state(w,alive):
 x=sum((int(c)&1)<<i for i,c in enumerate(w));y=sum((int(c)>>1)<<i for i,c in enumerate(w));used=len(set(w));n=len(w);safe=P-((alive+H-S)&H).bit_count();return n,x,y,used,safe
def name(w):return 'node_'+(w or 'root')
def childalive(w,alive,c):
 n=len(w);mask=NoneMask[n]|Const[n][c]
 for j,t in enumerate(w):
  if int(t)==c:mask|=Eq[n][j]
 return alive&mask
def expr(w,alive,d=None):
 n,x,y,used,safe=state(w,alive);return f'check data {K} {N+1-n} {n} {x} {y} {used} (aliveOf data {n} {x} {y}) = true'
def rec(w,alive):
 n,x,y,used,safe=state(w,alive);states[w]=alive
 if safe>=K or n>=CUT:
  proofs.append(f'theorem {name(w)} : {expr(w,alive)} := by decide +kernel\n')
  return
 child={}
 for c in range(min(4,used+1)):
  v=w+str(c)
  if sf_append(v):
   child[c]=v;rec(v,childalive(w,alive,c))
 # simp hsafe and hn via decide, prove each case.
 ss=f'theorem {name(w)} : {expr(w,alive)} := by\n  apply step\n  · decide +kernel\n  · decide +kernel\n  · intro c hc hs\n    have he : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega\n    rcases he with rfl | rfl | rfl | rfl\n'
 for c in range(4):
  if c>=min(4,used+1):ss+='    · omega\n'
  elif c not in child:
   # expression equal to specialized sfAppend condition, syntactic concrete.
   X=x|((c&1)<<n);Y=y|((c//2)<<n)
   ss+=f'    · exact False.elim ((by decide +kernel : ¬ sfAppend {X} {Y} {n+1} = true) hs)\n'
  else:ss+=f'    · exact {name(child[c])}\n'
 proofs.append(ss)
rec('',A)
# each declaration gets local options; all theorem names are internal.
s=defs+stateDef+'theorem step '+helper+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+'\n'.join(proofs)+'\nend PackedPrefix\n#print axioms PackedPrefix.node_root\n'
open(f'PackedCompact{B}.lean','w').write(s)
print('B',B,'proofs',len(proofs),'source bytes',len(s))
# verify chunk state against C++ manifest
try:
 for line in open(f'chunks-b{B}.log'):
  if line.startswith('CHUNK'):
   _,w,x,y,k,n,a=line.split();assert states[w]==int(a,16),(w,hex(states[w]),a)
except FileNotFoundError:pass

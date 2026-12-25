import sys,runpy,time
B,L,K,CUT=map(int,sys.argv[1:]);old=sys.argv;sys.argv=['gen_lean_checker.py',str(B),str(L),str(K)];D=runpy.run_path('gen_lean_checker.py');sys.argv=old
N,A,H,S,P,Eq,Const,NoneMask,width=[D[x]for x in ['N','A','H','S','P','Eq','Const','NoneMask','width']]
defs=open(f'OriginalPrefix{B}.lean').read().split('def scan ')[0]
defs+='''
def ids (B K token : Nat) : List Nat :=
  (List.range K).map fun i => ((token-1) / (4*(B+1))^i) % (4*(B+1))

def leafOK (L B K m W token : Nat) : Bool :=
  let ps := ids B K token
  decide ps.Nodup && ps.all (fun p => sure L W m (p/4) (p%4))

def checkCert (L B K : Nat) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f+1, m, W, token::tail =>
    if token == 0 then
      let branch := fun c rest =>
        if endsq (W+c*4^m) (m+1) ((m+1)/2) then some rest
        else checkCert L B K f (m+1) (W+c*4^m) rest
      (branch 0 tail).bind fun r =>
        (branch 1 r).bind fun r =>
          (branch 2 r).bind fun r => branch 3 r
    else if leafOK L B K m W token then some tail else none
'''
def sf_append(w):
 return not any(w[-2*l:-l]==w[-l:]for l in range(1,len(w)//2+1))
def code(w):return sum(int(c)*4**i for i,c in enumerate(w))
def keep(w,alive,c):
 n=len(w);m=NoneMask[n]|Const[n][c]
 for j,z in enumerate(w):
  if int(z)==c:m|=Eq[n][j]
 return alive&m
def token(w,a):
 flags=(a+H-S)&H;safe=[p for p in range(P)if not(flags>>(p*width+width-1)&1) and p//4<=len(w)]
 if len(safe)<K:return 0
 return 1+sum(p*P**j for j,p in enumerate(safe[:K]))
def cert(w,a):
 t=token(w,a)
 if t:return [t]
 if len(w)==N:raise ValueError(w)
 out=[0]
 for c in range(4):
  v=w+str(c)
  if sf_append(v):out+=cert(v,keep(w,a,c))
 return out
chunks=[]
def traverse(w,a):
 t=token(w,a)
 if t or len(w)>=CUT:
  chunks.append((w,cert(w,a)));return
 for c in range(4):
  v=w+str(c)
  if sf_append(v):traverse(v,keep(w,a,c))
for w in ['012','0102']:
 a=A
 for i,c in enumerate(w):a=keep(w[:i],a,int(c))
 traverse(w,a)
chunks.sort(key=lambda x:len(x[1]));print('chunks',len(chunks),'tokens',sum(len(t)for w,t in chunks),'max',len(chunks[-1][1]))
for name,(w,t) in [('small',chunks[0]),('median',chunks[len(chunks)//2]),('max',chunks[-1])]:
 out=defs+f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cert_{name} : checkCert {L} {B} {K} {N+1-len(w)} {len(w)} {code(w)} [{",".join(map(str,t))}] = some [] := by decide +kernel\nend OrigPrefix\n#print axioms OrigPrefix.cert_{name}\n'
 open(f'CertChunk{B}-{name}.lean','w').write(out)
# emit reproducible manifest
import json
json.dump(chunks,open(f'cert-chunks-{B}.json','w'),separators=(',',':'))

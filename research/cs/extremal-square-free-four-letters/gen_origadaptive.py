import sys,runpy
B,L,K,CUT,TH=map(int,sys.argv[1:]);sizes={a.split()[1].replace("root",""):int(a.split()[2]) for a in open(f"sizes-b{B}.log")if a.startswith("SIZE")};old=sys.argv;sys.argv=['gen_lean_checker.py',str(B),str(L),str(K)];D=runpy.run_path('gen_lean_checker.py');sys.argv=old
N,A,H,S,P,Eq,Const,NoneMask,width=[D[x]for x in ['N','A','H','S','P','Eq','Const','NoneMask','width']]
s=open(f'OriginalPrefix{B}.lean').read().split('def P :')[0]
s=s.replace('(m + 1) L || chk','(m + 1) ((m+1)/2) || chk')
s+='''
def scanResult (L W m : Nat) : List (Nat × Nat) → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | [], rest, k => some (rest,k)
  | p :: P, rest, k => bif sure L W m p.1 p.2 then
      (bif Nat.beq k 1 then none else scanResult L W m P rest (k-1))
    else scanResult L W m P (p :: rest) k

theorem scan_eq (L W m : Nat) (K : List (Nat × Nat) → Nat → Bool) (P : List (Nat × Nat)) :
    ∀ rest k, scan L W m K P rest k =
      match scanResult L W m P rest k with
      | none => true
      | some (R,k') => K R k' := by
  induction P with
  | nil => intro rest k; rfl
  | cons p P ih =>
    intro rest k
    cases hs : sure L W m p.1 p.2 with
    | false => simpa [scan,scanResult,hs] using ih (p::rest) k
    | true =>
      cases hk : Nat.beq k 1 with
      | false => simpa [scan,scanResult,hs,hk] using ih rest (k-1)
      | true => simp [scan,scanResult,hs,hk]

set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
proofs=[]
def sf_append(w):
 return not any(w[-2*l:-l]==w[-l:]for l in range(1,len(w)//2+1))
def code(w):return sum(int(c)*4**i for i,c in enumerate(w))
def pl(P):return '['+','.join(f'({g},{c})'for g,c in P)+']'
def keep(w,alive,c):
 n=len(w);a=NoneMask[n]|Const[n][c]
 for j,z in enumerate(w):
  if int(z)==c:a|=Eq[n][j]
 return alive&a
def expr(w,P,k):return f'chk {L} {N+1-len(w)} {len(w)} {code(w)} {pl(P)} {k} = true'
def scan(w,alive,P,k):
 R=[]
 for g,c in P:
  if g<=len(w) and (alive>>(width*(4*g+c)))&((1<<(width-1))-1)==0:
   if k==1:return None
   k-=1
  else:R.insert(0,(g,c))
 return R,k
def rec(w,alive,P,k):
 n=len(w);res=scan(w,alive,P,k)
 if res is None or (w in sizes and sizes[w]<=TH) or n>=CUT:
  proofs.append(f'theorem node_{w} : {expr(w,P,k)} := by decide +kernel\n');return
 R,k2=res
 names={}
 for c in range(4):
  v=w+str(c)
  if sf_append(v):
   names[c]='node_'+v;rec(v,keep(w,alive,c),R,k2)
 st=f'theorem node_{w} : {expr(w,P,k)} := by\n  rw [chk, scan_eq]\n  rw [show scanResult {L} {code(w)} {n} {pl(P)} [] {k} = some ({pl(R)}, {k2}) by decide +kernel]\n'
 terms=[]
 for c in range(4):
  W=code(w)+c*4**n
  terms.append(f'(endsq {W} {n+1} {(n+1)//2} || chk {L} {N-n} {n+1} {W} {pl(R)} {k2})')
 st+='  change ('+' && ('.join(terms[:1])+') = true\n' if False else ''
 st+='  change ('+terms[0]+' && ('+terms[1]+' && ('+terms[2]+' && '+terms[3]+'))) = true\n'
 for c in range(4):
  W=code(w)+c*4**n
  if c in names:st+=f'  rw [show chk {L} {N-n} {n+1} {W} {pl(R)} {k2} = true from {names[c]}]\n'
  else:st+=f'  rw [show endsq {W} {n+1} {(n+1)//2} = true by decide +kernel]\n'
 st+='  simp\n';proofs.append(st)
for w in ['012','0102']:
 a=A
 for i,c in enumerate(w):a=keep(w[:i],a,int(c))
 rec(w,a,[(g,c)for g in range(B+1)for c in range(4)],K)
s+='\n'.join(proofs)+'\nend OrigPrefix\n#print axioms OrigPrefix.node_012\n#print axioms OrigPrefix.node_0102\n';open(f'OrigAdaptive{B}-{TH}.lean','w').write(s);print(B,'proofs',len(proofs),'bytes',len(s))

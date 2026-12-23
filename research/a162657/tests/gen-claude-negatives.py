from pathlib import Path
from sympy import factorint
from math import gcd
import os
D=Path(os.environ['NEW'])
S=['import PaidWalkPruning','namespace ClaudeWalkNegativeCertificates','open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid PaidWalkPruning','set_option maxHeartbeats 12000000','set_option maxRecDepth 20000'];primes=set();bodies=[]
def fset(U):return ('{'+','.join(map(str,sorted(U)))+'}') if U else '∅'
def label(n,z,U):return 'n'+str(n)+'_z'+str(z)+'_u'+'_'.join(map(str,sorted(U)))
for n in [96,108,432,1728]:
 seen=set()
 def emit(z,U):
  global bodies
  if (z,U) in seen:return
  seen.add((z,U));assert gcd(n,z)>1
  name=label(n,z,U);u=fset(U)
  dead=next((p for p in U if n%p==0 and z%p==0),None)
  if dead:
   primes.add(dead);bodies.extend([f'theorem {name}:¬Accepts {n} {u} {z} := dead_used pr_{dead} (by decide) (by decide) (by decide)']);return
  f={int(p):int(e) for p,e in factorint(z).items()};primes.update(f)
  for r,e in f.items():
   if r not in U:
    for j in ([e] if n%r==0 else range(1,e+1)):
     Z=z//r**j*((r**(j+1)-1)//(r-1));emit(Z,U|frozenset([r]))
  expr='(1:ℕ)*'+'*'.join(f'({r}^{e})' for r,e in f.items());pat='h'
  for _ in f:pat=f'({pat}|h)'
  bodies.extend([f'theorem {name}:¬Accepts {n} {u} {z}:=by','  intro hA','  cases hA with',f'  | done hC => exact (by decide :¬({n}:ℕ).Coprime {z}) hC',"  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>",f'    have hD:r∣{expr}:=by rw [show {expr}={z} by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost','    simp only [hr.dvd_mul] at hD',f'    rcases hD with {pat}','    · exact False.elim (hr.not_dvd_one h)'])
  for r,a in f.items():
   bodies.extend([f'    · have hR:r={r}:=(Nat.prime_dvd_prime_iff_eq hr pr_{r}).mp (hr.dvd_of_dvd_pow h)','      subst r'])
   if r in U:bodies+=['      exact hNew (by decide)'];continue
   if n%r==0:
    bodies += [f'      have hE:e={a}:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))', '      subst e']
    js=[a];indent='      '
   else:
    bodies += [f'      have hE:e≤{a}:=le_of_not_gt (fun hh=>(by decide :¬({r}:ℕ)^{a+1}∣{z}) ((pow_dvd_pow _ (by omega : {a+1}≤e)).trans hCost))', '      interval_cases e']
    js=list(range(1,a+1));indent='        '
   for j in js:
    Z=z//r**j*((r**(j+1)-1)//(r-1));newU=U|frozenset([r]);pre='      · ' if n%r else indent
    bodies += [pre+f"have hz:Z'={Z}:=Nat.eq_of_mul_eq_mul_right (by decide :0<({r}:ℕ)^{j}) (hNext.trans (by decide))",indent+"subst Z'",indent+f'have hU:insert {r} ({u}:Finset ℕ)={fset(newU)}:=by decide',indent+'rw [hU] at hTail',indent+f'exact {label(n,Z,newU)} hTail']
 emit(n,frozenset());bodies += [f'theorem no_paid_walk_{n}:¬Accepts {n} ∅ {n}:={label(n,n,frozenset())}',f'#print axioms no_paid_walk_{n}']
for p in sorted(primes):S += [f'theorem pr_{p}:({p}:ℕ).Prime:=by decide']
S += ['theorem val_cert {p n w : ℕ} (hp:p.Prime) (hn:n≠0) (hd:p^w∣n) (hN:¬p^(w+1)∣n):v p n=w:=by','  have hL:w≤v p n:=(hp.pow_dvd_iff_le_factorization hn).mp hd','  have hH:¬w+1≤v p n:=fun h=>hN ((hp.pow_dvd_iff_le_factorization hn).mpr h)','  omega']
S+=bodies+['end ClaudeWalkNegativeCertificates'];(D/'ClaudeWalkNegativeCertificates.lean').write_text('\n'.join(S)+'\n')

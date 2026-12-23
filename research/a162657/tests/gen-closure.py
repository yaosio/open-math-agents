from pathlib import Path
from sympy import factorint,primitive_root
import os
D=Path(os.environ['NEW'])
ex=[(19,73,7,153436090543,[3,5,7,11,139,9173,146767,79254179,153436090543]),(13,193,5,1394714501,[3,5,19,107,151,1283,12829,25657,77484139,1394714501])]
primes={2}
def add(p):
 if p in primes:return
 primes.add(p)
 if p>1000:
  for r in factorint(p-1):add(int(r))
for p,q,d,F,W in ex:
 for s in W:add(s)
s=['import SquarefreeClosureObstruction','import FuelModPower','namespace PoweredOnlyContrast','open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset','set_option maxHeartbeats 18000000','set_option maxRecDepth 20000']
for n in sorted(primes):
 if n<=1000:s+=[f'theorem pr_{n} : ({n}:ℕ).Prime := by decide'];continue
 fac={int(r):int(e) for r,e in factorint(n-1).items()};g=int(primitive_root(n));f=n.bit_length()+1
 expr='(1:ℕ)*'+'*'.join(f'({r}^{e})' for r,e in fac.items());pattern='h'
 for _ in fac:pattern=f'({pattern}|h)'
 s += [f'theorem pr_{n} : ({n}:ℕ).Prime := by',
 f'  apply FuelModPower.prime_from_fuel_order (g:={g}) (f:={f}) (by decide) (by decide) (by decide) (by decide)',
 '  intro q hq hd',f'  have hD:q∣{expr}:=by convert hd using 1 <;> norm_num',
 '  simp only [hq.dvd_mul] at hD',f'  rcases hD with {pattern}','  · exact False.elim (hq.not_dvd_one h)']
 for r,e in fac.items():s += [f'  · have he:q={r}:=(Nat.prime_dvd_prime_iff_eq hq pr_{r}).mp (hq.dvd_of_dvd_pow h)','    subst q','    decide']
for p,q,d,F,W in ex:
 wname=f'W_{p}_{q}'
 s += [f'def {wname}:Finset ℕ:='+'{'+','.join(map(str,W))+'}',
 f'theorem closed_{p}_{q} : ∀s∈{wname},∀r:ℕ,r.Prime → r≠2 → (r∣s+1) → r∈{wname}:=by',
 '  intro s hs r hr hr2 hd',f'  simp only [{wname},Finset.mem_insert,Finset.mem_singleton] at hs',
 '  rcases hs with '+'|'.join(['rfl']*len(W))]
 for t in W:
  fac={int(r):int(e) for r,e in factorint(t+1).items()};expr='(1:ℕ)*'+'*'.join(f'({r}^{e})' for r,e in fac.items());pattern='h'
  for _ in fac:pattern=f'({pattern}|h)'
  s += [f'  · have hD:r∣{expr}:=by convert hd using 1 <;> norm_num',
        '    simp only [hr.dvd_mul] at hD',f'    rcases hD with {pattern}','    · exact False.elim (hr.not_dvd_one h)']
  for r,e in fac.items():
   s += [f'    · have he:r={r}:=(Nat.prime_dvd_prime_iff_eq hr pr_{r}).mp (hr.dvd_of_dvd_pow h)']
   if r==2:s+=['      exact False.elim (hr2 he)']
   else:s+=['      subst r','      decide']
 s += [f'theorem no_squarefree_{p}_{q} {{R:ℕ}} (hR:0<R) (hOdd:R.Coprime 2) (hSq:Squarefree R) (hPay:Den R∣G {q} {d}):v {p} (sig R)=0:=by',
 f'  have hG:G {q} {d}={F}:=by',
 f'    apply Nat.eq_of_mul_eq_mul_left (by decide :0<{q}-1)',
 f'    exact (G_sub_one {q} {d} (by decide)).trans (by norm_num)',
 '  rw [hG] at hPay',
 f'  refine SquarefreeClosureObstruction.no_charge (by decide :0<{F}) hR hOdd hSq hPay {wname} ?_ closed_{p}_{q} ?_',
 '  · intro r hr hr2 hd',
 f'    have he:r={F}:=(Nat.prime_dvd_prime_iff_eq hr pr_{F}).mp hd',
 '    subst r;decide',
 '  · intro s hs',f'    simp only [{wname},Finset.mem_insert,Finset.mem_singleton] at hs',
 '    rcases hs with '+'|'.join(['rfl']*len(W))+' <;> decide',
 f'#print axioms no_squarefree_{p}_{q}']
s+=['end PoweredOnlyContrast']
(D/'PoweredOnlyContrast.lean').write_text('\n'.join(s)+'\n')

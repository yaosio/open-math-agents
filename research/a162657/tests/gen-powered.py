from pathlib import Path
from sympy import factorint,primitive_root
import os
D=Path(os.environ['NEW'])
examples=[(19,73,7,153436090543,11,2),(13,193,5,1394714501,3,2)]
primes=set()
def add(p):
 if p in primes:return
 primes.add(p)
 if p>1000:
  for r in factorint(p-1):add(int(r))
for p,q,d,r,t,e in examples:
 for z in [p,q,r,t]:add(z)
s=['import MixedDyadicWalk','import FuelModPower','namespace PoweredDescendantExamples','open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset','set_option maxHeartbeats 12000000','set_option maxRecDepth 20000']
for n in sorted(primes):
 if n<=1000:s+=[f'theorem pr_{n} : ({n}:ℕ).Prime := by decide'];continue
 fac={int(r):int(e) for r,e in factorint(n-1).items()};g=int(primitive_root(n));f=n.bit_length()+1
 expr='(1:ℕ)*'+'*'.join(f'({r}^{e})' for r,e in fac.items())
 pattern='h'
 for _ in fac:pattern=f'({pattern}|h)'
 s += [f'theorem pr_{n} : ({n}:ℕ).Prime := by',
 f'  apply FuelModPower.prime_from_fuel_order (g:={g}) (f:={f}) (by decide) (by decide) (by decide) (by decide)',
 '  intro q hq hd',f'  have hD:q∣{expr}:=by convert hd using 1 <;> norm_num',
 '  simp only [hq.dvd_mul] at hD',f'  rcases hD with {pattern}','  · exact False.elim (hq.not_dvd_one h)']
 for r,e in fac.items():s += [f'  · have he:q={r}:=(Nat.prime_dvd_prime_iff_eq hq pr_{r}).mp (hq.dvd_of_dvd_pow h)','    subst q','    decide']
for p,q,d,r,t,e in examples:
 H=t**e;sig=(t**(e+1)-1)//(t-1)
 s += [f'theorem family_{p}_{q} : ∀a b:ℕ,0<a→0<b→{d}∣b+1→∃m:ℕ,0<m∧Den m={p}^a*{q}^b:=by',
 f'  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_{p} pr_{q} (by decide :{p}≠{q})',
 f'  have hG:G {q} {d}={r}:=by',
 f'    apply Nat.eq_of_mul_eq_mul_left (by decide :0<{q}-1)',
 f'    exact (G_sub_one {q} {d} (by decide)).trans (by norm_num)',
 f'  have hSig:sig {H}={sig}:=by',
 f'    rw [show ({H}:ℕ)={t}^{e} by decide,gpow pr_{t}]',
 f'    apply Nat.eq_of_mul_eq_mul_left (by decide :0<{t}-1)',
 f'    exact (G_sub_one {t} {e+1} (by decide)).trans (by norm_num)',
 f'  have hPay:Den {H}∣{r}+1:=(ResidualPoweredCoupon.paid_iff (by decide :0<{H}) (by decide :0<{r}+1)).mpr (dvd_mul_of_dvd_left (by decide :{H}∣{r}+1) _)',
 f'  have hQ:v {q} (sig {H})=0:=by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬{q}∣{sig})',
 f'  have hP:v {p} (sig {H})=1:=by',
 f'    rw [hSig,show ({sig}:ℕ)={p}*{sig//p} by decide,v_mul (by decide :0<{p}) (by decide :0<{sig//p}),show v {p} {p}=1 from pr_{p}.factorization_self,show v {p} {sig//p}=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬{p}∣{sig//p})]',
 f'  exact DescendantSteering.powered_descendant_period pr_{p} pr_{q} (by decide) (by decide) (by decide) hg hGate pr_{r}',
 f'    (by decide) (by decide) (by decide) (by rw [hG])',
 f'    (Nat.factorization_eq_zero_of_not_dvd (by decide :¬{q}∣{r}+1)) (show 0<{H} by decide) (by decide) (by decide) (by decide) hPay hQ',
 f'    (by rw [hP];exact Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega))',
 f'#print axioms family_{p}_{q}']
s+=['end PoweredDescendantExamples']
(D/'PoweredDescendantExamples.lean').write_text('\n'.join(s)+'\n')

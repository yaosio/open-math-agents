from pathlib import Path
from sympy import factorint
import os
D=Path(os.environ['NEW'])
examples=[(1723,[1723,1724,1728,2304,2496,2560,2688,3072,3328,3584,4096]),(1893,[1893,1896,1920,2304,2524,2528,2560,3072,3328,3584,4096])]
primes=sorted({int(r) for _,W in examples for Z in W for r in factorint(Z)})
s=['import ResidualStateClosure','namespace RoughResidualCertificate','open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid ResidualStateClosure','set_option maxHeartbeats 12000000','set_option maxRecDepth 20000']
for r in primes:s+=[f'theorem pr_{r}:({r}:ℕ).Prime := by decide']
for F,W in examples:
 U=sorted({(int(r)**(e+1)-1)//(int(r)-1) for Z in W for r,a in factorint(Z).items() if r!=2 for e in range(1,int(a)+1)})
 s += [f'def W{F}:Finset ℕ:={{'+','.join(map(str,W))+'}', f'def U{F}:Finset ℕ:={{'+','.join(map(str,U))+'}', f'theorem closed{F}:Closed W{F} U{F} := by','  intro Z hZ r e Z\' hr hr2 he hPay hNext',f'  simp only [W{F},mem_insert,mem_singleton] at hZ','  rcases hZ with '+'|'.join(['rfl']*len(W))]
 for Z in W:
  fac={int(r):int(a) for r,a in factorint(Z).items()};expr='(1:ℕ)*'+'*'.join(f'({r}^{a})' for r,a in fac.items());pat='h'
  for _ in fac:pat=f'({pat}|h)'
  s += [f'  · have hD:r∣{expr}:=by rw [show {expr}={Z} by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay','    simp only [hr.dvd_mul] at hD',f'    rcases hD with {pat}','    · exact False.elim (hr.not_dvd_one h)']
  for r,a in fac.items():
   s += [f'    · have hR:r={r}:=(Nat.prime_dvd_prime_iff_eq hr pr_{r}).mp (hr.dvd_of_dvd_pow h)']
   if r==2:s+=['      exact False.elim (hr2 hR)'];continue
   s+=['      subst r',f'      have hE:e≤{a}:=le_of_not_gt (fun hh=>(by decide :¬({r}:ℕ)^{a+1}∣{Z}) ((pow_dvd_pow _ (by omega : {a+1}≤e)).trans hPay))', '      interval_cases e']
   for j in range(1,a+1):
    Wj=Z//r**j*((r**(j+1)-1)//(r-1));s+=[f'      · have hZeq:Z\'={Wj}:=Nat.eq_of_mul_eq_mul_right (by decide :0<({r}:ℕ)^{j}) (hNext.trans (by decide))',"        subst Z'",'        decide']
 s += [f'theorem quiet{F} {{p H:ℕ}} (hp:p.Prime) (hU:∀u∈U{F},¬p∣u) (hB:AcyclicPoweredBank.Bank H) (hPay:Den H∣{F}):¬p∣sig H :=',f'  acyclic_quiet (by decide) hp (by decide) closed{F} hU hB hPay',f'#print axioms quiet{F}']
s+=['end RoughResidualCertificate'];(D/'RoughResidualCertificate.lean').write_text('\n'.join(s)+'\n')

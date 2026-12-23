from pathlib import Path
from sympy import factorint,primitive_root,n_order
from math import prod
import os
d=Path(os.environ['NEW'])
examples=[(13,31,7,[917087137,28729]),(17,53,11,[178250690949465223,9103039313,44843,101]),(37,53,11,[178250690949465223,9103039313,44843])]
primes=set()
def add(p):
 if p in primes:return
 primes.add(p)
 if p>1000:
  for r in factorint(p-1):add(int(r))
for p,q,B,chain in examples:
 for r in [p,q,*chain]:add(r)
s=['import DescendantSteering','import FuelModPower','namespace DescendantExamples','open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset','set_option maxHeartbeats 20000000','set_option maxRecDepth 20000','set_option exponentiation.threshold 10000']
for n in sorted(primes):
 if n<=1000:
  s+=[f'theorem pr_{n} : ({n}:ℕ).Prime := by decide']
  continue
 fac={int(r):int(e) for r,e in factorint(n-1).items()};g=int(primitive_root(n));f=n.bit_length()+1
 expr='*'.join(f'({r}^{e})' for r,e in fac.items())
 expr='(1:ℕ)*'+expr
 # pattern nested left assoc h|...
 # first factor 1 discharges hq.not_dvd_one
 pattern='h'
 for _ in fac:pattern=f'({pattern}|h)'
 s += [f'theorem pr_{n} : ({n}:ℕ).Prime := by',
 f'  apply FuelModPower.prime_from_fuel_order (g:={g}) (f:={f}) (by decide) (by decide) (by decide) (by decide)',
 '  intro q hq hd',
 f'  have hD:q∣{expr}:=by convert hd using 1 <;> norm_num',
 '  simp only [hq.dvd_mul] at hD',
 f'  rcases hD with {pattern}',
 '  · exact False.elim (hq.not_dvd_one h)']
 for r,e in fac.items():
  s += [f'  · have he:q={r}:=(Nat.prime_dvd_prime_iff_eq hq pr_{r}).mp (hq.dvd_of_dvd_pow h)',
        '    subst q','    decide']
for p,q,B,chain in examples:
 F=(q**B-1)//(q-1)
 name=f'pair_{p}_{q}'
 s += [f'namespace {name}',
 f'theorem row : G {q} {B}={F} := by',
 f'  apply Nat.eq_of_mul_eq_mul_left (by decide :0<{q}-1)',
 f'  exact (G_sub_one {q} {B} (by decide)).trans (by norm_num)']
 R=1;sr=1
 s += [f'have_placeholder'] if False else []
 s += [f'theorem walk0 : ResidualWalk.Walk {p} {q} (G {q} {B}) 0 1 := ResidualWalk.Walk.base',
       'theorem sig0 : sig 1=1 := by simp [sig]']
 for i,r in enumerate(chain,1):
  newR=R*r;newsig=sr*(r+1);Z=F*sr//R
  assert F*sr%R==0 and Z%r==0
  s += [f'theorem sig{i} : sig {newR}={newsig} := by',
        f'  rw [show ({newR}:ℕ)={R}*{r} by norm_num,sigmul (by decide : ({R}:ℕ).Coprime {r}),sig{i-1},sigprime pr_{r}]',
        f'theorem walk{i} : ResidualWalk.Walk {p} {q} (G {q} {B}) {i} {newR} := by',
        f'  have hPay:Den {r}∣(G {q} {B}*sig {R})/{R}:=by',
        f'    rw [row,sig{i-1},show ({F}:ℕ)*{sr}/{R}={Z} by norm_num]',
        f'    exact (ResidualPoweredCoupon.paid_iff (by decide :0<{r}) (by decide :0<{Z})).mpr (dvd_mul_of_dvd_left (by decide :{r}∣{Z}) _)',
        f'  have hQ:v {q} (sig {r})≤1:=by rw [sigprime pr_{r},show v {q} ({r}+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬{q}∣{r}+1)];omega',
        f'  have hh:=ResidualWalk.Walk.step walk{i-1} (H:={r}) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_{r} (by decide))',
        f'  exact hh']
  R=newR;sr=newsig
 pq=0;z=sr
 while z%p==0:pq+=1;z//=p
 g=int(n_order(p,q))
 s += [f'theorem family : ∀a b:ℕ,0<a→0<b→{B}∣b+1→∃m:ℕ,0<m∧Den m={p}^a*{q}^b:=by',
       f'  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_{p} pr_{q} (by decide :{p}≠{q})',
       f'  have hQ:v {q} (sig {R})=0:=by rw [sig{len(chain)}];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬{q}∣{sr})',
       f'  have hV:v {p} (sig {R})={pq}:=by',
       f'    rw [sig{len(chain)}]',
       f'    apply le_antisymm',
       f'    · by_contra h;have hD: {p}^{pq+1}∣{sr}:=(pr_{p}.pow_dvd_iff_le_factorization (by decide :({sr}:ℕ)≠0)).mpr (show {pq+1}≤v {p} {sr} by omega);exact (by decide :¬{p}^{pq+1}∣{sr}) hD',
       f'    · exact (pr_{p}.pow_dvd_iff_le_factorization (by decide :({sr}:ℕ)≠0)).mp (by decide :{p}^{pq}∣{sr})',
       f'  have hP:¬g∣v {p} (sig {R}):=by',
       f'    rw [hV];intro hh',
       f'    have hh2: {q}∣G {p} {pq}:=(hGate _).mpr hh',
       f'    have hG:G {p} {pq}={(p**pq-1)//(p-1)}:=by',
       f'      apply Nat.eq_of_mul_eq_mul_left (by decide :0<{p}-1)',
       f'      exact (G_sub_one {p} {pq} (by decide)).trans (by norm_num)',
       f'    rw [hG] at hh2',
       f'    exact (by decide :¬{q}∣{(p**pq-1)//(p-1)}) hh2',
       f'  exact DescendantSteering.walk_period pr_{p} pr_{q} (by decide) (by decide) (by decide) hg hGate walk{len(chain)} hQ hP',
       f'#print axioms family',f'end {name}']
s+=['end DescendantExamples']
(d/'DescendantExamples.lean').write_text('\n'.join(s)+'\n')

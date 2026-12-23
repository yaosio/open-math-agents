import sympy as S
import json
from pathlib import Path
w=Path(__file__).parent
out=['import SmoothStockCoupon','namespace SmallSmoothCatalogue','open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid','set_option maxHeartbeats 9000000']
def prod(fs):return '*'.join(str(p)+(f'^{e}' if e!=1 else '') for p,e in fs.items()) or '1'
def flat(fs):return '*'.join(str(p) for p,e in fs.items() for _ in range(e)) or '1'
out += ['theorem den_of_exact {H g d A:ℕ} (hh:0<H) (hg:0<g) (h1:H=g*d) (h2:sig H=g*A) (hc:d.Coprime A):Den H=d:=by','  unfold Den','  rw [den_gcd hh,h2,h1,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]','  exact Nat.mul_div_cancel_left d hg']
count=0
items={}
for line in (w/'small-denominator-blocks.tsv').read_text().splitlines():
 p,d,h,s=map(int,line.split())
 if p>47 or d>12:continue
 sf=S.factorint(s); hf=S.factorint(h)
 if max(set(sf)|set(hf))>p or h%p==0 or sf.get(p)!=1:continue
 items[p,d]=(h,s)
for line in (w/'exact-smooth-coupon-search2.jsonl').read_text().splitlines():
 r=json.loads(line)
 if r['status']!='found':continue
 p,d,h,s=r['p'],r['D'],r['H'],r['sigma']
 if (p,d) not in items or h<items[p,d][0]:items[p,d]=(h,s)
for (p,d),(h,s) in sorted(items.items()):
 hf=S.factorint(h);sf=S.factorint(s);allf=S.factorint(h*s)
 if max(allf)>p or h%p==0 or s%(p*p)==0:continue
 assert s==int(S.divisor_sigma(h)) and h//int(S.gcd(h,s))==d and sf[p]==1
 name=f'p{p}_d{d}';H=f'H_{name}';count+=1
 out += [f'def {H}:ℕ:={prod(hf)}',f'theorem sig_{name}:sig {H}={s}:=by','  unfold '+H]
 fs=list(hf.items());terms=[str(r)+(f'^{e}' if e!=1 else '') for r,e in fs]
 rw=[]
 for j in range(len(terms)-1,0,-1):
  r,f=fs[j]; proofs=[]
  for q,e in fs[:j]:
   proofs.append(f'(((Nat.coprime_primes (by decide : ({q}:ℕ).Prime) (by decide : ({r}:ℕ).Prime)).mpr (by decide : ({q}:ℕ)≠{r})).pow_left {e}).pow_right {f}')
  pr='('+proofs[0]+')'
  for x in proofs[1:]:pr=f'({pr}).mul_left ({x})'
  rw.append(f'sigmul (show ({"*".join(terms[:j])}:ℕ).Coprime ({terms[j]}) from {pr})')
 for r,e in fs:rw.append(('sigprime' if e==1 else 'gpow')+f' (by decide : ({r}:ℕ).Prime)')
 out += ['  rw ['+',\n    '.join(rw)+']','  norm_num [G,Finset.sum_range_succ]',
 f'theorem pos_{name}:0<{H}:=by norm_num [{H}]',
 f'theorem cop_{name}:{H}.Coprime {p}:=by',
 f'  apply ((by decide : ({p}:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm',
 f'  rw [show {H}={flat(hf)} by norm_num [{H}]]']
 for r in hf:out.append(f'  have h_{r}:¬({p}:ℕ)∣{r}:=by decide')
 out.append(f'  simp only [Nat.Prime.dvd_mul (by decide : ({p}:ℕ).Prime),'+','.join(f'h_{r}' for r in hf)+',or_self,not_false_eq_true]')
 out += [f'theorem credit_{name}:v {p} (sig {H})=1:=by',
 f'  rw [sig_{name},show ({s}:ℕ)={p}*{s//p} by norm_num,v_mul (by norm_num :0<{p}) (by norm_num :0<{s//p}),show v {p} {p}=1 from (by decide : ({p}:ℕ).Prime).factorization_self,show v {p} {s//p}=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]',
 f'theorem smooth_{name}:∀r:ℕ,r.Prime→{p}<r→¬r∣{H}*sig {H}:=by','  intro r hr hlt',
 f'  rw [sig_{name},show {H}*{s}={flat(allf)} by norm_num [{H}]]']
 for r in allf:out.append(f'  have h_{r}:¬r∣{r}:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)')
 out.append('  simp only [Nat.Prime.dvd_mul hr,'+','.join(f'h_{r}' for r in allf)+',or_self,not_false_eq_true]')
 out += [f'theorem den_{name}:Den {H}={d}:=den_of_exact pos_{name} (by norm_num :0<{h//d}) (by norm_num [{H}] : {H}={h//d}*{d}) (by rw [sig_{name}] : sig {H}={h//d}*{s//(h//d)}) (by decide)',
 f'theorem family_{name} {{q a b:ℕ}} (hq:q.Prime) (hpq:{p}<q) (ha:0<a) (hb:0<b) (hPay:{d}∣G q (b+1)):',f'    ∃m:ℕ,0<m∧Den m={p}^a*q^b:=by',
 f'  exact SmoothStockCoupon.smooth_family (H:={H}) (by decide) hq hpq ha hb pos_{name} cop_{name} credit_{name} smooth_{name} (by rwa [den_{name}])',
 f'#print axioms family_{name}']
out.append('end SmallSmoothCatalogue')
(w/'SmallSmoothCatalogue.lean').write_text('\n'.join(out)+'\n')
print('generated',count,'families')

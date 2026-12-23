"""One consolidated catalogue, select nonredundant small-stock
coupons for new target primes and a few stronger stocks."""
import sympy as S,json
from pathlib import Path
w=Path(__file__).parent
best={}
for x in map(json.loads,(w/'revisit-coupons-128.jsonl').read_text().splitlines()):
 if 'p' not in x:continue
 p=x['p']
 if p not in best or (x['D'],x['H'])<(best[p]['D'],best[p]['H']):best[p]=x
selected=[best[p] for p in [13,37,43,61,73,127,257,307]]
selected.append(dict(p=43,D=10,H=4260372480,sigma=18319601664))
def prod(fs):return '*'.join(str(p)+(f'^{e}' if e!=1 else '') for p,e in fs.items()) or '1'
def flat(fs):return '*'.join(str(p) for p,e in fs.items() for _ in range(e)) or '1'
out=['import SmallSmoothCatalogue','namespace RevisitExternalCouponCatalogue','open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid','set_option maxHeartbeats 9000000','set_option maxRecDepth 20000']
out += ['theorem generic_avoid_family {H p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (ha:0<a) (hb:0<b) (hH:0<H) (hCP:H.Coprime p) (hP:v p (sig H)=1) (hN:¬q∣H*sig H) (hPay:Den H∣G q (b+1)):∃m:ℕ,0<m∧Den m=p^a*q^b:=by','  have hCQ:H.Coprime q:=((hq.coprime_iff_not_dvd).mpr (fun h=>hN (dvd_mul_of_dvd_left h _))).symm','  have hQ:v q (sig H)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>hN (dvd_mul_of_dvd_right h _))','  exact SmoothStockCoupon.family hp hq hpq ha hb hH hCP hCQ hP hQ hPay']
for x in sorted(selected,key=lambda x:(x['p'],x['D'])):
 p,d,h,s=x['p'],x['D'],x['H'],x['sigma'];hf=S.factorint(h);sf=S.factorint(s);allf=S.factorint(h*s)
 assert s==int(S.divisor_sigma(h)) and h//int(S.gcd(h,s))==d and sf[p]==1 and h%p
 name=f'p{p}_d{d}';H=f'H_{name}';exceptions=sorted(r for r in allf if r>p)
 out += [f'def {H}:ℕ:={prod(hf)}',f'theorem sig_{name}:sig {H}={s}:=by','  unfold '+H]
 fs=list(hf.items());terms=[str(r)+(f'^{e}' if e!=1 else '') for r,e in fs];rw=[]
 for j in range(len(terms)-1,0,-1):
  r,f=fs[j];proofs=[]
  for q,e in fs[:j]:
   proofs.append(f'(((Nat.coprime_primes (by decide : ({q}:ℕ).Prime) (by decide : ({r}:ℕ).Prime)).mpr (by decide : ({q}:ℕ)≠{r})).pow_left {e}).pow_right {f}')
  pr='('+proofs[0]+')'
  for a in proofs[1:]:pr=f'({pr}).mul_left ({a})'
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
 f'theorem avoid_{name} {{r:ℕ}} (hr:r.Prime) (hlt:{p}<r) '+''.join(f'(he_{r}:r≠{r}) ' for r in exceptions)+f':¬r∣{H}*sig {H}:=by',
 f'  rw [sig_{name},show {H}*{s}={flat(allf)} by norm_num [{H}]]']
 for r in allf:
  if r<=p:out.append(f'  have h_{r}:¬r∣{r}:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)')
  else:out.append(f'  have h_{r}:¬r∣{r}:=fun hd=>he_{r} ((Nat.prime_dvd_prime_iff_eq hr (by decide : ({r}:ℕ).Prime)).mp hd)')
 out.append('  simp only [Nat.Prime.dvd_mul hr,'+','.join(f'h_{r}' for r in allf)+',or_self,not_false_eq_true]')
 out += [f'theorem den_{name}:Den {H}={d}:=SmallSmoothCatalogue.den_of_exact pos_{name} (by norm_num :0<{h//d}) (by norm_num [{H}] : {H}={h//d}*{d}) (by rw [sig_{name}] : sig {H}={h//d}*{s//(h//d)}) (by decide)',
 f'theorem family_{name} {{q a b:ℕ}} (hq:q.Prime) (hpq:{p}<q) '+''.join(f'(he_{r}:q≠{r}) ' for r in exceptions)+f'(ha:0<a) (hb:0<b) (hPay:{d}∣G q (b+1)):',f'    ∃m:ℕ,0<m∧Den m={p}^a*q^b:=by',
 f'  exact generic_avoid_family (H:={H}) (by decide) hq hpq ha hb pos_{name} cop_{name} credit_{name} (avoid_{name} hq hpq '+''.join(f'he_{r} ' for r in exceptions)+f') (by rwa [den_{name}])',
 f'#print axioms family_{name}']
out.append('end RevisitExternalCouponCatalogue')
(w/'RevisitExternalCouponCatalogue.lean').write_text('\n'.join(out)+'\n')
print(len(selected))

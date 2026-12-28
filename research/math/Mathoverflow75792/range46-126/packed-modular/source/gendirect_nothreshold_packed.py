"""Remove per-split encoded threshold witnesses. The Lean checker verifies a short list of candidate thresholds using prior certified claims, with optional exact binary-search fallback."""
from pathlib import Path
import json,sys,re
sys.set_int_max_str_digits(0)
from range_shared import cheap as cheap_g
from frontier import upper
from functools import lru_cache
p=Path('intcomplexity');lo,hi=map(int,sys.argv[1:3]);mode=sys.argv[3];K=2*hi-1;E=upper(K);data=json.load(open(sys.argv[4]));data.sort(key=lambda r:r['m']);idx={r['m']:i for i,r in enumerate(data)};tables=[]
for m,b in re.findall(r'm(\d+)b(\d+)',mode):
 m,b=int(m),int(b);D=json.load(open(p/f'periodic-{m}-{b}.json'));tables.append((m,b,D['small'],D['C']))
def cheap(n,k):
 if cheap_g(E,n,k):return True
 for m,b,S,C in tables:
  if k<b:
   if S[k][n%m]<n:return True
  else:
   q,j=divmod(k-b,3)
   if C[j][n%m]*3**q<n:return True
 return False
# Use existing generalized exact Lean code. For mod-based range, generate an IndexedRange without dependency restriction using modified genindexed first.
s=(p/f'lean/IndexedRange{lo}to{hi}.lean').read_text();s=s.replace('  addCode : ℕ\n  code : ℕ\n  dep : List ℕ\n','');a=s.index('def localRows');b=s.index('def checkRow',a);s=s[:a]+s[b:];s=s.replace('(localRows L r)','L').replace('(L : Array Row)','(L : List Row)').replace('{L : Array Row}','{L : List Row}').replace('(ihGlobal : Below L.toList r.m)','(ih : Below L r.m)');s=re.sub(r'  have ih : Below L r.m :=.*\n','',s);a=s.index('lemma rows_sound');b=s.index('def pData',a);s=s[:a]+s[b:];s=s[:s.index('def table : Array')]
# Add optional periodic bound. The periodic file contains local diagnostics only, removed for candidate.
if tables:
 assert len(tables)==1;M,B,_,_=tables[0];periodic=(p/f'lean/PackedPeriodic{M}B{B}.lean').read_text();periodic='\n'.join(l for l in periodic.splitlines() if not l.startswith('import ') and not l.startswith('#'))+'\n';i=s.index('namespace FastPrime');s=s[:i]+periodic+s[i:]
 s=s.replace('def cheap (m k : ℕ)','def cheapG (m k : ℕ)',1).replace('lemma cheap_sound {m k : ℕ}','lemma cheapG_sound {m k : ℕ}',1).replace('(hc : cheap m k = true)','(hc : cheapG m k = true)',1).replace('simp only [cheap,','simp only [cheapG,',1)
 i=s.index('abbrev Factors');s=s[:i]+f'''def cheap (m k : ℕ) : Bool := cheapG m k || decide (PeriodicMasked.U {B} PackedPeriodic.table k (m%{M}) < m)
lemma bridge {{m k : ℕ}} (h : Reachable m k) : PeriodicMasked.Reachable m k := by
  induction h with
  | one => exact PeriodicMasked.Reachable.one
  | add _ _ h₁ h₂ => exact PeriodicMasked.Reachable.add h₁ h₂
  | mul _ _ h₁ h₂ => exact PeriodicMasked.Reachable.mul h₁ h₂
lemma cheap_sound {{m k : ℕ}} (hk : k≤{K}) (hc : cheap m k = true) : ¬ Reachable m k := by
  intro h
  simp only [cheap,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with h₀|h₁
  · exact cheapG_sound hk h₀ h
  · exact (not_lt_of_ge (PackedPeriodic.bound (bridge h))) h₁

'''+s[i:]
@lru_cache(None)
def baseline(n):
 l,h=0,K
 while l<h:
  mid=(l+h+1)//2
  if cheap(n,mid):l=mid
  else:h=mid-1
 return l
base=[baseline(i) for i in range(1025)]
a=s.index('/-- Base-1000 digits');s=s[:a]+('def smallCosts : ℕ := '+str(sum(a << (8*i) for i,a in enumerate(base)))+'\n')+'''def depCost (L : List Row) (m : ℕ) : Option ℕ := (L.find? fun r => r.m==m).map Row.k

def validSplit (L : List Row) (u v k a : ℕ) : Bool :=
  decide (a<k) && blocked L u a && blocked L v (k-a-1)

def candidates (L : List Row) (u v k : ℕ) : List ℕ :=
  ((depCost L u).toList.map (fun a => min (k-1) a)) ++
  ((depCost L v).toList.map (fun b => k-1-b)) ++
  (if u≤1024 then [min (k-1) ((smallCosts >>> (8*u)) % 256)] else []) ++
  let b := 1893*Nat.log2 u/1000
  ([2,3,1,4,0,5].map fun x => min (k-1) (b+x)) ++ [min (k-1) (b-1)]

def splitCheck (L : List Row) (u v k : ℕ) : Bool :=
  (candidates L u v k).any (validSplit L u v k)

lemma splitCheck_sound {L : List Row} {u v k : ℕ} (h : splitCheck L u v k=true) :
    ∃ a, a<k ∧ blocked L u a = true ∧ blocked L v (k-a-1) = true := by
  unfold splitCheck at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  simp only [validSplit,Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ⟨a,ha.1.1,ha.1.2,ha.2⟩

'''+s[a:]
s=s.replace('      let a := z % 1000\n      decide (a < k) && blocked L x a && blocked L y (k-a-1) &&\n        splits L m k xs (z / 1000)','      splitCheck L x y k && splits L m k xs z').replace('      let a := z % 1000\n      decide (a < k) && blocked L x a && blocked L (m-x) (k-a-1) &&\n        sumSplits L m k xs (z / 1000)','      splitCheck L x (m-x) k && sumSplits L m k xs z');s=s.replace('      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs','      obtain ⟨a₀,hzk,hx₀,hy₀⟩ := splitCheck_sound hs.1');s=s.replace('    · dsimp only at hs\n','    · try dsimp only at hs\n');s=s.replace(' r.addCode',' 0').replace(' r.code',' 0')
s+='''structure Cert where
  row : Row
  valid : ¬ Reachable row.m row.k

def mk (r : Row) (deps : List Cert)
    (h : checkRow ps (deps.map Cert.row) r = true) : Cert :=
  ⟨r, row_sound primes_sound r (by
    intro q hq _
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact c.valid) h⟩

'''
for i,r in enumerate(data):
 ds=sorted({idx[n] for n,k in r['direct'] if not cheap(n,k)});assert all(j<i for j in ds)
 s+=f'def c{i}:=mk ⟨{r["m"]},{r["k"]},['+','.join(f'({a},{b})' for a,b in r['fs'])+f'],{r["c"]}⟩ ['+','.join(f'c{j}' for j in ds)+'] (by decide +kernel)\n'
s+=f'\ntheorem all_range : ∀ n, {lo} ≤ n → n ≤ {hi} → ∀ k < 2*n, ¬ Reachable (2^n) k := by\n  intro n hn hn\' k hk hr\n  interval_cases n\n'
for n in range(lo,hi+1):s+=f'  · have h : ¬ Reachable {2**n} {2*n-1} := c{idx[2**n]}.valid\n    exact h (hr.le (by omega))\n'
s+=f'\n#print axioms all_range\nend PowerTwoRange{lo}to{hi}\n';s=s.replace('import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\n','import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors\n',1)
(p/f'lean/NoThreshold{lo}to{hi}.lean').write_text(s);old=(p/'lean/LocalCheck.lean').read_text();head=old[:old.index('-- Credit: @yaosio; checker framework')].replace('import Mathlib.Tactic','import Mathlib.Tactic\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors',1);(p/f'lean/LocalNoThreshold{lo}to{hi}.lean').write_text(head+s[s.index('-- Credit:'):]);print('rows',len(data),'bytes',len(s.encode()))

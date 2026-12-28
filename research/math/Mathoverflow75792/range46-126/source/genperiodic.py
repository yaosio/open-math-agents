"""Generate compact periodic-bound Lean certificate; finite closure validated per first cost."""
import json,sys
from pathlib import Path
p=Path('intcomplexity');B=int(sys.argv[1]);M=27;D=json.load(open(p/f'periodic-{M}-{B}.json'));S=D['small']+D['C'];s=(p/'lean/PeriodicMod.lean').read_text();s=s[:s.index('#print axioms bound')]
# Finite data: precompute all U rows needed for finite closure, prove equality once.
U=[]
for k in range(2*B+5):
 if k<B:U.append(S[k])
 else:
  q,j=divmod(k-B,3);U.append([3**q*v for v in S[B+j]])
def leanarray(a):return '#[\n'+',\n'.join('  #['+', '.join(map(str,row))+']' for row in a)+'\n]'
s+=f'\ndef table : T := {leanarray(S)}\ndef smallTable : T := {leanarray(U)}\n'
s+=f'''def V (k r : ℕ) : ℕ := (smallTable[k]?.getD #[])[r]?.getD 0
lemma v_eq_fin : ∀ k : Fin {2*B+5}, ∀ r : Fin {M}, V k.val r.val = U {B} table k.val r.val := by decide +kernel
lemma v_eq {{k r : ℕ}} (hk : k ≤ {2*B+4}) (hr : r < {M}) : V k r = U {B} table k r :=
  v_eq_fin ⟨k,by omega⟩ ⟨r,hr⟩

def checkRowPair (A B C : Array ℕ) (r s : ℕ) : Bool :=
  let a := A[r]?.getD 0
  let b := B[s]?.getD 0
  if a=0 ∨ b=0 then true else
  decide (a+b ≤ C[(r+s)%{M}]?.getD 0) &&
  decide (a*b ≤ C[(r*s)%{M}]?.getD 0)

def checkCosts (a b : ℕ) : Bool :=
  let A := smallTable[a]?.getD #[]
  let B := smallTable[b]?.getD #[]
  let C := smallTable[a+b]?.getD #[]
  (List.range {M}).all fun r => (List.range {M}).all fun s => checkRowPair A B C r s

def checkA (a : ℕ) : Bool := (List.range {B+3}).all fun b => if a≤b then checkCosts a b else true

lemma checkCosts_sound {{a b : ℕ}} (hc : checkCosts a b = true) {{r s : ℕ}}
    (hab : a+b ≤ {2*B+4}) (hr : r<{M}) (hs : s<{M})
    (h₁ : 0<U {B} table a r) (h₂ : 0<U {B} table b s) :
      U {B} table a r + U {B} table b s ≤ U {B} table (a+b) ((r+s)%{M}) ∧
      U {B} table a r * U {B} table b s ≤ U {B} table (a+b) ((r*s)%{M}) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc r (List.mem_range.mpr hr)) s (List.mem_range.mpr hs)
  change (if V a r=0 ∨ V b s=0 then true else
    decide (V a r+V b s ≤ V (a+b) ((r+s)%{M})) && decide (V a r*V b s ≤ V (a+b) ((r*s)%{M}))) = true at h
  rw [v_eq (by omega) hr,v_eq (by omega) hs,v_eq hab (by omega),v_eq hab (by omega)] at h
  simp only [if_neg (show ¬ (U {B} table a r=0 ∨ U {B} table b s=0) by omega),Bool.and_eq_true,decide_eq_true_eq] at h
  exact h
'''
# Split even further: verify each a,b block individually only if needed. Start per-a.
for a in range(B+3):s+=f'\nset_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma ca{a} : checkA {a} = true := by decide +kernel\n'
s+=f'\nlemma allA : ∀ a ≤ {B+2}, checkA a = true := by\n  intro a ha\n  interval_cases a\n'+''.join(f'  · exact ca{a}\n' for a in range(B+3))
s+=f'''\nlemma finite_closure : Small {M} {B} table := by
  intro a b r s hab hb hr hs h₁ h₂
  have h := List.all_eq_true.mp (allA a (by omega)) b (List.mem_range.mpr (by omega))
  rw [if_pos hab] at h
  exact checkCosts_sound h (by omega) hr hs h₁ h₂

theorem bound27 {{n k : ℕ}} (h : Reachable n k) : n ≤ U {B} table k (n%{M}) :=
  bound finite_closure (by decide) (by decide) h
#print axioms bound27
end PeriodicMod
'''
(p/f'lean/Periodic27B{B}.lean').write_text(s);print('bytes',len(s.encode()))

"""Generate a fully kernel-checkable periodic modular envelope using packed cyclic checks."""
from pathlib import Path
import json,sys,re
p=Path('intcomplexity');m,B=map(int,sys.argv[1:3]);e=0;q=m
while q%3==0:q//=3;e+=1
assert q==1
D=json.load(open(p/f'periodic-{m}-{B}.json'));S=D['small']+D['C'];s='import Mathlib.Tactic\n'
for f in ['GroupedMod.lean','PeriodicMasked.lean']:
 t=(p/'lean'/f).read_text();s+='\n'.join(l for l in t.splitlines() if not l.startswith('import ') and not l.startswith('#print'))+'\n'
s+='\nnamespace PackedPeriodic\nopen PackedBounds CyclicThree GroupedMod PeriodicMasked\n'
if m>=81:
 for i,row in enumerate(S):s+=f'set_option maxRecDepth 24000 in\ndef tr{i} : Array Nat := #['+', '.join(map(str,row))+']\n'
 s+='def table : PeriodicMasked.T := #['+', '.join(f'tr{i}' for i in range(len(S)))+']\n'
else:s+='def table : PeriodicMasked.T := #[\n'+',\n'.join('  #['+', '.join(map(str,row))+']' for row in S)+'\n]\n'
loc={0:(0,0)}
for v in range(e):
 for j in range(2*3**(e-v-1)):loc[3**v*pow(2,j,3**(e-v))]=(v,j)
assert len(loc)==m
s+=f'set_option maxRecDepth 24000 in\ndef reps : Array (Nat×Nat) := #['+', '.join(f'({loc[r][0]},{loc[r][1]})' for r in range(m))+']\n'
s+=f'''set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
lemma rep_checked : ∀ r : Fin {m}, r.val≠0 →
    let z := reps[r.val]?.getD (0,0)
    z.1<{e} ∧ z.2<groupLen {e} z.1 ∧ residue {e} z.1 z.2=r.val := by decide +kernel
lemma covers : Covers {e} := by
  intro r hr hn
  have hh := rep_checked ⟨r,hr⟩ hn
  exact ⟨_,hh.1,_,hh.2.1,hh.2.2⟩
lemma periods : Periods {e} := by
  intro v hv
  have h : ∀ i : Fin {e}, 2^(groupLen {e} i.val)%3^({e}-i.val)=1 := by decide +kernel
  exact h ⟨v,hv⟩
set_option maxRecDepth 24000 in
lemma table_size : ∀ i : Fin {B+3}, (table[i.val]?.getD #[]).size={m} := by decide +kernel
lemma idx_lt (k : ℕ) : idx {B} k < {B+3} := by unfold idx; split <;> omega

def row (k : ℕ) : List ℕ :=
  (table[idx {B} k]?.getD #[]).toList.map (fun x => 3^((k-{B})/3)*x)
lemma row_len (k : ℕ) : (row k).length={m} := by
  simp only [row,List.length_map,Array.length_toList]
  exact table_size ⟨idx {B} k,idx_lt k⟩
lemma row_get (k r : ℕ) (hr : r<{m}) : (row k)[r]'(by rwa [row_len]) = U {B} table k r := by
  simp only [row,List.getElem_map,Array.getElem_toList,U]
  have hidx : r < (table[idx {B} k]?.getD #[]).size := by rw [table_size ⟨idx {B} k,idx_lt k⟩]; exact hr
  have hh := Array.getElem?_eq_getElem hidx
  rw [hh,Option.getD_some]

def maskedRow (a b : ℕ) : List ℕ :=
  if {B+3}≤a+b ∧ 3≤a then
    (row a).zipWith (fun x y => if x≤3*y then 0 else x) (row (a-3))
  else row a
lemma masked_len (a b : ℕ) : (maskedRow a b).length={m} := by
  unfold maskedRow
  split <;> simp [row_len]
lemma masked_get (a b r : ℕ) (hr : r<{m}) (hd : ¬dominated {B} table a b r) :
    (maskedRow a b)[r]'(by rwa [masked_len]) = U {B} table a r := by
  unfold maskedRow
  split
  · rename_i h
    rw [List.getElem_zipWith]
    rw [row_get a r hr,row_get (a-3) r hr]
    have hn : ¬ U {B} table a r≤3*U {B} table (a-3) r := fun H => hd ⟨h.1,h.2,H⟩
    rw [if_neg hn]
  · exact row_get a r hr

def checkCosts (a b : ℕ) : Bool :=
  let A:=maskedRow a b
  let B:=maskedRow b a
  let C:=row (a+b)
  addCheck 64 A B C && groupCheck 64 {e} A B C

def checkA (a : ℕ) : Bool := (List.range {B+3}).all fun b => if a≤b then checkCosts a b else true

lemma checkCosts_sound {{a b r s : ℕ}} (hc : checkCosts a b = true)
  (hr : r<{m}) (hs : s<{m}) (h₁ : 0<U {B} table a r) (h₂ : 0<U {B} table b s)
  (hd₁ : ¬dominated {B} table a b r) (hd₂ : ¬dominated {B} table b a s) :
  U {B} table a r+U {B} table b s≤U {B} table (a+b) ((r+s)%{m}) ∧
  U {B} table a r*U {B} table b s≤U {B} table (a+b) ((r*s)%{m}) := by
  simp only [checkCosts,Bool.and_eq_true] at hc
  let A:=maskedRow a b
  let B:=maskedRow b a
  let C:=row (a+b)
  have hA : r<A.length := by dsimp [A]; rwa [masked_len]
  have hB : s<B.length := by dsimp [B]; rwa [masked_len]
  have hC : 0<C.length := by dsimp [C]; rw [row_len]; decide
  have hAr : A[r]=U {B} table a r := masked_get a b r hr hd₁
  have hBs : B[s]=U {B} table b s := masked_get b a s hs hd₂
  have ha := addCheck_sound hc.1 hA hB hC (by rw [hAr]; exact h₁) (by rw [hBs]; exact h₂)
  have hm := groupCheck_sound covers periods hc.2 hA hB hC
  have hLen : C.length={m} := row_len (a+b)
  have hCa : C[(r+s)%C.length]'(Nat.mod_lt _ hC)=U {B} table (a+b) ((r+s)%{m}) := by
    have hh := row_get (a+b) ((r+s)%{m}) (by omega)
    refine ?_.trans hh
    congr 1
  have hCm : C[(r*s)%C.length]'(Nat.mod_lt _ hC)=U {B} table (a+b) ((r*s)%{m}) := by
    have hh := row_get (a+b) ((r*s)%{m}) (by omega)
    refine ?_.trans hh
    congr 1
  change A[r]+B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) at ha
  change A[r]*B[s]≤C[(r*s)%C.length]'(Nat.mod_lt _ hC) at hm
  rw [hAr,hBs,hCa] at ha
  rw [hAr,hBs,hCm] at hm
  exact ⟨ha,hm⟩
'''
# Fix dependent calc rather than ?_.trans during generation.
s=s.replace('    refine ?_.trans hh\n    congr 1','    refine Eq.trans ?_ hh\n    congr 1\n    rw [hLen]')
# Isolate each cost pair for bigger moduli: no giant single kernel reduction.
if m>=81:
 for a in range(B+3):
  for b in range(a,B+3):s+=f'\nset_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma cb{a}_{b} : checkCosts {a} {b}=true := by decide +kernel\n'
  s+=f'#check cb{a}_{B+2}\n'
 s+=f'\nlemma allCosts : ∀ a b, a≤b → b≤{B+2} → checkCosts a b=true := by\n  intro a b ha hb\n  interval_cases a\n'
 for a in range(B+3):
  s+='  · interval_cases b\n'+''.join(f'    · exact cb{a}_{b}\n' for b in range(a,B+3))
else:
 for a in range(B+3):s+=f'\nset_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma ca{a} : checkA {a}=true := by decide +kernel\n'
 s+=f'\nlemma allA : ∀ a≤{B+2}, checkA a=true := by\n  intro a ha\n  interval_cases a\n'+''.join(f'  · exact ca{a}\n' for a in range(B+3))
 s+=f'\nlemma allCosts : ∀ a b, a≤b → b≤{B+2} → checkCosts a b=true := by\n  intro a b hab hb\n  have h := List.all_eq_true.mp (allA a (by omega)) b (List.mem_range.mpr (by omega))\n  rwa [if_pos hab] at h\n'
s+=f'''\nlemma small : PeriodicMasked.Small {m} {B} table := by
  intro a b r s hab hb hr hs h₁ h₂ hd₁ hd₂
  exact checkCosts_sound (allCosts a b hab hb) hr hs h₁ h₂ hd₁ hd₂

theorem bound {{n k : ℕ}} (h : PeriodicMasked.Reachable n k) : n≤U {B} table k (n%{m}) :=
  PeriodicMasked.bound small (by decide) (by decide) h
#print axioms bound
end PackedPeriodic
'''
# Local diagnostics show actual progress; do not include in submission.
s=re.sub(r'^(lemma ca(\d+) :.*)$',lambda x:x[0]+'\n#check ca'+x[2],s,flags=re.M)
(p/f'lean/PackedPeriodic{m}B{B}.lean').write_text(s);print('bytes',len(s.encode()))

"""Generate finite concrete data/proof wrapper from short certificate.
No native_decide/sorry. Conditional on published V6(14)>=24.
"""
import json
from projection_bound import add,below
D=json.load(open('runnerup-short-certificate.json'));P=tuple(D['P']);Q=tuple(D['Q'])
L=[]
def out(s):L.append(s)
def mask(P):return '['+', '.join(map(str,P))+']'
def rel(name,P):out(f'abbrev {name} : Fin {len(P)} → Fin {len(P)} → Prop := rel {mask(P)}')
def perm(name,p):
 n=len(p)
 out(f'def {name}Fun (i : Fin {n}) : Fin {n} := ⟨({mask(p)} : List Nat)[i.val]?.getD 0, by\n    have h : ∀j : Fin {n}, ({mask(p)} : List Nat)[j.val]?.getD 0 < {n} := by decide\n    exact h i⟩')
 out(f'noncomputable def {name} : Equiv.Perm (Fin {n}) := Equiv.ofBijective {name}Fun (by constructor <;> decide)')
out('''import SymmetricOpening
namespace SelectionProjection.Runnerup
-- All finite relation facts are ordinary kernel decide, not native_decide.
abbrev rel {n:ℕ} (masks : List Nat) (i j : Fin n) : Prop :=
  (masks[i.val]?.getD 0).testBit j.val = true
instance {n:ℕ} (masks:List Nat) : DecidableRel (rel (n:=n) masks) :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem close_imp {n:ℕ} (P Q : Fin n→Fin n→Prop) (x y : Fin n)
    (h : ∀i j,Q i j→P i j∨((i=x∨P i x)∧(j=y∨P y j)))
    (v:Fin n→ℕ) (hP:∀i j,P i j→v i<v j) (hxy:v x<v y):
    ∀i j,Q i j→v i<v j := by
  intro i j hij
  rcases h i j hij with h0|⟨hl,hr⟩
  · exact hP _ _ h0
  · have h1:v i≤v x:=by rcases hl with rfl|hl;exact le_rfl;exact le_of_lt (hP _ _ hl)
    have h2:v y≤v j:=by rcases hr with rfl|hr;exact le_rfl;exact le_of_lt (hP _ _ hr)
    omega
''')
state=(0,)*14;rel('S0',state)
for i,s in enumerate(D['steps'],1):
 x,y=s['pair'];A=add(state,x,y);B=add(state,y,x)
 rel(f'S{i}',A);rel(f'B{i}',B);perm(f'F{i}',s['perm']);state=A
 # Explicitly unfold Fin equiv function in hAB; Decidable after classical?
 out(f'''theorem step{i} (h : ¬∃t:Tree 14,selectsWithin t S{i-1} 5 {24-i}) :
    ¬∃t:Tree 14,selectsWithin t S{i} 5 {23-i} := by
  apply symmetric_opening_lower S{i-1} S{i} B{i} {x} {y} (by decide) F{i} 5 {23-i} _ _ _ h
  · change ∀a b,S{i} a b→B{i} (F{i}Fun a) (F{i}Fun b)
    decide
  · exact close_imp S{i-1} S{i} {x} {y} (by decide)
  · exact close_imp S{i-1} B{i} {y} {x} (by decide)
''')
rel('Projected',Q);perm('FProjected',D['projection_perm'])
out('''theorem projectedHard (h:¬∃t:Tree 14,selectsWithin t S0 5 23):
    ¬∃t:Tree 14,selectsWithin t Projected 5 13 := by
  have h10:=step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 h)))))))))
  rintro ⟨t,ht⟩
  apply h10
  refine ⟨t.rename FProjected,selectsWithin_rename t FProjected Projected S10 5 13 ?_ ht⟩
  change ∀i j,Projected i j→S10 (FProjectedFun i) (FProjectedFun j)
  decide
''')
rel('Parent',P)
# extension z topological values sorted by predecessor count
B=below(P);order=sorted(range(15),key=lambda i:B[i].bit_count());z=[order.index(i) for i in range(15)]
out(f'def z (i:Fin 15) : Nat := ({mask(z)} : List Nat)[i.val]?.getD 0')
out('''
def keep (i:Fin 15) : Option (Fin 14) :=
  if h:i.val=1 then none else some ⟨if i.val=0 then 0 else i.val-1,by have hi := i.isLt; split <;> omega⟩
def embed (j:Fin 14) : Fin 15 :=
  ⟨if j.val=0 then 0 else j.val+1,by have hj := j.isLt; split <;> omega⟩
def cut : Cut 15 14 where
  D := {1}
  U := ∅
  keep := keep
  embed := embed
  disjoint := by decide
  retained := by decide
  ret := by decide
  back := by decide
  card := by decide

/-- Conditional only on the published lower bound for V6(14).
The constrained 15-key state remaining after the 15-comparison
runner-up opening cannot have a height-13 decision tree. -/
theorem runnerupHard (h:¬∃t:Tree 14,selectsWithin t S0 5 23):
    ¬∃t:Tree 15,selectsWithin t Parent 6 13 := by
  rintro ⟨t,ht⟩
  apply projectedHard h
  refine ⟨t.project cut.keep 0 (cut.fixed z),?_⟩
  have hp:=Cut.adversarial_projection cut Parent Projected t z (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 13 (by decide) (by decide)
    ∅ ∅ (by decide) (by decide) (by decide) (by decide) 0 ht
  exact hp
#print axioms runnerupHard
end SelectionProjection.Runnerup
''')
Path=None
open('RunnerupShort.lean','w').write('\n'.join(L))

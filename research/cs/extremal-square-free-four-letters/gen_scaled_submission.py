from pathlib import Path
import re
m=Path('MissingBigramsCore.lean').read_text()
c=Path('ScaledCore.lean').read_text()
d=Path('ScaledDirectCore.lean').read_text()
b=Path('BridgeScaled.lean').read_text()
def cut(s,a,z):return s[s.index(a):s.index(z,s.index(a))]
get=cut(m,'theorem ins_get','def SFIdx')
fresh=cut(m,'theorem append_fresh','theorem ins_prefix_get')
core=cut(c,'theorem scaled_reduction','end SadieScaledCore')
direct=cut(d,'theorem exI','end SadieScaledDirect')
bridge=cut(b,'lemma sq_iff','end SadieScaledBridge')
SF='(fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)'
SFgen=SF.replace('List (Fin 4)','List α')
W='(fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?)'
E='(fun (w : List (Fin 4)) => ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l : Nat, ¬ Witness w p l)'
S='(fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ Witness w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ Witness w q l))'
D='(fun (w : List (Fin 4)) => ∀ B (p q : Nat × Fin 4), p ≠ q → p.1 ≤ B → q.1 ≤ B → p.1 ≤ w.length → q.1 ≤ w.length → ∀ lp lq, 2*B+1 ≤ lp → 2*B+1 ≤ lq → Witness w p lp → Witness w q lq → 4*(B+1)+2*B ≤ w.length+1)'
def expand(s):
 for x,y in [('SFIdx',SFgen),('SF',SF),('Ext',E),('Scaled',S),('DoublingTwo',D),('Witness',W)]:
  s=re.sub(r'\b'+x+r'\b',lambda _:y,s)
 return s.replace('SadieSquareFree.append_fresh','append_fresh').replace('SadieScaledDirect.scaled_insertion','scaled_insertion')
h=cut(bridge,'    (H : ∀ B : ℕ,',' :\n    ∀ w')
h=h[h.index('∀ B'):];h=h[:-1] # remove last closing binder parenthesis
# Same scaled-prefix *conclusion*, divided into two meaningful initial structural cases.
h1=h.replace('SquareFree w →','SquareFree w → w[0]? ≠ w[2]? →',1)
h2=h.replace('SquareFree w →','SquareFree w → w[0]? = w[2]? →',1)
header='''import OMAStatements.S_extremal_square_free_four_letters

/-!
Reduction to two short-safe insertion choices in a scale-proportional prefix.
The two cases separate the distinct-letter and palindromic opening.
The elementary two-witness argument specializes the accepted left_end lemma by @nlhoahiep
(PR359333), with no additional axioms or native evaluation.
-/
namespace OMA.R_extremal_square_free_four_letters_R2
open OMA.S_extremal_square_free_four_letters (SquareFree)
'''
end='''
theorem main : H1 → H2 → type_of% @OMA.S_extremal_square_free_four_letters.main := by
  intro h1 h2
  apply completeIfScaled
  intro B hb w hw hn
  by_cases h : w[0]? = w[2]?
  · exact h2 B hb w hw h hn
  · exact h1 B hb w hw h hn
end OMA.R_extremal_square_free_four_letters_R2
'''
out=header+'\ndef H1 : Prop := '+h1+'\n\ndef H2 : Prop := '+h2+'\n\n'+expand(get+fresh+core+direct+bridge)+end
out=out.replace('j+1<i+l','j + 1 < i + l').replace("j+1<i'+l'","j + 1 < i' + l'").replace('?=','? = ')
Path('ScaledSubmissionR2.lean').write_text(out)
print('H1/H2 chars',len(h1),len(h2),'file bytes',len(out.encode()))

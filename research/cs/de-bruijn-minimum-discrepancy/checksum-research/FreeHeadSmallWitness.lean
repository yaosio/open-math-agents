import FreeHeadCriterion
import Mathlib.Tactic
namespace FreeHeadSmallWitness
open GenericFree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem embed_free {m l K:Nat} {s:Word m K} {t:Word l K}
    (hf:Free s) (f:Fin m→Fin l) (hm:StrictMono f) (h:∀ i,s i=t (f i)):Free t:=by
  intro a ha
  have H:Missing s a:=fun i H=>ha (f i) ((h i).symm.trans H)
  obtain ⟨i,j,hi,h1,h2⟩:=hf a H
  exact ⟨f i,f j,hm hi,(h i).symm.trans h1,(h j).symm.trans h2⟩

theorem head_embed_free {m l K:Nat} {s:Word m K} {t:Word l K}
    (f:Fin m→Fin l) (hm:StrictMono f) (h:∀ i,s i=t (f i))
    {b:Fin (K+1)} (hf:Free (Fin.cons b s)):
    Free (Fin.cons b t):=by
  let g:Fin (m+1)→Fin (l+1):=Fin.cons 0 (fun i=>(f i).succ)
  apply embed_free hf g
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · intro e;exact False.elim (lt_irrefl _ e)
    · intro _;change 0<(f j).val+1;omega
    · intro H;exact False.elim (Nat.not_lt_zero _ H)
    · intro hij
      exact Fin.succ_lt_succ_iff.mpr (hm (Fin.succ_lt_succ_iff.mp hij))
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact h j

def hasPair {m:Nat} (w:Word m 4):Prop:=
  ∃ i j,w i-w j=2∨w i-w j=3
def runs {m:Nat} (w:Word (m+1) 4):Prop:=
  ∀ i:Fin m,w i.castSucc≠w i.succ

/-- Finite local rule, 625 possible four-symbol words. The run
condition and one nonadjacent pair imply a head repair. -/
theorem four : ∀ w:Word 4 4, runs w→hasPair w→∃ b:Fin 5,Free (Fin.cons b w):=by
  unfold runs hasPair GenericFree.Free GenericFree.Missing GenericFree.Witness
  decide

/-- The analogous rule for five-symbol subsequences. -/
theorem five : ∀ w:Word 5 4, runs w→hasPair w→∃ b:Fin 5,Free (Fin.cons b w):=by
  unfold runs hasPair GenericFree.Free GenericFree.Missing GenericFree.Witness
  decide

end FreeHeadSmallWitness
#print axioms FreeHeadSmallWitness.four
#print axioms FreeHeadSmallWitness.five

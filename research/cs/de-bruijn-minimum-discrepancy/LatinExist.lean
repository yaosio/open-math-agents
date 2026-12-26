import N2Latins
import IsoCore
import CyclicOrder
namespace LatinExist
open LatinProlong IsoCore

def HaveLatin (A : Type) : Prop :=
  ∃ (L:A→A→A) (t:A→A), Latin L ∧ Bij t ∧ Bij (fun a=>L a (t a))

theorem odd_have (m:Nat) (h:m%2=1) : HaveLatin (Fin m) := by
  refine ⟨N2Latins.base h,id,N2Latins.base_latin h,⟨fun _ _ H=>H,fun x=>⟨x,rfl⟩⟩,?_⟩
  have E : (fun a=>N2Latins.base h a (id a))=id := by
    funext a; exact CyclicLatin.idempotent_diag h a
  rw [E]
  exact ⟨fun _ _ H=>H,fun x=>⟨x,rfl⟩⟩

theorem transport_have {A B : Type} (e:Iso A B) (h:HaveLatin A) : HaveLatin B := by
  obtain ⟨L,t,hL,ht,hc⟩ := h
  exact ⟨transportLatin e L,conj e t,transportLatin_valid e L hL,conjBij e t ht,
    transport_transversal e L t hc⟩

theorem even_have (n:Nat) (h:n%2=1) (hn:1<n) : HaveLatin (Fin (n+1)) := by
  apply transport_have (optionFin n)
  exact ⟨N2Latins.first h,N2Latins.shift hn,N2Latins.first_latin h,
    lift_bij _ (CyclicLatin.latin_add_col _),N2Latins.first_transversal h hn⟩

theorem have_latin (m:Nat) (hm:3≤m) : HaveLatin (Fin m) := by
  by_cases h:m%2=1
  · exact odd_have m h
  · cases m with
    | zero => omega
    | succ n =>
      apply even_have n
      · omega
      · omega

theorem exists_alternating (m:Nat) (hm:3≤m) : Nonempty (PathDouble.AlternatingRows (Fin m)) := by
  obtain ⟨L,t,hL,ht,hc⟩ := have_latin m hm
  exact ⟨BuildAlternating.build (CyclicOrder.build m (by omega)) L hL t ht hc⟩

end LatinExist

#print axioms LatinExist.have_latin
#print axioms LatinExist.exists_alternating

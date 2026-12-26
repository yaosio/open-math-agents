import Mathlib.Tactic
namespace GenericMarkerPhase
variable {G:Type*} [AddCommGroup G]

def Marked {n:Nat} (s:Fin (n+1)→G) (mark inc:G) : Prop :=
    s 0=mark ∧ (∀ i,i≠0→s i≠mark ∧ s i≠mark+inc) ∧
    ∀ i,i≠0→∃ j,j≠i ∧ s j=s i

/-- Cyclic cut, add the increment to the part moved from the front
    to the back, then translate every letter by q. -/
def phase {n:Nat} (s:Fin (n+1)→G) (r:Nat) (hr:r<n+1) (inc q:G) :
    Fin (n+1)→G := fun i =>
      if h:i.val+r<n+1 then s ⟨i.val+r,h⟩+q
      else s ⟨i.val+r-(n+1),by have :=i.isLt;omega⟩+inc+q

/-- Unique-marker canonical phase lemma. It applies to every additive
    commutative group, word length, translation and increment, not only
    a five-letter alphabet. -/
theorem marker_phase_unique {n:Nat} {s:Fin (n+1)→G} {mark inc:G}
    (hs:Marked s mark inc) (r:Nat) (hr:r<n+1) (q:G)
    (ht:Marked (phase s r hr inc q) mark inc) :
    r=0 ∧ q=0 := by
  let t:=phase s r hr inc q
  have Hhead:t 0=mark:=ht.1
  change (if h:(0:Fin (n+1)).val+r<n+1 then s ⟨(0:Fin (n+1)).val+r,h⟩+q
    else s ⟨(0:Fin (n+1)).val+r-(n+1),by omega⟩+inc+q)=mark at Hhead
  rw [dif_pos (by simpa using hr)] at Hhead
  have Head:s ⟨r,hr⟩+q=mark:=by simpa using Hhead
  by_cases R:r=0
  · subst r
    change s 0+q=mark at Head
    rw [hs.1] at Head
    exact ⟨rfl,add_left_cancel (show mark+q=mark+0 by simpa using Head)⟩
  · let i:Fin (n+1):=⟨r,hr⟩
    have hi:i≠0:=fun E=>R (congrArg Fin.val E)
    obtain ⟨j,hj,hji⟩:=hs.2.2 i hi
    have hne:j.val≠r:=fun E=>hj (Fin.ext E)
    by_cases hgt:r<j.val
    · let p:Fin (n+1):=⟨j.val-r,by have :=j.isLt;omega⟩
      have hp:p≠0:=fun E=>by have V:=congrArg Fin.val E;change j.val-r=0 at V;omega
      have H:t p=mark:=by
        unfold t phase
        rw [dif_pos (by have :=j.isLt;change j.val-r+r<n+1;omega)]
        have E:(⟨p.val+r,by have :=j.isLt;change j.val-r+r<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val-r+r=j.val;omega)
        rw [E,hji]
        exact Head
      exact False.elim ((ht.2.1 p hp).1 H)
    · let p:Fin (n+1):=⟨j.val+(n+1)-r,by omega⟩
      have hp:p≠0:=fun E=>by have V:=congrArg Fin.val E;change j.val+(n+1)-r=0 at V;omega
      have H:t p=mark+inc:=by
        unfold t phase
        rw [dif_neg (by change ¬j.val+(n+1)-r+r<n+1;omega)]
        have E:(⟨p.val+r-(n+1),by have :=j.isLt;change j.val+(n+1)-r+r-(n+1)<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val+(n+1)-r+r-(n+1)=j.val;omega)
        rw [E,hji]
        calc
          s i+inc+q=s i+q+inc:=by abel
          _=mark+inc:=by rw [Head]
      exact False.elim ((ht.2.1 p hp).2 H)
end GenericMarkerPhase
#print axioms GenericMarkerPhase.marker_phase_unique

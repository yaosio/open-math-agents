import QuaternarySort
import QuaternaryColorAssign
namespace QuaternaryNormalize
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryGreedy QuaternaryExtension QuaternaryMarker QuaternaryMarkerUnique QuaternaryEditReach QuaternarySort QuaternaryColorAssign QuaternaryFixed
set_option maxHeartbeats 0

def right {n:Nat} (i:Fin (n+1)) (h:i.val<n):Fin (n+1):=⟨i.val+1,by omega⟩

def firstMarker {n:Nat} (s:State n) (i:Fin (n+1)) (h:i.val<n):State n:=
  changeAt s (right i h) 1

def secondMarker {n:Nat} (s:State n) (i:Fin (n+1)) (h:i.val<n):State n:=
  changeAt (firstMarker s i h) i 1

theorem right_ne {n:Nat} (i:Fin (n+1)) (h:i.val<n):right i h≠i:=by
  intro E;have V:=congrArg Fin.val E;change i.val+1=i.val at V;omega

theorem right_notlast {n:Nat} {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i):
    (right i A.lt).val<n := by
  by_contra! H
  have E:right i A.lt=Fin.last n:=by apply Fin.ext;change i.val+1=n;change n ≤ i.val+1 at H;have J:=A.lt;omega
  have V:=A.one
  change s (right i A.lt)=1 at V
  rw [E,hs.2.1] at V
  contradiction

theorem before_right {n:Nat} (i:Fin (n+1)) (h:i.val<n) : before (right i h)=i := by
  apply Fin.ext;simp [before,right]

theorem first_mark {n:Nat} {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i) :
    Mark (firstMarker s i A.lt) (right i A.lt) := by
  have H:=right_notlast hs A
  have J:Fin.last n≠right i A.lt:=by intro E;have V:=congrArg Fin.val E;simp at V;omega
  refine ⟨fun E=>by have V:=congrArg Fin.val E;change i.val+1=0 at V;omega,?_,?_,?_⟩
  · simp [firstMarker,changeAt,J,hs.2.1]
  · have E:s (right i A.lt)=1:=A.one
    simp [firstMarker,changeAt,E]
  · intro j hj
    simpa [firstMarker,changeAt,hj] using hs.1 j

theorem second_mark {n:Nat} {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i) :
    Mark (secondMarker s i A.lt) (right i A.lt) := by
  have H:=first_mark hs A
  have Hi:Fin.last n≠i:=by intro E;have V:=congrArg Fin.val E;simp at V;have J:=A.lt;omega
  refine ⟨H.1,?_,?_,?_⟩
  · simpa [secondMarker,changeAt,Hi] using H.2.1
  · simpa [secondMarker,changeAt,right_ne] using H.2.2.1
  · intro j hj
    by_cases E:j=i
    · subst j
      have E:firstMarker s i A.lt i=0:=by simp [firstMarker,changeAt,(right_ne i A.lt).symm,A.zero]
      simp [secondMarker,changeAt,E]
    · simpa [secondMarker,changeAt,E] using H.2.2.2 j hj

theorem first_color {n:Nat} {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i) :
    markColor (firstMarker s i A.lt) (right i A.lt)=2 := by
  classical
  unfold markColor
  split
  · rfl
  · rw [before_right]
    simp [firstMarker,changeAt,(right_ne i A.lt).symm,A.zero]

theorem second_color {n:Nat} {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i)
    (H:¬dense (secondMarker s i A.lt)) :
    markColor (secondMarker s i A.lt) (right i A.lt)=1 := by
  classical
  unfold markColor
  rw [if_neg H,before_right]
  simp [secondMarker,firstMarker,changeAt,(right_ne i A.lt).symm,A.zero]

theorem third_word {n:Nat} {s:State n} {i:Fin (n+1)} (A:Adj s i) :
    changeAt (secondMarker s i A.lt) (right i A.lt) 2=swap01 s i := by
  funext j
  have E:j=right i A.lt↔j.val=i.val+1 := by
    constructor
    · intro H;rw [H];rfl
    · intro H;apply Fin.ext;exact H
  by_cases H:j=i
  · subst j
    simp [changeAt,secondMarker,firstMarker,swap01,(right_ne i A.lt).symm,A.zero]
  · by_cases H2:j=right i A.lt
    · subst j
      have H3:(right i A.lt).val=i.val+1:=rfl
      have H4:s (right i A.lt)=1:=A.one
      simp [changeAt,secondMarker,firstMarker,swap01,right_ne,H3,H4]
    · have K:j.val≠i.val+1:=fun h=>H2 (E.2 h)
      simp [changeAt,secondMarker,firstMarker,swap01,H,H2,K]

theorem change_reverse {n:Nat} (s:State n) (i:Fin (n+1)) (e:Fin 4):
    changeAt (changeAt s i e) i (-e)=s := by
  funext j
  by_cases H:j=i <;> simp [changeAt,H]

theorem reverse_reach {n:Nat} {D:CoreSpec n} {d:State n→Fin 4}
    (hd:∀ s∉D.core,d (F n s)=d s)
    {s:State n} {i:Fin (n+1)} {e:Fin 4}
    (hs:s∉D.core) (ht:changeAt s i e∉D.core)
    (H:d s-d (changeAt s i e)=e) (R:Reach D d (changeAt s i e)) :
    Reach D d s := by
  have E:changeAt (changeAt s i e) i (-e)=s:=change_reverse s i e
  have J:d (changeAt s i e)-d s=-e:=by
    calc d (changeAt s i e)-d s=-(d s-d (changeAt s i e)):=by abel
         _=-e:=by rw [H]
  have K:changeAt (changeAt s i e) i (-e)∉D.core:=by rw [E];exact hs
  have L:d (changeAt s i e)-d (changeAt (changeAt s i e) i (-e))=-e:=by rw [E];exact J
  have O:=reach_change hd ht K L R
  rwa [E] at O

theorem normalization_step {n:Nat} {D:CoreSpec n} {Extra:State n→Fin 4→Prop} (C:Consistent D Extra)
    {s:State n} {i:Fin (n+1)} (hs:BinaryRep s) (A:Adj s i)
    (hS:s∉D.core) (h1:firstMarker s i A.lt∉D.core) (h2:secondMarker s i A.lt∉D.core)
    (hZ:swap01 s i∉D.core) (hD:¬dense (secondMarker s i A.lt))
    (R:Reach D (color D Extra) (swap01 s i)) : Reach D (color D Extra) s := by
  let d:=color D Extra
  have hd:=color_stable C
  have Cs:d s=3:=color_spec C hS ⟨s,SameCycle.rfl,Or.inl ⟨hs,rfl⟩⟩
  have Cz:d (swap01 s i)=3:=color_spec C hZ ⟨_,SameCycle.rfl,Or.inl ⟨swap_rep hs A,rfl⟩⟩
  have Cx:d (firstMarker s i A.lt)=2:=color_spec C h1 ⟨_,SameCycle.rfl,Or.inr (Or.inl ⟨_,first_mark hs A,(first_color hs A).symm⟩)⟩
  have Cy:d (secondMarker s i A.lt)=1:=color_spec C h2 ⟨_,SameCycle.rfl,Or.inr (Or.inl ⟨_,second_mark hs A,(second_color hs A hD).symm⟩)⟩
  have E:=third_word A
  rw [←E] at hZ Cz R
  have Ry:Reach D d (secondMarker s i A.lt):=reverse_reach hd h2 hZ (by change d (secondMarker s i A.lt)-d (changeAt (secondMarker s i A.lt) (right i A.lt) 2)=2;rw [Cy,Cz];decide) R
  change Reach D d (changeAt (firstMarker s i A.lt) i 1) at Ry
  have Rx:Reach D d (firstMarker s i A.lt):=reverse_reach hd h1 h2 (by change d (firstMarker s i A.lt)-d (secondMarker s i A.lt)=1;rw [Cx,Cy];decide) Ry
  change Reach D d (changeAt s (right i A.lt) 1) at Rx
  exact reverse_reach hd hS h1 (by change d s-d (firstMarker s i A.lt)=1;rw [Cs,Cx];decide) Rx

end QuaternaryNormalize
#print axioms QuaternaryNormalize.normalization_step

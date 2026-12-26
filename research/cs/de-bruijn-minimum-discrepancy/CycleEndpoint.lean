import SystemBridge
import IsoCore
import LatinExist
import CyclicLatin

namespace CycleEndpoint
open PathDouble IsoCore LatinProlong SystemBridge

theorem cyclic_transport {A B:Type} {m:Nat} (hm:1<m) (e:Iso A B) (f:A→A)
    (h:Cyclic m hm f) : Cyclic m hm (conj e f) := by
  obtain ⟨o,H⟩ := h
  refine ⟨compose o e,?_⟩
  intro i
  simp [compose,conj,e.left,H]

theorem cyclic_square {A:Type} {m:Nat} (hm:1<m) (ho:m%2=1) (f:A→A)
    (h:Cyclic m hm f) : Cyclic m hm (fun a=>f (f a)) := by
  obtain ⟨e,H⟩ := h
  let d : Iso (Fin m) (Fin m) := ofBij (fun a=>a+a) ⟨CyclicLatin.double_inj ho,CyclicLatin.double_surj ho⟩
  refine ⟨compose d e,?_⟩
  intro i
  change f (f (e.to (i+i)))=e.to ((CyclicOrder.next hm i)+(CyclicOrder.next hm i))
  rw [H,H]
  change e.to ((i+i)+CyclicOrder.one m hm+CyclicOrder.one m hm) = e.to ((i+CyclicOrder.one m hm)+(i+CyclicOrder.one m hm))
  rw [CyclicLatin.double_add,CyclicLatin.add_assoc]

def parityIso (m:Nat) : Iso (Fin (2*m)) (Sum (Fin m) (Fin m)) where
  to i:= if i.val%2=0 then .inl ⟨i.val/2,by have h:=i.isLt; omega⟩
      else .inr ⟨i.val/2,by have h:=i.isLt; omega⟩
  inv i:=match i with
    | .inl a=>⟨2*a.val,by have h:=a.isLt; omega⟩
    | .inr a=>⟨2*a.val+1,by have h:=a.isLt; omega⟩
  left i:=by
    by_cases h:i.val%2=0
    · simp [h]
      apply Fin.ext
      change 2*(i.val/2)=i.val
      omega
    · simp [h]
      apply Fin.ext
      change 2*(i.val/2)+1=i.val
      omega
  right i:=by
    cases i with
    | inl a =>
      have H:(2*a.val)%2=0:=by omega
      simp [H]
    | inr a =>
      have H:(2*a.val+1)%2≠0:=by omega
      simp [H]
      apply Fin.ext
      change (2*a.val+1)/2=a.val
      omega

def sumIso {A B C D:Type} (e:Iso A C) (f:Iso B D) : Iso (Sum A B) (Sum C D) where
  to a:=match a with | .inl a=>.inl (e.to a) | .inr b=>.inr (f.to b)
  inv a:=match a with | .inl a=>.inl (e.inv a) | .inr b=>.inr (f.inv b)
  left a:=by cases a <;> simp [e.left,f.left]
  right a:=by cases a <;> simp [e.right,f.right]

def parityNext (m:Nat) (hm:1<m) : Sum (Fin m) (Fin m) → Sum (Fin m) (Fin m)
  | .inl a=>.inr a
  | .inr a=>.inl (CyclicOrder.next hm a)

theorem parity_successor (m:Nat) (hm:1<m) (i:Fin (2*m)) :
    (parityIso m).to (CyclicOrder.next (by omega : 1<2*m) i) =
      parityNext m hm ((parityIso m).to i) := by
  let j:=CyclicOrder.next (by omega : 1<2*m) i
  have H : j.val=(i.val+1)%(2*m) := by rfl
  have hi:=i.isLt
  change (parityIso m).to j = parityNext m hm ((parityIso m).to i)
  by_cases h:i.val%2=0
  · have hlt:i.val+1<2*m := by omega
    rw [Nat.mod_eq_of_lt hlt] at H
    have hj:j.val%2≠0:=by omega
    simp [parityIso,h,hj,parityNext]
    omega
  · by_cases hlt:i.val+1<2*m
    · rw [Nat.mod_eq_of_lt hlt] at H
      have hj:j.val%2=0:=by omega
      have hh : i.val/2+1<m := by omega
      simp [parityIso,h,hj,parityNext]
      apply Fin.ext
      simp only [CyclicOrder.next,Fin.val_add,CyclicOrder.one]
      rw [Nat.mod_eq_of_lt hh]
      omega
    · have he:i.val+1=2*m:=by omega
      rw [he,Nat.mod_self] at H
      have hj:j.val%2=0:=by omega
      have hh:i.val/2+1=m:=by omega
      simp [parityIso,h,hj,parityNext]
      apply Fin.ext
      simp only [CyclicOrder.next,Fin.val_add,CyclicOrder.one]
      rw [hh,Nat.mod_self,H]

theorem double_cyclic {A:Type} (m:Nat) (hm:1<m) (P Q:System A)
    (h:Cyclic m hm (fun a=>Q.finish (P.finish a))) :
    Cyclic (2*m) (by omega) (doubleEnd P Q) := by
  obtain ⟨e,H⟩:=h
  let ef : Iso (Fin m) A := compose e (ofBij (fun a=>Q.finish (P.finish a))
    (comp_bij _ _ P.finish_bij Q.finish_bij))
  refine ⟨compose (parityIso m) (sumIso e ef),?_⟩
  intro i
  change doubleEnd P Q ((sumIso e ef).to ((parityIso m).to i)) =
      (sumIso e ef).to ((parityIso m).to (CyclicOrder.next (by omega : 1<2*m) i))
  rw [parity_successor m hm i]
  generalize he : (parityIso m).to i=x
  cases x with
  | inl a => rfl
  | inr a =>
    change Sum.inl (Q.finish (P.finish (e.to a)))=Sum.inl (e.to (CyclicOrder.next hm a))
    exact congrArg Sum.inl (H a)

theorem doubled {m:Nat} (hm:3≤m) (P Q:System (Fin m))
    (h:Cyclic m (by omega) (fun a=>Q.finish (P.finish a))) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish := by
  obtain ⟨R⟩ := LatinExist.exists_alternating m hm
  let e0:=sumFin m m
  have hsum: m+m=2*m:=by omega
  let e : Iso (Sum (Fin m) (Fin m)) (Fin (2*m)) := hsum ▸ e0
  let S:=relabel e (double P Q R)
  exact ⟨S,cyclic_transport (by omega) e _ (double_cyclic m (by omega) P Q h)⟩

theorem odd_double {m:Nat} (hm:3≤m) (ho:m%2=1) (P:System (Fin m))
    (h:Cyclic m (by omega) P.finish) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish :=
  doubled hm P P (cyclic_square (by omega) ho P.finish h)

end CycleEndpoint

#print axioms CycleEndpoint.double_cyclic
#print axioms CycleEndpoint.odd_double

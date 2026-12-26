import IsoCore
import CycleCut
import SystemBridge
import N2SecondTrans

namespace ReverseSystem
open PathDouble IsoCore LatinProlong CycleSplice CycleCut

theorem reverse_perm {A:Type} (l:List A): l.reverse.Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.reverse_cons]
    exact (List.perm_append_comm (l₁:=l.reverse) (l₂:=[a])).trans (List.Perm.cons a ih)

theorem reverse_chain {A:Type} (l:List A) (a b:A) :
    (a,b)∈chain l.reverse ↔ (b,a)∈chain l := by
  rw [chain_split,chain_split]
  constructor
  · intro ⟨p,q,h⟩
    refine ⟨q.reverse,p.reverse,?_⟩
    have H:=congrArg List.reverse h
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using H
  · intro ⟨p,q,h⟩
    refine ⟨q.reverse,p.reverse,?_⟩
    rw [h]
    simp [List.reverse_append,List.reverse_cons,List.append_assoc]

noncomputable def revRow {A:Type} (P:System A) (a:A) : List A :=
  (P.row ((ofBij P.finish P.finish_bij).inv a)).reverse

noncomputable def reverse {A:Type} (P:System A) : System A where
  row:=revRow P
  finish:=(ofBij P.finish P.finish_bij).inv
  start_eq:=by
    intro a
    simp [revRow,List.head?_reverse,P.finish_eq]
    exact (ofBij P.finish P.finish_bij).right a
  finish_eq:=by intro a; simp [revRow,List.getLast?_reverse,P.start_eq]
  nodup:=fun a=>(reverse_perm _).nodup_iff.mpr (P.nodup _)
  full:=fun a b=>(reverse_perm _).mem_iff.mpr (P.full _ b)
  finish_bij:=invBij (ofBij P.finish P.finish_bij)
  cover:=by
    intro a b h
    obtain ⟨i,hi,hu⟩:=unique_comp _ (ofBij P.finish P.finish_bij).inv (P.cover b a (Ne.symm h))
      (invBij (ofBij P.finish P.finish_bij))
    exact ⟨i,(reverse_chain _ a b).2 hi,fun j hj=>hu j ((reverse_chain _ a b).1 hj)⟩

theorem reversed_arc {A:Type} (P:System A) (a u v:A)
    (h:(u,v)∈chain (P.row a)) :
    (v,u)∈chain ((reverse P).row (P.finish a)) := by
  change (v,u)∈chain ((P.row ((ofBij P.finish P.finish_bij).inv (P.finish a))).reverse)
  have E:(ofBij P.finish P.finish_bij).inv (P.finish a)=a := (ofBij P.finish P.finish_bij).left a
  rw [E,reverse_chain]
  exact h

theorem exists_last_arc {m:Nat} (hm:1<m) (P:System (Fin m)) (i:Fin m) :
    ∃ u,u≠P.finish i ∧ (u,P.finish i)∈chain (P.row i) := by
  have len:=SystemBridge.row_length P i
  have h1:m-2+1<(P.row i).length := by omega
  let u:=(P.row i)[m-2]'(by omega)
  have H:=P.finish_eq i
  rw [List.getLast?_eq_getElem?] at H
  have h2 : (P.row i).length-1<(P.row i).length := by omega
  rw [List.getElem?_eq_getElem h2] at H
  have H1 := Option.some.inj H
  have HE : m-2+1=(P.row i).length-1:=by omega
  have e : (P.row i)[m-2+1]=P.finish i := by
    have HH : (P.row i)[m-2+1]? = some (P.finish i) := by
      rw [HE,List.getElem?_eq_getElem h2]
      exact H
    rw [List.getElem?_eq_getElem h1] at HH
    exact Option.some.inj HH
  refine ⟨u,?_,?_⟩
  · intro he
    have h := SystemBridge.get_inj _ (P.nodup i) (m-2) (m-2+1) (by omega) h1 (he.trans e.symm)
    omega
  · exact (CyclicOrder.chain_get _ _ _).2 ⟨m-2,h1,rfl,e⟩

def swapIso {A:Type} [DecidableEq A] (a b:A) : Iso A A where
  to:=N2SecondTrans.swapVal a b
  inv:=N2SecondTrans.swapVal a b
  left:=N2SecondTrans.swap_involutive a b
  right:=N2SecondTrans.swap_involutive a b

theorem swap_to_left {A:Type} [DecidableEq A] (a b:A) :
    (swapIso a b).to a=b := by simp [swapIso,N2SecondTrans.swapVal]

theorem swap_to_right {A:Type} [DecidableEq A] (a b:A) :
    (swapIso a b).to b=a := by
  by_cases h:a=b
  · subst b; simp [swapIso,N2SecondTrans.swapVal]
  · simp [swapIso,N2SecondTrans.swapVal,Ne.symm h]

theorem normalized {m:Nat} (hm:1<m) (P:System (Fin m)) :
    ∃ (Q:System (Fin m)) (i:Fin m), Q.finish i=CyclicOrder.one m hm ∧
      (CyclicOrder.zero m hm,CyclicOrder.one m hm)∈chain (Q.row i) := by
  let i:=CyclicOrder.zero m hm
  obtain ⟨u,hne,hE⟩:=exists_last_arc hm P i
  let v:=P.finish i
  let e:=swapIso u (CyclicOrder.zero m hm)
  have h0 : e.to u=CyclicOrder.zero m hm:=swap_to_left u _
  have hv : e.to v≠CyclicOrder.zero m hm := by
    intro h
    exact hne ((toBij e).1 (h0.trans h.symm))
  let d:=swapIso (e.to v) (CyclicOrder.one m hm)
  let E:=compose e d
  have H0:E.to u=CyclicOrder.zero m hm := by
    change d.to (e.to u)=_
    rw [h0]
    have Hne : CyclicOrder.zero m hm ≠ CyclicOrder.one m hm := by intro h; have H:=congrArg Fin.val h; contradiction
    simp [d,swapIso,N2SecondTrans.swapVal,Ne.symm hv,Hne]
  have H1:E.to v=CyclicOrder.one m hm:=swap_to_left _ _
  let Q:=relabel E P
  refine ⟨Q,E.to i,?_,?_⟩
  · change E.to (P.finish (E.inv (E.to i)))=_
    rw [E.left]
    exact H1
  · apply (relabelArc E P _ _ _).2
    rw [←H0,←H1,E.left,E.left,E.left]
    exact hE

end ReverseSystem

#print axioms ReverseSystem.normalized
#print axioms ReverseSystem.reverse

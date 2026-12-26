import N2Block
import IsoCore
import CyclicOrder

namespace SystemBridge
open PathDouble IsoCore LatinProlong CycleSplice

def Cyclic {A:Type} (k:Nat) (hk:1<k) (f:A→A) : Prop :=
  ∃ e:Iso (Fin k) A, ∀ i, f (e.to i) = e.to (CyclicOrder.next hk i)

theorem row_length {k:Nat} (P:System (Fin k)) (a:Fin k) : (P.row a).length=k := by
  have H : (P.row a).Perm (List.ofFn (fun i : Fin k=>i)) := by
    apply (List.perm_ext_iff_of_nodup (P.nodup a) (CyclicOrder.nodup_ofFn _ (fun _ _ H=>H))).2
    intro b
    exact ⟨fun _=>List.mem_ofFn.mpr ⟨b,rfl⟩,fun _=>P.full a b⟩
  simpa using H.length_eq

theorem get_inj {A:Type} (l:List A) (nd:l.Nodup) (i j:Nat)
    (hi:i<l.length) (hj:j<l.length) (h:l[i]=l[j]) : i=j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    have H:=List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
        have hj' : j<l.length := by simp at hj; omega
        exact False.elim (H.1 (h ▸ List.getElem_mem hj'))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
        have hi' : i<l.length := by simp at hi; omega
        exact False.elim (H.1 (h ▸ List.getElem_mem hi'))
      | succ j =>
        simp only [List.getElem_cons_succ] at h
        have hi' : i<l.length := by simp at hi; omega
        have hj' : j<l.length := by simp at hj; omega
        exact congrArg Nat.succ (ih H.2 i j hi' hj' h)

def ix {k:Nat} (hk:1<k) (q:Nat) : Fin k := ⟨q%k,Nat.mod_lt _ (by omega)⟩

def R {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat) : Fin k :=
  ((P.row (e.to (ix hk q)))[r]?).getD (CyclicOrder.zero k hk)

theorem R_get {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q r:Nat) (hq:q<k) (hr:r<k) :
    R hk P e q r = (P.row (e.to ⟨q,hq⟩))[r]'(by rw [row_length]; exact hr) := by
  have H : ix hk q=⟨q,hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
  unfold R
  rw [H,List.getElem?_eq_getElem (by rw [row_length]; exact hr)]
  rfl

theorem R_row {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q<k) (a:Fin k) :
    ∃ r, r<k ∧ R hk P e q r=a ∧ ∀ s, s<k→R hk P e q s=a→s=r := by
  obtain ⟨r,hr,hR⟩ := List.mem_iff_getElem.mp (P.full (e.to ⟨q,hq⟩) a)
  have hrk : r<k := by simpa [row_length] using hr
  refine ⟨r,hrk,by rw [R_get hk P e q r hq hrk]; exact hR,?_⟩
  intro s hs he
  rw [R_get hk P e q s hq hs] at he
  exact get_inj _ (P.nodup _) s r _ hr (he.trans hR.symm)

theorem R_ne {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat)
    (hq:q<k) (hr:r+1<k) : R hk P e q r ≠ R hk P e q (r+1) := by
  intro h
  rw [R_get hk P e q r hq (by omega),R_get hk P e q (r+1) hq hr] at h
  have H:=get_inj _ (P.nodup _) r (r+1) _ _ h
  omega

theorem R_arc {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat)
    (hq:q<k) (hr:r+1<k) :
    (R hk P e q r,R hk P e q (r+1))∈chain (P.row (e.to ⟨q,hq⟩)) := by
  apply (CyclicOrder.chain_get _ _ _).2
  refine ⟨r,by simpa [row_length] using hr,?_,?_⟩
  · exact (R_get hk P e q r hq (by omega)).symm
  · exact (R_get hk P e q (r+1) hq hr).symm

theorem R_inj {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q r q' r':Nat) (hq:q<k) (hq':q'<k) (hr:r+1<k) (hr':r'+1<k)
    (h1:R hk P e q r = R hk P e q' r')
    (h2:R hk P e q (r+1) = R hk P e q' (r'+1)) : q=q' ∧ r=r' := by
  have ha := R_arc hk P e q r hq hr
  have hb := R_arc hk P e q' r' hq' hr'
  rw [←h1,←h2] at hb
  obtain ⟨i,hi,H⟩ := P.cover _ _ (R_ne hk P e q r hq hr)
  have E := (H _ ha).trans (H _ hb).symm
  have Hq := congrArg Fin.val ((toBij e).1 E)
  change q=q' at Hq
  subst q'
  refine ⟨rfl,?_⟩
  rw [R_get hk P e q r hq (by omega),R_get hk P e q r' hq' (by omega)] at h1
  exact get_inj _ (P.nodup _) r r' _ _ h1

theorem R_first {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q<k) : R hk P e q 0=e.to ⟨q,hq⟩ := by
  have H := P.start_eq (e.to ⟨q,hq⟩)
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by rw [row_length]; omega)] at H
  rw [R_get hk P e q 0 hq (by omega)]
  exact Option.some.inj H

theorem R_last {k:Nat} (hk:1<k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q<k) : R hk P e q (k-1)=P.finish (e.to ⟨q,hq⟩) := by
  have H := P.finish_eq (e.to ⟨q,hq⟩)
  rw [List.getLast?_eq_getElem?] at H
  simp only [row_length] at H
  rw [List.getElem?_eq_getElem (by rw [row_length]; omega)] at H
  rw [R_get hk P e q (k-1) hq (by omega)]
  exact Option.some.inj H

theorem cyclic_to_debruijn {k:Nat} (hk:1<k) (P:System (Fin k))
    (hc:Cyclic k hk P.finish) :
    ∃ w:Nat→Fin k, N2Block.IsDeBruijn 2 k w ∧ ∀ s L (a b:Fin k), L≤k^2 →
      N2Block.occ w a s L≤N2Block.occ w b s L+2 := by
  obtain ⟨e,he⟩ := hc
  apply N2Block.order_two_from_cyclic_rows k (by omega) (R hk P e)
    (R_row hk P e) (R_ne hk P e) (R_inj hk P e)
  · intro q hq
    rw [R_last hk P e q hq,R_first hk P e ((q+1)%k) (Nat.mod_lt _ (by omega)),he]
    rfl
  · intro q q' hq hq' h
    rw [R_last hk P e q hq,R_last hk P e q' hq'] at h
    exact congrArg Fin.val ((toBij e).1 (P.finish_bij.1 h))

end SystemBridge

#print axioms SystemBridge.cyclic_to_debruijn

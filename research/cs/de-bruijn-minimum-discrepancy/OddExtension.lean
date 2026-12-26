import RainbowOrder
import RainbowCut
import ReverseSystem
import LatinExist
import CycleEndpoint

namespace OddExtension
open PathDouble CycleSplice BuildAlternating LatinProlong RainbowOrder Augment IsoCore

def z (m:Nat) (hm:2<m) : Fin m := CyclicOrder.zero m (by omega)
def o (m:Nat) (hm:2<m) : Fin m := CyclicOrder.one m (by omega)

section Work
variable {m:Nat} (hm:2<m) (P Q:System (Fin m))
variable (L:Fin m→Fin m→Fin m) (t:Fin m→Fin m) (hL:Latin L) (ht:Bij t)
variable (hc:Bij (fun a=>L a (t a)))


variable (i0:Fin m) (hfinish:P.finish i0=o m hm)
variable (hP:(z m hm,o m hm)∈chain (P.row i0))
variable (hQ:(z m hm,o m hm)∈chain (Q.row (z m hm)))

include hm in
noncomputable def alt : AlternatingRows (Fin m) :=
  BuildAlternating.build (CyclicOrder.build m (Nat.lt_trans (by decide : 1<2) hm)) L hL t ht hc

noncomputable def D : System (Sum (Fin m) (Fin m)) :=
  double P Q (alt hm L t hL ht hc)

theorem altStep (a i:Fin m) :
    (Sum.inr a,Sum.inl (CyclicOrder.next (Nat.lt_trans (by decide : 1<2) hm) a)) ∈
      chain ((alt hm L t hL ht hc).row i) ↔ a=i := by
  change (Sum.inr a,Sum.inl ((CyclicOrder.build m (Nat.lt_trans (by decide : 1<2) hm)).next a)) ∈
      chain (BuildAlternating.altRow (CyclicOrder.build m (Nat.lt_trans (by decide : 1<2) hm)) L hL t ht i) ↔ a=i
  rw [BuildAlternating.alt_BA,(CyclicOrder.build m (Nat.lt_trans (by decide : 1<2) hm)).left]
  exact ⟨fun h=>hc.1 h,fun h=>congrArg (fun a=>L a (t a)) h⟩

def Htail (j:Fin m) : V m :=
  if j.val=0 then Bkey (z m hm) else if j.val=1 then Akey (z m hm) else Akey j

def Atail (hm:2<m) (j:Fin m) : V m :=
  if j.val=0 then none else Bkey j

def Sel (i:Sum (Fin m) (Fin m)) (x:V m) : Prop :=
  ∃ y, (x,y)∈chain ((order m hm).row none) ∧
       (x,y)∈edges (D hm P Q L t hL ht hc) i

include hfinish hP hQ in
theorem heavy_sel (i:Fin m) (x:V m) :
    Sel hm P Q L t hL ht hc (.inl i) x ↔ x=Htail hm (P.finish i) := by
  constructor
  · intro ⟨y,hy,he⟩
    cases y with
    | none => exact False.elim (no_to_none m hm x hy)
    | some y =>
      cases x with
      | none =>
        have h1:= (none_arc m hm (some y)).1 hy
        have h2:= (edge_none_some (D hm P Q L t hL ht hc) y (.inl i)).1 he
        change y=Sum.inl i at h2
        rw [h2] at h1
        cases h1
      | some x =>
        have e := (edge_some_some (D hm P Q L t hL ht hc) x y (.inl i)).1 he
        change (x,y)∈chain (heavy P Q i) at e
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            obtain ⟨ha,hb⟩:=(aa_arc m hm a b).1 hy
            have a0:a=z m hm:=Fin.ext ha
            have b1:b=o m hm:=Fin.ext hb
            rw [a0,b1] at e
            have E := (heavyAA P Q _ _ i).1 e
            have hh:z m hm≠o m hm:=by intro h; have H:=congrArg Fin.val h; contradiction
            obtain ⟨j,hj,hu⟩:=P.cover _ _ hh
            have eq: i=i0 := (hu i E).trans (hu i0 hP).symm
            subst i
            simp [Htail,hfinish,z,o,a0,CyclicOrder.zero,CyclicOrder.one,Akey]
          | inr b =>
            obtain ⟨ha,hb⟩:=(ab_arc m hm a b).1 hy
            obtain ⟨h1,h2⟩:=(heavyAB P Q a b i).1 e
            rw [h1]
            simp [Htail,show a.val≠0 by omega,show a.val≠1 by omega,Akey]
        | inr a =>
          cases y with
          | inl b => exact False.elim (heavyBA P Q a b i e)
          | inr b =>
            obtain ⟨ha,hb⟩:=(bb_arc m hm a b).1 hy
            have a0:a=z m hm:=Fin.ext ha
            have b1:b=o m hm:=Fin.ext hb
            rw [a0,b1] at e
            have E:=(heavyBB P Q _ _ i).1 e
            have hh:z m hm≠o m hm:=by intro h; have H:=congrArg Fin.val h; contradiction
            obtain ⟨j,hj,hu⟩:=Q.cover _ _ hh
            have eq:P.finish i=z m hm:=(hu _ E).trans (hu _ hQ).symm
            simp [Htail,eq,z,CyclicOrder.zero,a0,Bkey]
  · intro hx
    subst x
    by_cases h0:(P.finish i).val=0
    · have e0:P.finish i=z m hm:=Fin.ext h0
      simp only [Htail,h0,if_pos rfl]
      refine ⟨Bkey (o m hm),(bb_arc m hm _ _).2 ⟨rfl,rfl⟩,?_⟩
      apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
      change (Sum.inr (z m hm),Sum.inr (o m hm))∈chain (heavy P Q i)
      apply (heavyBB P Q _ _ i).2
      rw [e0]
      exact hQ
    · by_cases h1:(P.finish i).val=1
      · have e1:P.finish i=o m hm:=Fin.ext h1
        simp only [Htail,h0,h1,if_false,if_true]
        refine ⟨Akey (o m hm),(aa_arc m hm _ _).2 ⟨rfl,rfl⟩,?_⟩
        apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
        change (Sum.inl (z m hm),Sum.inl (o m hm))∈chain (heavy P Q i)
        apply (heavyAA P Q _ _ i).2
        have E:=P.finish_bij.1 (e1.trans hfinish.symm)
        rwa [E]
      · simp only [Htail,h0,h1,if_false]
        refine ⟨Bkey (P.finish i),(ab_arc m hm _ _).2 ⟨by omega,rfl⟩,?_⟩
        apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
        exact (heavyAB P Q _ _ i).2 ⟨rfl,rfl⟩

theorem light_sel (i:Fin m) (x:V m) :
    Sel hm P Q L t hL ht hc (.inr i) x ↔ x=Atail hm i := by
  constructor
  · intro ⟨y,hy,he⟩
    cases y with
    | none => exact False.elim (no_to_none m hm x hy)
    | some y =>
      cases x with
      | none =>
        have h1:=(none_arc m hm (some y)).1 hy
        have h2:=(edge_none_some (D hm P Q L t hL ht hc) y (.inr i)).1 he
        cases h1
        change Sum.inr (z m hm) = Sum.inr i at h2
        have E:=(Sum.inr.inj h2).symm
        simp [Atail,E,z,CyclicOrder.zero]
      | some x =>
        have e := (edge_some_some (D hm P Q L t hL ht hc) x y (.inr i)).1 he
        change (x,y)∈chain ((alt hm L t hL ht hc).row i) at e
        cases x with
        | inl a =>
          cases y with
          | inl b => exact False.elim ((alt hm L t hL ht hc).noAA a b i e)
          | inr b =>
            obtain ⟨ha,hb⟩:=(ab_arc m hm a b).1 hy
            subst b
            exact False.elim ((alt hm L t hL ht hc).noMatch a i e)
        | inr a =>
          cases y with
          | inr b => exact False.elim ((alt hm L t hL ht hc).noBB a b i e)
          | inl b =>
            obtain ⟨ha,hb⟩:=(ba_arc m hm a b).1 hy
            subst b
            have E:=(altStep hm L t hL ht hc a i).1 e
            subst i
            simp [Atail,ha,Bkey]
  · intro hx
    subst x
    by_cases h0:i.val=0
    · have E:i=z m hm:=Fin.ext h0
      simp only [Atail,h0,if_pos rfl]
      refine ⟨Bkey (z m hm),(none_arc m hm _).2 rfl,?_⟩
      apply (edge_none_some (D hm P Q L t hL ht hc) _ (.inr i)).2
      change Sum.inr (z m hm)=Sum.inr i
      rw [E]
    · simp only [Atail,h0,if_false]
      refine ⟨Akey (CyclicOrder.next (Nat.lt_trans (by decide : 1<2) hm) i),(ba_arc m hm _ _).2 ⟨h0,rfl⟩,?_⟩
      apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inr i)).2
      exact (altStep hm L t hL ht hc i i).2 rfl

include hfinish hP hQ in
theorem rainbow_unique (i:Sum (Fin m) (Fin m)) :
   Unique (fun x=>x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) i) := by
  have E : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) i) ↔ Sel hm P Q L t hL ht hc i x := by
    intro x
    constructor
    · intro ⟨hx,he⟩
      exact ⟨_,((order m hm).arcs none x _).2 ⟨hx,rfl⟩,he⟩
    · intro ⟨y,hy,he⟩
      obtain ⟨hx,h⟩:=((order m hm).arcs none x y).1 hy
      exact ⟨hx,h ▸ he⟩
  cases i with
  | inl i =>
    have H : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) (.inl i)) ↔ x=Htail hm (P.finish i) :=
      fun x=>(E x).trans (heavy_sel hm P Q L t hL ht hc i0 hfinish hP hQ i x)
    exact ⟨_,(H _).2 rfl,fun x hx=>(H x).1 hx⟩
  | inr i =>
    have H : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) (.inr i)) ↔ x=Atail hm i :=
      fun x=>(E x).trans (light_sel hm P Q L t hL ht hc i x)
    exact ⟨_,(H _).2 rfl,fun x hx=>(H x).1 hx⟩


end Work
-- Reflection conjugates the reverse cyclic successor to the forward one.
def reflect (k:Nat) : Iso (Fin k) (Fin k) where
  to i:=⟨k-1-i.val,by have H:=i.isLt; omega⟩
  inv i:=⟨k-1-i.val,by have H:=i.isLt; omega⟩
  left i:=by apply Fin.ext; change k-1-(k-1-i.val)=i.val; have H:=i.isLt; omega
  right i:=by apply Fin.ext; change k-1-(k-1-i.val)=i.val; have H:=i.isLt; omega

theorem reflect_next (k:Nat) (hk:1<k) (i:Fin k) :
    (reflect k).to (CyclicOrder.next hk i)=CyclicOrder.prev hk ((reflect k).to i) := by
  apply Fin.ext
  change k-1-(i.val+1)%k = (k-1+(k-1-i.val))%k
  have hi:=i.isLt
  by_cases h:i.val+1<k
  · rw [Nat.mod_eq_of_lt h]
    have E:k-1+(k-1-i.val)=k+(k-1-(i.val+1)):=by omega
    rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : k-1-(i.val+1)<k)]
  · have E:i.val+1=k:=by omega
    have H:k-1-i.val=0:=by omega
    rw [E,Nat.mod_self,H,Nat.sub_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega : k-1<k)]

theorem rainbow_prev_cyclic (m:Nat) (hm:2<m) :
    SystemBridge.Cyclic (2*m+1) (by omega) (order m hm).prev := by
  refine ⟨compose (reflect (2*m+1)) (enum m hm),?_⟩
  intro i
  change (order m hm).prev ((enum m hm).to ((reflect (2*m+1)).to i)) =
    (enum m hm).to ((reflect (2*m+1)).to (CyclicOrder.next (by omega : 1<2*m+1) i))
  change (IndexedCycle.indexed (2*m+1) (by omega) (enum m hm)).prev _ = _
  rw [IndexedCycle.prev_index,reflect_next]

theorem odd_extend (m:Nat) (hm:3≤m) (P:System (Fin m)) :
    ∃ S:System (Fin (2*m+1)), SystemBridge.Cyclic (2*m+1) (by omega) S.finish := by
  have hm' : 2<m := by omega
  obtain ⟨P',i,hf,hp⟩ := ReverseSystem.normalized (Nat.lt_trans (by decide : 1<2) hm') P
  change P'.finish i=o m hm' at hf
  let E:=ReverseSystem.swapIso (z m hm') (o m hm')
  let Q:=relabel E (ReverseSystem.reverse P')
  have hq : (z m hm',o m hm')∈chain (Q.row (z m hm')) := by
    apply (relabelArc E _ _ _ _).2
    have E0:E.inv (z m hm')=o m hm':=ReverseSystem.swap_to_left _ _
    have E1:E.inv (o m hm')=z m hm':=ReverseSystem.swap_to_right _ _
    rw [E0,E1]
    have H := ReverseSystem.reversed_arc P' i (z m hm') (o m hm') hp
    rw [hf] at H
    exact H
  obtain ⟨L,t,hL,ht,hc⟩:=LatinExist.have_latin m hm
  let D0:=D hm' P' Q L t hL ht hc
  let O:=order m hm'
  have Hne:∀ x,O.next x≠x:=IndexedCycle.next_ne (2*m+1) (by omega) (enum m hm')
  have HR:∀ i, Unique (fun x=>x≠O.prev none ∧ (x,O.next x)∈edges D0 i) :=
    rainbow_unique hm' P' Q L t hL ht hc i hf hp hq
  let S:=RainbowCut.build D0 O Hne HR
  let e:=symm (enum m hm')
  refine ⟨relabel e S,?_⟩
  exact CycleEndpoint.cyclic_transport (by omega) e _ (rainbow_prev_cyclic m hm')

end OddExtension

#print axioms OddExtension.rainbow_unique
#print axioms OddExtension.odd_extend

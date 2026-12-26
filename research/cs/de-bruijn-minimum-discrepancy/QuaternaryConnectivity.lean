import QuaternarySparse
import QuaternaryProper
import QuaternaryColorAssign
namespace QuaternaryConnectivity
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryFixed
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem support_edit_two {n:Nat} (hn:0<n) (s:State n) (i:Fin (n+1)) (e:Fin 4)
    (h0:s i=0) (h1:s (i+1)=0) (he:e≠0) :
    (supp (editAt s i e)).card=(supp s).card+2 := by
  classical
  have H:supp (editAt s i e)=insert i (insert (i+1) (supp s)):=by
    ext j
    simp only [mem_supp,Finset.mem_insert,editAt]
    by_cases J:j=i
    · subst j
      simp [h0,he]
    · by_cases K:j=i+1
      · subst j
        simp [J,h1,he]
      · simp [J,K]
  rw [H,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem] <;> simp [mem_supp,h0,h1,succ_ne hn i,(succ_ne hn i).symm]

theorem minus_ne_self {n:Nat} (hn:0<n) (i:Fin (n+1)) : i-1≠i := by
  intro E
  have H:=congrArg (fun x:Fin (n+1)=>x+1) E
  rw [sub_add_cancel] at H
  exact succ_ne hn i H.symm

theorem minus_ne_plus {n:Nat} (hn:2≤n) (i:Fin (n+1)) : i-1≠i+1 := by
  intro E
  have H:=congrArg (fun x:Fin (n+1)=>x-i) E
  rw [show i-1-i=(-1:Fin (n+1)) by abel,show i+1-i=1 by abel] at H
  have K:=congrArg (fun x:Fin (n+1)=>x+1) H
  rw [neg_add_cancel] at K
  have V:=congrArg Fin.val K
  simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 1+1<n+1 by omega)] at V

theorem plus2_ne_self {n:Nat} (hn:2≤n) (i:Fin (n+1)) : i+2≠i:=by
  intro E
  have H:=congrArg (fun x:Fin (n+1)=>x-i) E
  rw [show i+2-i=2 by abel,sub_self] at H
  have J:=congrArg Fin.val H
  change 2%(n+1)=0 at J
  rw [Nat.mod_eq_of_lt (by omega)] at J
  omega

theorem plus2_ne_plus {n:Nat} (hn:0<n) (i:Fin (n+1)) : i+2≠i+1:=by
  intro E
  have H:=congrArg (fun x:Fin (n+1)=>x-i) E
  rw [show i+2-i=2 by abel,show i+1-i=1 by abel] at H
  have V:=congrArg Fin.val H
  change 2%(n+1)=1%(n+1) at V
  by_cases J:2<n+1
  · rw [Nat.mod_eq_of_lt J,Nat.mod_eq_of_lt (by omega)] at V;omega
  · have E:n=1:=by omega
    subst n
    contradiction

theorem isolated_edit {n:Nat} (hn:2≤n) (s:State n) (i:Fin (n+1))
    (H:s (i-1)=0∧s i=0∧s (i+1)=0∧s (i+2)=0):
    isolated (editAt s i 1) i := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [editAt,minus_ne_self (by omega) i,minus_ne_plus hn i,H.1]
  · simp [editAt,H.2.1]
  · simp [editAt,succ_ne (by omega) i,H.2.2.1]
  · simp [editAt,plus2_ne_self hn i,plus2_ne_plus (by omega) i,H.2.2.2]

inductive Walk {n:Nat} (D:CoreSpec n) : State n→State n→Prop where
  | refl (s) : Walk D s s
  | step {s t} (i:Fin (n+1)) (a:Fin 4) : Walk D s t→t∉D.core→setAt t i a∉D.core→Walk D s (setAt t i a)

theorem walk_trans {n:Nat} {D:CoreSpec n} {s t u:State n} (H:Walk D s t) (J:Walk D t u) : Walk D s u := by
  induction J with
  | refl => exact H
  | step i a H' ht hu ih=>exact Walk.step i a ih ht hu

theorem walk_symm {n:Nat} {D:CoreSpec n} {s t:State n} (H:Walk D s t):Walk D t s := by
  induction H with
  | refl => exact Walk.refl _
  | @step y i a H hx hy ih =>
    have E:setAt (setAt y i a) i (y i)=y:=by
      funext j;by_cases J:j=i <;> simp [setAt,J]
    have R:=Walk.step i (y i) (Walk.refl (D:=D) (setAt y i a)) hy (E.symm ▸ hx)
    rw [E] at R
    exact walk_trans R ih

theorem outside_dense {n:Nat} (hn:4≤n) {s:State n} (H:5≤(supp (delta s)).card):
    s∉QuaternarySevenCore.core n:=fun h=>by have J:=core_support_le hn h;omega

theorem walk_to_proper_of_dense {n:Nat} (hn:8≤n) (s:State n) (H:5≤(supp (delta s)).card) :
    ∃ t,Proper t∧Walk (QuaternarySevenCore.spec n (by omega)) s t := by
  classical
  induction M:n+1-(supp (delta s)).card using Nat.strong_induction_on generalizing s with
  | h M ih =>
    by_cases P:Proper s
    · exact ⟨s,P,Walk.refl _⟩
    · have Z:∃ i,delta s i=0:=by simpa [Proper,not_forall,not_not] using P
      obtain ⟨i,hi⟩:=Z
      obtain ⟨e,he1,he2⟩:=two_good (delta s i) (delta s (i+1))
      let t:=setAt s i (s i+e)
      have E:t=changeAt s i e:=by rw [show t=setAt s i (s i+e) from rfl,set_change];congr 1;abel
      have I:delta t=editAt (delta s) i e:=by rw [E,delta_edit (by omega)]
      have hc:(supp (delta s)).card<(supp (delta t)).card:=by rw [I];exact support_edit_inc (by omega) _ _ _ hi he1 he2
      have ht:5≤(supp (delta t)).card:=by omega
      have hN:(supp (delta t)).card≤n+1:=by
        have J:=Finset.card_le_card (Finset.subset_univ (supp (delta t)))
        simpa using J
      obtain ⟨u,hu,Hwalk⟩:=ih _ (by omega) t ht rfl
      refine ⟨u,hu,walk_trans (Walk.step i (s i+e) (Walk.refl _) (outside_dense (by omega) H) (outside_dense (by omega) ht)) Hwalk⟩

theorem walk_to_proper_of_three {n:Nat} (hn:8≤n) (s:State n)
    (hs:s∉QuaternarySevenCore.core n) (H:3≤(supp (delta s)).card) :
    ∃ t,Proper t∧Walk (QuaternarySevenCore.spec n (by omega)) s t := by
  by_cases H5:5≤(supp (delta s)).card
  · exact walk_to_proper_of_dense hn s H5
  · obtain ⟨i,h1,h2⟩:=two_zeros hn (delta s) (by omega)
    let t:=setAt s i (s i+1)
    have E:t=changeAt s i 1:=by rw [show t=setAt s i (s i+1) from rfl,set_change];congr 1;abel
    have I:delta t=editAt (delta s) i 1:=by rw [E,delta_edit (by omega)]
    have HC:(supp (delta t)).card=(supp (delta s)).card+2:=by rw [I];exact support_edit_two (by omega) _ _ _ h1 h2 (by decide)
    have h5:5≤(supp (delta t)).card:=by omega
    obtain ⟨u,hu,Hwalk⟩:=walk_to_proper_of_dense hn t h5
    exact ⟨u,hu,walk_trans (Walk.step i (s i+1) (Walk.refl _) hs (outside_dense (by omega) h5)) Hwalk⟩

theorem walk_to_proper {n:Nat} (hn:8≤n) (s:State n)
    (hs:s∉QuaternarySevenCore.core n) :
    ∃ t,Proper t∧Walk (QuaternarySevenCore.spec n (by omega)) s t := by
  classical
  have h0:0<(supp (delta s)).card:=Finset.card_pos.mpr (support_nonempty (by omega) s)
  have h1:(supp (delta s)).card≠1:=fun H=>hs (one_support_core (by omega) H)
  by_cases H3:3≤(supp (delta s)).card
  · exact walk_to_proper_of_three hn s hs H3
  · obtain ⟨i,hi⟩:=four_zeros hn (delta s) (by omega)
    let t:=setAt s i (s i+1)
    have E:t=changeAt s i 1:=by rw [show t=setAt s i (s i+1) from rfl,set_change];congr 1;abel
    have I:delta t=editAt (delta s) i 1:=by rw [E,delta_edit (by omega)]
    have HC:(supp (delta t)).card=(supp (delta s)).card+2:=by rw [I];exact support_edit_two (by omega) _ _ _ hi.2.1 hi.2.2.1 (by decide)
    have H4:(supp (delta t)).card=4:=by omega
    have J:isolated (delta t) i:=I ▸ isolated_edit (by omega) _ _ hi
    have ht:t∉QuaternarySevenCore.core n:=fun h=>core_four_not_isolated (by omega) h H4 i J
    obtain ⟨u,hu,HW⟩:=walk_to_proper_of_three hn t ht (by omega)
    exact ⟨u,hu,walk_trans (Walk.step i (s i+1) (Walk.refl _) hs ht) HW⟩

theorem proper_outside {n:Nat} (hn:8≤n) {s:State n} (H:Proper s) : s∉QuaternarySevenCore.core n := by
  have E:supp (delta s)=Finset.univ:=Finset.eq_univ_of_forall (fun i=>(mem_supp _ _).2 (H i))
  have K:(supp (delta s)).card=n+1:=by simp [E]
  exact outside_dense (by omega) (by omega)

theorem lift_proper {n:Nat} (hn:8≤n) {s t:State n} (hs:Proper s) (H:ProperConnect s t):
    Walk (QuaternarySevenCore.spec n (by omega)) s t∧Proper t := by
  induction H with
  | refl => exact ⟨Walk.refl _,hs⟩
  | step i a Hw Hp ih => exact ⟨Walk.step i a ih.1 (proper_outside hn ih.2) (proper_outside hn Hp),Hp⟩

theorem connected {n:Nat} (hn:8≤n) (s t:State n)
    (hs:s∉QuaternarySevenCore.core n) (ht:t∉QuaternarySevenCore.core n) :
    Walk (QuaternarySevenCore.spec n (by omega)) s t := by
  obtain ⟨u,hu,hsu⟩:=walk_to_proper hn s hs
  obtain ⟨v,hv,htv⟩:=walk_to_proper hn t ht
  exact walk_trans hsu (walk_trans (lift_proper hn hu (proper_connected (by omega) u v hu hv)).1 (walk_symm htv))

theorem walk_closed {n:Nat} {D:CoreSpec n} {S:Finset (State n)}
    (hs:∀ x,F n x∈S↔x∈S)
    (H:∀ x∈S,x∉D.core→∀ e,changeHead x e∈S)
    {s t:State n} (h:s∈S) (C:Walk D s t) : t∈S := by
  induction C with
  | refl => exact h
  | step i a Hs ht hu ih =>
    rw [set_change]
    exact close_change hs H _ i _ ih ht

theorem regular_connected {n:Nat} (hn:8≤n) (S:Finset (State n))
    (hcore:QuaternarySevenCore.core n⊆S) (hex:∃ s∈S,s∉QuaternarySevenCore.core n)
    (hstable:∀ x,F n x∈S↔x∈S)
    (hclosed:∀ x∈S,x∉QuaternarySevenCore.core n→∀ e,changeHead x e∈S) :
    S=Finset.univ := by
  obtain ⟨s,hs,hs'⟩:=hex
  apply Finset.eq_univ_of_forall
  intro x
  by_cases H:x∈QuaternarySevenCore.core n
  · exact hcore H
  · exact walk_closed hstable hclosed hs (connected hn s x hs' H)

end QuaternaryConnectivity
#print axioms QuaternaryConnectivity.regular_connected

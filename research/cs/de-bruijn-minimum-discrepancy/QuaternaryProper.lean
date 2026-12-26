import QuaternarySupport
namespace QuaternaryProper
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport
set_option maxHeartbeats 0

def Proper {n:Nat} (s:State n) : Prop := ∀ i,delta s i≠0

def setAt {n:Nat} (s:State n) (i:Fin (n+1)) (a:Fin 4):State n := fun j=>if j=i then a else s j

theorem set_change {n:Nat} (s:State n) (i:Fin (n+1)) (a:Fin 4):
    setAt s i a=changeAt s i (a-s i) := by
  funext j
  by_cases h:j=i
  · subst j;simp [setAt,changeAt]
  · simp [setAt,changeAt,h]

def twist {n:Nat} (i:Fin (n+1)):Fin 4:=if i=0 then 1 else 0

theorem proper_edges {n:Nat} (hn:0<n) {s:State n} :
    Proper s↔∀ i,s (i-1)-twist i≠s i := by
  constructor
  · intro H i E
    apply H i
    rw [delta_cyclic hn,←show twist i= (if i=0 then 1 else 0) from rfl]
    rw [←E];abel
  · intro H i E
    apply H i
    rw [delta_cyclic hn] at E
    change s (i-1)-s i-twist i=0 at E
    calc
      s (i-1)-twist i = (s (i-1)-s i-twist i)+s i := by abel
      _=s i:=by rw [E,zero_add]

theorem proper_set {n:Nat} (hn:0<n) {s:State n} (H:Proper s)
    (i:Fin (n+1)) (a:Fin 4)
    (A:a≠s (i-1)-twist i) (B:a≠s (i+1)+twist (i+1)) :
    Proper (setAt s i a) := by
  apply (proper_edges hn).2
  intro j
  have pH:∀ k,s (k-1)-twist k≠s k:=(proper_edges hn).1 H
  by_cases E:j=i
  · subst j
    have J:i-1≠i:=by
      intro h
      have K:=congrArg (fun x:Fin (n+1)=>x+1) h
      have K':i=i+1:=by simpa using K
      exact succ_ne hn i K'.symm
    simp [setAt,J,A.symm]
  · by_cases E':j=i+1
    · subst j
      have J:i+1-1=i:=by abel
      have K:i+1≠i:=succ_ne hn i
      simp only [setAt,J,if_true,if_pos rfl,if_neg K]
      intro V
      apply B
      calc
        a=(a-twist (i+1))+twist (i+1):=by abel
        _=s (i+1)+twist (i+1):=by rw [V]
    · have J:j-1≠i:=by
        intro h;apply E'
        calc j=(j-1)+1:=by abel
             _=i+1:=by rw [h]
      simpa [setAt,E,J] using pH j

inductive ProperConnect {n:Nat} : State n→State n→Prop where
  | refl (s) : ProperConnect s s
  | step {s t} (i:Fin (n+1)) (a:Fin 4) : ProperConnect s t→Proper (setAt t i a)→ProperConnect s (setAt t i a)

def agreement {n:Nat} (s t:State n):Finset (Fin (n+1)):=Finset.univ.filter (fun i=>s i=t i)
@[simp] theorem mem_agreement {n:Nat} (s t:State n) (i:Fin (n+1)):i∈agreement s t↔s i=t i:=by simp [agreement]

theorem preserve_match {n:Nat} {s t:State n} {i:Fin (n+1)} (hi:s i≠t i) (a:Fin 4):
    agreement s t⊆agreement (setAt s i a) t:=by
  intro j hj
  rw [mem_agreement] at hj ⊢
  have J:j≠i:=by intro E;subst j;exact hi hj
  simp [setAt,J,hj]

theorem fix_neighbor_left {n:Nat} (hn:2≤n) {s t:State n} (hs:Proper s) (ht:Proper t) (i:Fin (n+1)):
    ∃ u,Proper u∧ProperConnect s u∧agreement s t⊆agreement u t∧
      u i=s i∧u (i+1)=s (i+1)∧u (i-1)-twist i≠t i := by
  by_cases H:s (i-1)-twist i≠t i
  · exact ⟨s,hs,ProperConnect.refl _,fun _ h=>h,rfl,rfl,H⟩
  · let j:=i-1
    have J:j≠i:=by
      intro E
      have K:=congrArg (fun x:Fin (n+1)=>x+1) E
      change i-1+1=i+1 at K
      rw [sub_add_cancel] at K
      exact succ_ne (by omega) i K.symm
    have J2:j≠i+1:=by
      intro E
      have K:=congrArg (fun x:Fin (n+1)=>x-i) E
      change i-1-i=i+1-i at K
      have E':(-1:Fin (n+1))=1:=by
        rw [show i-1-i=(-1:Fin (n+1)) by abel,show i+1-i=(1:Fin (n+1)) by abel] at K
        exact K
      have F:=congrArg (fun x:Fin (n+1)=>x+1) E'
      rw [neg_add_cancel] at F
      have V:=congrArg Fin.val F
      simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 1+1<n+1 by omega)] at V
    obtain ⟨a,A,B,C⟩:=three_avoid (s (j-1)-twist j) (s (j+1)+twist (j+1)) (t i+twist i)
    let u:=setAt s j a
    have hU:Proper u:=proper_set (by omega) hs j a A B
    have hne:s j≠t j:=by
      intro E
      apply H
      change s (i-1)-twist i≠t i
      rw [show s (i-1)=t (i-1) from E]
      exact ((proper_edges (by omega)).1 ht) i
    refine ⟨u,hU,ProperConnect.step j a (ProperConnect.refl _) hU,preserve_match hne a,?_,?_,?_⟩
    · simp [u,setAt,J.symm]
    · simp [u,setAt,J2.symm]
    · change u j-twist i≠t i
      simp only [u,setAt,if_true,if_pos rfl]
      intro E
      apply C
      calc a=(a-twist i)+twist i:=by abel
           _=t i+twist i:=by rw [E]

theorem fix_neighbor_right {n:Nat} (hn:2≤n) {s t:State n} (hs:Proper s) (ht:Proper t) (i:Fin (n+1)):
    ∃ u,Proper u∧ProperConnect s u∧agreement s t⊆agreement u t∧
      u i=s i∧u (i-1)=s (i-1)∧t i≠u (i+1)+twist (i+1) := by
  by_cases H:t i≠s (i+1)+twist (i+1)
  · exact ⟨s,hs,ProperConnect.refl _,fun _ h=>h,rfl,rfl,H⟩
  · let j:=i+1
    have J:j≠i:=succ_ne (by omega) i
    have J2:j≠i-1:=by
      intro E
      have K:=congrArg (fun x:Fin (n+1)=>x-i) E
      change i+1-i=i-1-i at K
      have E':(1:Fin (n+1)) = -1:=by
        rw [show i-1-i=(-1:Fin (n+1)) by abel,show i+1-i=(1:Fin (n+1)) by abel] at K
        exact K
      have F:=congrArg (fun x:Fin (n+1)=>x+1) E'.symm
      rw [neg_add_cancel] at F
      have V:=congrArg Fin.val F
      simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 1+1<n+1 by omega)] at V
    obtain ⟨a,A,B,C⟩:=three_avoid (s (j-1)-twist j) (s (j+1)+twist (j+1)) (t i-twist j)
    let u:=setAt s j a
    have hU:Proper u:=proper_set (by omega) hs j a A B
    have hne:s j≠t j:=by
      intro E
      apply H
      change t i≠s (i+1)+twist (i+1)
      rw [show s (i+1)=t (i+1) from E]
      intro K
      have V:=((proper_edges (by omega)).1 ht) j
      apply V
      change t (i+1-1)-twist (i+1)=t (i+1)
      rw [add_sub_cancel_right]
      rw [K];abel
    refine ⟨u,hU,ProperConnect.step j a (ProperConnect.refl _) hU,preserve_match hne a,?_,?_,?_⟩
    · simp [u,setAt,J.symm]
    · simp [u,setAt,J2.symm]
    · change t i≠u j+twist j
      simp only [u,setAt,if_true,if_pos rfl]
      intro E
      apply C
      rw [E];abel

theorem proper_trans {n:Nat} {s t u:State n} (h:ProperConnect s t) (j:ProperConnect t u):ProperConnect s u := by
  induction j with
  | refl => exact h
  | step i a H ht ih=>exact ProperConnect.step i a ih ht

theorem proper_connected {n:Nat} (hn:2≤n) (s t:State n) (hs:Proper s) (ht:Proper t) :
    ProperConnect s t := by
  classical
  induction M:n+1-(agreement s t).card using Nat.strong_induction_on generalizing s with
  | h M ih =>
    by_cases E:s=t
    · subst s; exact ProperConnect.refl _
    · obtain ⟨i,hi⟩:∃ i,s i≠t i:=by
        by_contra! H
        exact E (funext H)
      obtain ⟨u,hu,hcu,hsub,hui,huR,hL⟩:=fix_neighbor_left hn hs ht i
      obtain ⟨v,hv,hcv,hsub2,hvi,hvL,hR⟩:=fix_neighbor_right hn hu ht i
      let z:=setAt v i (t i)
      have hz:Proper z:=proper_set (by omega) hv i (t i) (by rw [hvL];exact hL.symm) hR
      have hvi':v i≠t i:=by rw [hvi,hui];exact hi
      have Hsub:agreement s t⊆agreement z t:=(hsub.trans hsub2).trans (preserve_match hvi' _)
      have Hstrict:agreement s t⊂agreement z t:=by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Hsub,?_⟩
        intro K
        have L:i∈agreement z t:=by simp [mem_agreement,z,setAt]
        rw [←K,mem_agreement] at L
        exact hi L
      have HC:=Finset.card_lt_card Hstrict
      have HN:(agreement z t).card≤n+1:=by
        have J:=Finset.card_le_card (Finset.subset_univ (agreement z t))
        simpa using J
      have HR:ProperConnect s z:=proper_trans hcu (proper_trans hcv (ProperConnect.step i (t i) (ProperConnect.refl _) hz))
      exact proper_trans HR (ih (n+1-(agreement z t).card) (by omega) z hz rfl)
end QuaternaryProper
#print axioms QuaternaryProper.proper_connected

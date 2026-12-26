import Mathlib.Tactic
namespace GenericFree

abbrev Word (m k:Nat):=Fin m→Fin (k+1)
def Missing {m k:Nat} (w:Word m k) (a:Fin (k+1)) : Prop := ∀ i,w i≠a
def Witness {m k:Nat} (w:Word m k) (a:Fin (k+1)) : Prop :=
    ∃ i j:Fin m,i<j ∧ w i=a-1 ∧ w j=a+1
def Free {m k:Nat} (w:Word m k):Prop:=∀ a,Missing w a→Witness w a

theorem missing_update {m k:Nat} {w:Word m k} {p q:Fin m}
    (hpq:p≠q) (hv:w p=w q) (a c:Fin (k+1)) :
    Missing (Function.update w p a) c → Missing w c := by
  intro hc r hr
  by_cases E:r=p
  · subst r
    exact hc q (by rw [Function.update_of_ne hpq.symm,hv.symm,hr])
  · exact hc r (by rwa [Function.update_of_ne E])

/-- Fill a missing letter without changing any other missing-letter
    witness. If the successor of the duplicated letter is missing, fill
    it first; update the earlier of the duplicate occurrences. This
    works for any alphabet size, regardless of the number of gaps. -/
theorem fill_one {m k:Nat} {w:Word m k} (hf:Free w)
    (a0:Fin (k+1)) (ha0:Missing w a0)
    (i j:Fin m) (hij:i<j) (hv:w i=w j) :
    ∃ a,Missing w a ∧ Free (Function.update w i a) ∧
      ¬ Missing (Function.update w i a) a := by
  classical
  let b:=w i
  let a:=if Missing w (b+1) then b+1 else a0
  have ha:Missing w a:=by
    dsimp [a];split <;> assumption
  refine ⟨a,ha,?_,fun H=>H i (by simp)⟩
  intro c hc
  have ho:Missing w c:=missing_update (ne_of_lt hij) hv a c hc
  have hca:c≠a:=fun E=>hc i (by simp [E])
  have H:c≠b+1:=by
    intro E;subst c
    apply hca
    simp [a,ho]
  obtain ⟨x,y,hxy,hx,hy⟩:=hf c ho
  have hxi:x≠i:=by
    intro E;subst x
    apply H
    change c=w i+1
    rw [hx,sub_add_cancel]
  by_cases hyi:y=i
  · subst y
    exact ⟨x,j,lt_trans hxy hij,by rwa [Function.update_of_ne hxi],
      by rw [Function.update_of_ne (ne_of_gt hij),←hv,hy]⟩
  · exact ⟨x,y,hxy,by rwa [Function.update_of_ne hxi],by rwa [Function.update_of_ne hyi]⟩

theorem duplicate_of_missing {m k:Nat} (hm:k+1≤m) {w:Word m k} {a:Fin (k+1)}
    (ha:Missing w a):∃ i j,i<j∧w i=w j:=by
  classical
  by_contra! H
  have inj:Function.Injective w:=by
    intro i j E
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact H i j h E
    · exact H j i h E.symm
  have C:(Finset.univ.image w).card=m:=by rw [Finset.card_image_of_injective _ inj];simp
  have sub:Finset.univ.image w ⊂ (Finset.univ:Finset (Fin (k+1))) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    intro E
    have M:a∈Finset.univ.image w:=by rw [E];simp
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp M
    exact ha i hi
  have K:=Finset.card_lt_card sub
  simp [C] at K
  omega

inductive Walk {m k:Nat} : Word m k→Word m k→Prop where
  | refl (s):Walk s s
  | step {s t} (H:Walk s t) (p:Fin m) (a:Fin (k+1))
      (ht:Free (Function.update t p a)):Walk s (Function.update t p a)

/-- Every free word on any cyclic alphabet, at least as long as the
    alphabet size, can be made surjective by single-coordinate edits
    that remain free. -/
theorem free_to_surj {m k:Nat} (hm:k+1≤m) {w:Word m k} (hf:Free w) :
    ∃ v,Function.Surjective v ∧ Walk w v := by
  classical
  induction M:k+1-(Finset.univ.image w).card using Nat.strong_induction_on generalizing w with
  | h M ih =>
    by_cases H:Function.Surjective w
    · exact ⟨w,H,Walk.refl w⟩
    · obtain ⟨a,ha⟩:∃ a,Missing w a:=by simpa [Function.Surjective,Missing,not_forall,not_exists] using H
      obtain ⟨i,j,hij,hv⟩:=duplicate_of_missing hm ha
      obtain ⟨b,hb,hf',hnew⟩:=fill_one hf a ha i j hij hv
      let u:=Function.update w i b
      have sub:Finset.univ.image w ⊂ Finset.univ.image u:=by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro c hc
          obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hc
          apply Finset.mem_image.mpr
          by_cases E:p=i
          · subst p
            exact ⟨j,Finset.mem_univ j,by rw [show u j=Function.update w i b j from rfl,Function.update_of_ne (ne_of_gt hij),←hv,hp]⟩
          · exact ⟨p,Finset.mem_univ p,by rwa [show u p=Function.update w i b p from rfl,Function.update_of_ne E]⟩
        · intro E
          have hb':b∈Finset.univ.image u:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [u]⟩
          rw [←E] at hb'
          obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hb'
          exact hb p hp
      have C:=Finset.card_lt_card sub
      have C2:(Finset.univ.image u).card≤k+1:=by
        simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.image u))
      obtain ⟨v,hv,R⟩:=ih (k+1-(Finset.univ.image u).card) (by omega) hf' rfl
      -- concatenate the initial safe edit and the inductive walk
      have start:Walk w u:=Walk.step (Walk.refl w) i b hf'
      have trans {s t z:Word m k}(A:Walk s t)(B:Walk t z):Walk s z:=by
        induction B with
        | refl=>exact A
        | step H p a ht ih=>exact Walk.step ih p a ht
      exact ⟨v,hv,trans start R⟩
end GenericFree
#print axioms GenericFree.fill_one
#print axioms GenericFree.free_to_surj

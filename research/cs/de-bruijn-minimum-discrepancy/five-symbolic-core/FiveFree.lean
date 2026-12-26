import FivePairGadget
import Mathlib.Tactic
namespace FiveFree
open FivePairGadget

/-- A free five-letter profile permits all star colors. The other four
    letters split into two adjacent pairs, and the other three contain
    an adjacent pair, so the upper bounds follow from the lower ones. -/
theorem star_safe (n : Nat) (h : Fin 5 → Nat) (hMass : ∑ a,h a=n)
    (hMin : ∀ a, 1≤h a+h (a+1)) (anchor depth : Fin 5) :
    Safe n (fun a=>h a+(1+(if a=anchor then 1 else 0)-(if a=depth then 1 else 0))) := by
  simp only [Fin.sum_univ_five] at hMass
  have h01 : 1≤h 0+h 1 := by exact hMin 0
  have h12 : 1≤h 1+h 2 := by exact hMin 1
  have h23 : 1≤h 2+h 3 := by exact hMin 2
  have h34 : 1≤h 3+h 4 := by exact hMin 3
  have h40 : 1≤h 4+h 0 := by exact hMin 4
  have S : ∀ a, h a+2≤n := by
    intro a; fin_cases a
    · change h 0+2≤n; omega
    · change h 1+2≤n; omega
    · change h 2+2≤n; omega
    · change h 3+2≤n; omega
    · change h 4+2≤n; omega
  have P : ∀ a, h a+h (a+1)+1≤n := by
    intro a; fin_cases a
    · change h 0+h 1+1≤n; omega
    · change h 1+h 2+1≤n; omega
    · change h 2+h 3+1≤n; omega
    · change h 3+h 4+1≤n; omega
    · change h 4+h 0+1≤n; omega
  constructor
  · intro a
    have Ha := S a
    dsimp only
    split <;> split <;> omega
  · intro a
    have Ha := P a
    have Hb := hMin a
    have H : a≠a+1 := by intro E; have := (add_left_cancel (show a+0=a+1 by simpa using E)); exact (by decide : (0:Fin 5)≠1) this
    dsimp only
    split <;> split <;> split <;> split <;>
      first | omega | (exfalso; apply H; solve_by_elim)

def Missing {m : Nat} (w : Fin m → Fin 5) (a : Fin 5) : Prop := ∀ i,w i≠a
def Witness {m : Nat} (w : Fin m → Fin 5) (a : Fin 5) : Prop :=
    ∃ i j : Fin m, i<j ∧ w i=a-1 ∧ w j=a+1
def Free {m : Nat} (w : Fin m → Fin 5) : Prop := ∀ a,Missing w a → Witness w a

/-- A duplicated letter may be changed to a missing letter without
    destroying freeness, if at most one other letter is missing. -/
theorem fill_missing {m : Nat} {w : Fin m → Fin 5} (hf : Free w)
    (a t : Fin 5) (ha : Missing w a)
    (hother : ∀ c, Missing w c → c=a ∨ c=t)
    (i j : Fin m) (hij : i≠j) (hijv : w i=w j) :
    ∃ p : Fin m, (p=i ∨ p=j) ∧ Free (Function.update w p a) ∧
      ¬ Missing (Function.update w p a) a := by
  have preserve (p q : Fin m) (hpq : p≠q) (hv : w p=w q)
      (hwit : Missing w t → ∃ x y : Fin m, x<y ∧ w x=t-1 ∧ w y=t+1 ∧ x≠p ∧ y≠p) :
      Free (Function.update w p a) ∧ ¬ Missing (Function.update w p a) a := by
    have Hnot : ¬ Missing (Function.update w p a) a := by
      intro H; exact H p (by simp)
    refine ⟨?_,Hnot⟩
    intro c hc
    have Hold : Missing w c := by
      intro r hr
      by_cases E : r=p
      · subst r
        exact hc q (by rw [Function.update_of_ne hpq.symm,hv.symm,hr])
      · exact hc r (by rwa [Function.update_of_ne E])
    rcases hother c Hold with h|h
    · subst c; exact False.elim (Hnot hc)
    · subst c
      obtain ⟨x,y,hxy,hx,hy,hxp,hyp⟩ := hwit Hold
      exact ⟨x,y,hxy,by rwa [Function.update_of_ne hxp],by rwa [Function.update_of_ne hyp]⟩
  by_cases ht : Missing w t
  · obtain ⟨x,y,hxy,hx,hy⟩ := hf t ht
    by_cases hi : x≠i ∧ y≠i
    · exact ⟨i,Or.inl rfl,preserve i j hij hijv (fun _=>⟨x,y,hxy,hx,hy,hi.1,hi.2⟩)⟩
    · have Hneq : t-1 ≠ t+1 := by fin_cases t <;> decide
      have hj : x≠j ∧ y≠j := by
        have HH : x=i ∨ y=i := by tauto
        rcases HH with hi | hi
        · subst x
          constructor
          · exact hij
          · intro H; subst y; exact Hneq (hx.symm.trans (hijv.trans hy))
        · subst y
          constructor
          · intro H; subst x; exact Hneq (hx.symm.trans (hijv.symm.trans hy))
          · exact hij
      exact ⟨j,Or.inr rfl,preserve j i hij.symm hijv.symm (fun _=>⟨x,y,hxy,hx,hy,hj.1,hj.2⟩)⟩
  · exact ⟨i,Or.inl rfl,preserve i j hij hijv (fun H=>False.elim (ht H))⟩

theorem missing_neigh {m:Nat} {w:Fin m→Fin 5} (hf:Free w) {a:Fin 5}
    (ha:Missing w a) : ¬Missing w (a-1) ∧ ¬Missing w (a+1) := by
  obtain ⟨i,j,_,hi,hj⟩:=hf a ha
  exact ⟨fun H=>H i hi,fun H=>H j hj⟩

theorem other_missing {m:Nat} {w:Fin m→Fin 5} (hf:Free w) {a:Fin 5}
    (ha:Missing w a) : ∃ t,∀ c,Missing w c → c=a ∨ c=t := by
  have hn:=missing_neigh hf ha
  have others (c:Fin 5) (hc:Missing w c) : c=a ∨ c=a+2 ∨ c=a+3 := by
    have h1:c≠a-1:=fun E=>hn.1 (E ▸ hc)
    have h2:c≠a+1:=fun E=>hn.2 (E ▸ hc)
    revert h1 h2
    fin_cases a <;> fin_cases c <;> decide
  by_cases H:Missing w (a+2)
  · refine ⟨a+2,?_⟩
    intro c hc
    rcases others c hc with E|E|E
    · exact Or.inl E
    · exact Or.inr E
    · have h:= (missing_neigh hf H).2
      exact False.elim (h (by rw [show a+2+1=a+3 by fin_cases a <;> decide]; rwa [←E]))
  · refine ⟨a+3,?_⟩
    intro c hc
    rcases others c hc with E|E|E
    · exact Or.inl E
    · exact False.elim (H (E ▸ hc))
    · exact Or.inr E

theorem duplicate_of_missing {m:Nat} (hm:5≤m) {w:Fin m→Fin 5} {a:Fin 5}
    (ha:Missing w a) : ∃ i j, i≠j ∧ w i=w j := by
  classical
  by_contra! H
  have inj : Function.Injective w := by
    intro i j E; by_contra hn; exact H i j hn E
  have C : (Finset.univ.image w).card=m := by rw [Finset.card_image_of_injective _ inj]; simp
  have sub : Finset.univ.image w ⊂ (Finset.univ:Finset (Fin 5)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    intro E
    have M:a∈Finset.univ.image w := by rw [E];simp
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp M
    exact ha i hi
  have K:=Finset.card_lt_card sub
  simp [C] at K
  omega

theorem missing_update {m:Nat} {w:Fin m→Fin 5} {p q:Fin m}
    (hpq:p≠q) (hv:w p=w q) (a c:Fin 5) :
    Missing (Function.update w p a) c → Missing w c := by
  intro hc r hr
  by_cases E:r=p
  · subst r
    exact hc q (by rw [Function.update_of_ne hpq.symm,hv.symm,hr])
  · exact hc r (by rwa [Function.update_of_ne E])

inductive FreeWalk {m:Nat} : (Fin m→Fin 5)→(Fin m→Fin 5)→Prop where
  | refl (s) : FreeWalk s s
  | step {s t} (H:FreeWalk s t) (p:Fin m) (a:Fin 5)
      (ht:Free (Function.update t p a)) : FreeWalk s (Function.update t p a)

theorem free_to_surjective {m:Nat} (hm:5≤m) {w:Fin m→Fin 5} (hf:Free w) :
    ∃ v,Function.Surjective v ∧ FreeWalk w v := by
  classical
  by_cases H:Function.Surjective w
  · exact ⟨w,H,FreeWalk.refl w⟩
  · obtain ⟨a,ha⟩ : ∃ a,Missing w a := by simpa [Function.Surjective,Missing,not_forall,not_exists] using H
    obtain ⟨t,Ht⟩:=other_missing hf ha
    obtain ⟨i,j,hij,hijv⟩:=duplicate_of_missing hm ha
    obtain ⟨p,hp,hf',ha'⟩:=fill_missing hf a t ha Ht i j hij hijv
    let u:=Function.update w p a
    have R:FreeWalk w u:=FreeWalk.step (FreeWalk.refl w) p a hf'
    have Hu:∀ c,Missing u c → c=t := by
      intro c hc
      have ho:Missing w c := by
        rcases hp with he|he
        · subst p; exact missing_update hij hijv a c hc
        · subst p; exact missing_update hij.symm hijv.symm a c hc
      rcases Ht c ho with E|E
      · exact False.elim (ha' (by change Missing u a; rwa [←E]))
      · exact E
    by_cases H:Function.Surjective u
    · exact ⟨u,H,R⟩
    · obtain ⟨b,hb⟩ : ∃ b,Missing u b := by simpa [Function.Surjective,Missing,not_forall,not_exists] using H
      have E:b=t:=Hu b hb
      subst b
      obtain ⟨i',j',hij',hijv'⟩:=duplicate_of_missing hm hb
      obtain ⟨p',hp',hf'',hb'⟩:=fill_missing hf' t t hb (fun c hc=>Or.inl (Hu c hc)) i' j' hij' hijv'
      let v:=Function.update u p' t
      refine ⟨v,?_,FreeWalk.step R p' t hf''⟩
      intro c
      by_contra! H
      have hc:Missing u c := by
        rcases hp' with he|he
        · subst p'; exact missing_update hij' hijv' t c H
        · subst p'; exact missing_update hij'.symm hijv'.symm t c H
      exact hb' (by change Missing v t; rw [←Hu c hc]; exact H)
end FiveFree
#print axioms FiveFree.star_safe
#print axioms FiveFree.fill_missing
#print axioms FiveFree.free_to_surjective

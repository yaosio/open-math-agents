import FiveFree
import Mathlib.Tactic
namespace FiveSurj
open FiveFree

theorem free_of_surj {m:Nat} {w:Fin m→Fin 5} (h:Function.Surjective w) : Free w := by
  intro a ha
  obtain ⟨i,hi⟩:=h a
  exact False.elim (ha i hi)

theorem update_surj {m:Nat} {w:Fin m→Fin 5} (hw:Function.Surjective w)
    {p q:Fin m} (hpq:p≠q) (hv:w p=w q) (a:Fin 5) :
    Function.Surjective (Function.update w p a) := by
  intro b
  obtain ⟨i,hi⟩:=hw b
  by_cases E:i=p
  · subst i
    exact ⟨q,by rwa [Function.update_of_ne hpq.symm,←hv]⟩
  · exact ⟨i,by rwa [Function.update_of_ne E]⟩

theorem duplicate {m:Nat} (hm:5<m) (w:Fin m→Fin 5) :
    ∃ i j, i≠j ∧ w i=w j := by
  by_contra! H
  have I:Function.Injective w:=by intro i j E;by_contra hn;exact H i j hn E
  have C:=Fintype.card_le_of_injective w I
  simp at C
  omega

theorem walk_trans {m:Nat} {s t u:Fin m→Fin 5}
    (A:FreeWalk s t) (B:FreeWalk t u) : FreeWalk s u := by
  induction B with
  | refl => exact A
  | step _ p a h ih => exact FreeWalk.step ih p a h

theorem walk_free {m:Nat} {s t:Fin m→Fin 5} (hs:Free s) (A:FreeWalk s t) : Free t := by
  cases A with
  | refl => exact hs
  | step H p a ht => exact ht

theorem walk_symm {m:Nat} {s t:Fin m→Fin 5} (hs:Free s) (A:FreeWalk s t) : FreeWalk t s := by
  induction A with
  | refl => exact FreeWalk.refl _
  | @step t H p a ht ih =>
    have ht0 := walk_free hs H
    have E:Function.update (Function.update t p a) p (t p)=t := by
      funext i; by_cases J:i=p <;> simp [J]
    have R:FreeWalk (Function.update t p a) t := by
      have K:=FreeWalk.step (FreeWalk.refl (Function.update t p a)) p (t p) (E.symm ▸ ht0)
      rwa [E] at K
    exact walk_trans R ih

/-- Swapping coordinates of a surjective word needs at most four
    single-coordinate edits, all preserving surjectivity. -/
theorem swap_walk {m:Nat} (hm:5<m) (w:Fin m→Fin 5) (hw:Function.Surjective w)
    (i j:Fin m) : FreeWalk w (w ∘ Equiv.swap i j) := by
  classical
  by_cases hij:i=j
  · subst j;simpa using FreeWalk.refl w
  by_cases hab:w i=w j
  · have E:w∘Equiv.swap i j=w := by
      funext p;by_cases A:p=i
      · subst p;simp [hab]
      · by_cases B:p=j
        · subst p;simp [hab]
        · simp [Equiv.swap_apply_of_ne_of_ne A B]
    rw [E];exact FreeWalk.refl w
  have aux (s:Fin m→Fin 5) (hs:Function.Surjective s) (r:Fin m)
      (hri:r≠i) (hrj:r≠j) (hr:s i=s r) : FreeWalk s (s∘Equiv.swap i j) := by
    let u:=Function.update s i (s j)
    have hu:=update_surj hs hri.symm hr (s j)
    let v:=Function.update u j (s i)
    have hji:u j=u i := by simp [u,(Ne.symm hij)]
    have hv:=update_surj hu (Ne.symm hij) hji (s i)
    have E:v=s∘Equiv.swap i j := by
      funext p;by_cases A:p=i
      · subst p;simp [v,u,hij]
      · by_cases B:p=j
        · subst p;simp [v,u,hij]
        · simp [v,u,A,B,Equiv.swap_apply_of_ne_of_ne A B]
    rw [←E]
    exact FreeWalk.step (FreeWalk.step (FreeWalk.refl s) i (s j) (free_of_surj hu)) j (s i) (free_of_surj hv)
  by_cases hi:∃ r, r≠i ∧ w r=w i
  · obtain ⟨r,hri,hr⟩:=hi
    have hrj:r≠j:=by intro E;subst r;exact hab hr.symm
    exact aux w hw r hri hrj hr.symm
  by_cases hj:∃ r, r≠j ∧ w r=w j
  · obtain ⟨r,hrj,hr⟩:=hj
    -- The same two-step swap in reverse coordinate order.
    have hri:r≠i:=by intro E;subst r;exact hab hr
    let u:=Function.update w j (w i)
    have hu:=update_surj hw hrj.symm hr.symm (w i)
    have hji:u i=u j:=by simp [u,hij]
    let v:=Function.update u i (w j)
    have hv:=update_surj hu hij hji (w j)
    have E:v=w∘Equiv.swap i j := by
      funext p;by_cases A:p=i
      · subst p;simp [v,u,hij]
      · by_cases B:p=j
        · subst p;simp [v,u,(Ne.symm hij)]
        · simp [v,u,A,B,Equiv.swap_apply_of_ne_of_ne A B]
    rw [←E]
    exact FreeWalk.step (FreeWalk.step (FreeWalk.refl w) j (w i) (free_of_surj hu)) i (w j) (free_of_surj hv)
  -- Borrow one copy of a third letter, then restore it after the swap.
  obtain ⟨r,q,hrq,hrv⟩:=duplicate hm w
  have hri:r≠i:=by intro E;subst r;exact hi ⟨q,hrq.symm,hrv.symm⟩
  have hrj:r≠j:=by intro E;subst r;exact hj ⟨q,hrq.symm,hrv.symm⟩
  have hqi:q≠i:=by intro E;subst q;exact hi ⟨r,hrq,hrv⟩
  have hqj:q≠j:=by intro E;subst q;exact hj ⟨r,hrq,hrv⟩
  let u:=Function.update w r (w i)
  have hu:=update_surj hw hrq hrv (w i)
  have hru:u i=u r:=by simp [u,hri.symm]
  have R:=aux u hu r hri hrj hru
  let v:=u∘Equiv.swap i j
  have hv:Function.Surjective v:=hu.comp (Equiv.swap i j).surjective
  have hvi:v r=v j:=by simp [v,u,Equiv.swap_apply_of_ne_of_ne hri hrj,hri.symm]
  have hz:=update_surj hv hrj hvi (w r)
  have E:Function.update v r (w r)=w∘Equiv.swap i j := by
    funext p
    by_cases A:p=r
    · subst p;simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
    · by_cases B:p=i
      · subst p;simp [v,u,hri.symm,hrj.symm]
      · by_cases C:p=j
        · subst p;simp [v,u,hri.symm,hrj.symm]
        · simp [v,u,A,B,C,Equiv.swap_apply_of_ne_of_ne B C]
  have R0:FreeWalk w u:=FreeWalk.step (FreeWalk.refl w) r (w i) (free_of_surj hu)
  have R1:FreeWalk w v:=walk_trans R0 R
  have R2:=FreeWalk.step R1 r (w r) (free_of_surj hz)
  rwa [E] at R2

def canonical {m:Nat} (i:Fin m) : Fin 5 :=
  if h:i.val<5 then ⟨i.val,h⟩ else 0

theorem canonical_surj {m:Nat} (hm:5≤m) : Function.Surjective (@canonical m) := by
  intro a
  refine ⟨⟨a.val,by have := a.isLt;omega⟩,?_⟩
  unfold canonical
  rw [dif_pos a.isLt]

theorem prefix_surj {m:Nat} (hm:5≤m) {w:Fin m→Fin 5}
    (H:∀ i,i.val<5→w i=canonical i) : Function.Surjective w := by
  intro a
  let i:Fin m:=⟨a.val,by have := a.isLt;omega⟩
  refine ⟨i,?_⟩
  rw [H i a.isLt]
  unfold canonical;rw [dif_pos a.isLt]

/-- For m>5, all surjective five-letter words lie in one component
    of the single-coordinate-edit graph. -/
theorem surj_to_canonical {m:Nat} (hm:5<m) (w:Fin m→Fin 5)
    (hw:Function.Surjective w) : FreeWalk w (@canonical m) := by
  have Hprefix (t:Nat) (ht:t≤5) :
      ∃ u,Function.Surjective u ∧ FreeWalk w u ∧ ∀ i,i.val<t→u i=canonical i := by
    induction t with
    | zero => exact ⟨w,hw,FreeWalk.refl w,fun i hi=>by omega⟩
    | succ t ih =>
      obtain ⟨u,hu,R,P⟩:=ih (by omega)
      let i:Fin m:=⟨t,by omega⟩
      obtain ⟨j,hj⟩:=hu (canonical i)
      have hJ : t≤j.val := by
        by_contra! H
        have E:=P j H
        have E':canonical j=canonical i:=E.symm.trans hj
        unfold canonical at E'
        rw [dif_pos (by omega),dif_pos (show i.val<5 by change t<5;omega)] at E'
        have V:=congrArg Fin.val E'
        change j.val=t at V
        omega
      let v:=u∘Equiv.swap i j
      refine ⟨v,hu.comp (Equiv.swap i j).surjective,walk_trans R (swap_walk hm u hu i j),?_⟩
      intro p hp
      by_cases hpt:p.val=t
      · have E:p=i:=Fin.ext hpt
        subst p
        simp [v,hj]
      · have hp':p.val<t:=by omega
        have Hpi:p≠i:=fun E=>hpt (congrArg Fin.val E)
        have Hpj:p≠j:=fun E=>by have :=congrArg Fin.val E;omega
        simp [v,Equiv.swap_apply_of_ne_of_ne Hpi Hpj,P p hp']
  obtain ⟨u,hu,R,P⟩:=Hprefix 5 le_rfl
  have Hcomplete (t:Nat) (ht:t≤m-5) :
      ∃ v,FreeWalk u v ∧ ∀ i,i.val<5+t→v i=canonical i := by
    induction t with
    | zero => exact ⟨u,FreeWalk.refl u,by simpa using P⟩
    | succ t ih =>
      obtain ⟨v,Rv,Pv⟩:=ih (by omega)
      let i:Fin m:=⟨5+t,by omega⟩
      let z:=Function.update v i (canonical i)
      have hz:Function.Surjective z:=prefix_surj (by omega) (fun j hj=>by
        have H:j≠i:=fun E=>by have V:=congrArg Fin.val E; change j.val=5+t at V;omega
        rw [show z j=Function.update v i (canonical i) j from rfl,Function.update_of_ne H,Pv j (by omega)])
      refine ⟨z,FreeWalk.step Rv i (canonical i) (free_of_surj hz),?_⟩
      intro p hp
      by_cases E:p=i
      · subst p;simp [z]
      · have Hv:p.val<5+t:=by
          have Hp:p.val≠5+t:=fun V=>E (Fin.ext V)
          omega
        simp [z,E,Pv p Hv]
  obtain ⟨v,Rv,Pv⟩:=Hcomplete (m-5) le_rfl
  have E:v=canonical:=by funext i;exact Pv i (by have :=i.isLt;omega)
  rw [←E]
  exact walk_trans R Rv

theorem free_connected {m:Nat} (hm:5<m) {s t:Fin m→Fin 5}
    (hs:Free s) (ht:Free t) : FreeWalk s t := by
  obtain ⟨u,hu,Ru⟩:=free_to_surjective (by omega) hs
  obtain ⟨v,hv,Rv⟩:=free_to_surjective (by omega) ht
  have A:=walk_trans Ru (surj_to_canonical hm u hu)
  have B:=walk_trans Rv (surj_to_canonical hm v hv)
  exact walk_trans A (walk_symm ht B)
end FiveSurj
#print axioms FiveSurj.swap_walk
#print axioms FiveSurj.free_connected

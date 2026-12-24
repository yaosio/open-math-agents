import IntervalTokens
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

noncomputable def intervalWords (n:ℕ):Finset (List Bool) := by
  classical
  exact (range (n+1)).biUnion fun j => (univ : Finset (Fin j→Bool)).image List.ofFn

theorem mem_intervalWords {n:ℕ} {w:List Bool}:
    w∈intervalWords n ↔ w.length≤n := by
  classical
  simp only [intervalWords,mem_biUnion,mem_range,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,f,rfl⟩
    rw [List.length_ofFn]
    omega
  · intro h
    exact ⟨w.length,by omega,w.get,List.ofFn_get w⟩

noncomputable def intervalTokens (P:SPO α) (k:ℕ):Finset (IntervalToken α) := by
  classical
  exact ((univ : Finset (α→Fin 3)) ×ˢ intervalWords (Fintype.card α)).filter (IntervalValid P k)

theorem mem_intervalTokens {P:SPO α} {k:ℕ} {t:IntervalToken α}:
    t∈intervalTokens P k ↔ IntervalValid P k t := by
  classical
  simp only [intervalTokens,mem_filter,mem_product,mem_univ,true_and,mem_intervalWords]
  exact ⟨And.right,fun h=>⟨h.2.2.2.2,h⟩⟩

noncomputable def intervalMap (x y:α) (t:IntervalToken α):IntervalToken α ⊕ IntervalToken α := by
  classical
  exact if t.1 x=1 ∧ t.1 y=1 then
    match t.2 with
    | []=>Sum.inl t
    | v::w=>Sum.inr (moveInterval t.1 x y (if v then 0 else 2),w)
  else if t.1 x≤t.1 y then Sum.inl t else Sum.inr t

noncomputable def intervalUnmap (x y:α):IntervalToken α ⊕ IntervalToken α→IntervalToken α
  | .inl t=>t
  | .inr t=>if t.1 x=t.1 y then
      (moveInterval t.1 x y 1,(if t.1 x=0 then true else false)::t.2)
    else t

theorem moveInterval_restore {s:α→Fin 3} {x y:α} (b:Fin 3)
    (hx:s x=1) (hy:s y=1):
    moveInterval (moveInterval s x y b) x y 1=s := by
  funext z
  unfold moveInterval
  by_cases hz:z=x∨z=y
  · rcases hz with rfl|rfl <;> simp [hx,hy]
  · simp [hz]

theorem intervalMap_leftInverse {P:SPO α} {k:ℕ} {t:IntervalToken α} {x y:α}
    (h:IntervalValid P k t) (hne:x≠y):
    intervalUnmap x y (intervalMap x y t)=t := by
  classical
  rcases t with ⟨s,w⟩
  by_cases hm:s x=1 ∧ s y=1
  · obtain ⟨hx,hy⟩:=hm
    cases w with
    | nil=>exact False.elim ((intervalToken_nonempty_word h hne hx hy) rfl)
    | cons v w=>
      cases v <;> simp [intervalMap,intervalUnmap,hx,hy,moveInterval_restore _ hx hy,
        show moveInterval s x y 0 x=0 by simp [moveInterval],
        show moveInterval s x y 0 y=0 by simp [moveInterval],
        show moveInterval s x y 2 x=2 by simp [moveInterval],
        show moveInterval s x y 2 y=2 by simp [moveInterval]]
  · by_cases hxy:s x≤s y
    · simp [intervalMap,intervalUnmap,hm,hxy]
    · have hn:s x≠s y:=fun e=>hxy (e ▸ le_rfl)
      simp [intervalMap,intervalUnmap,hm,hxy,hn]

theorem intervalMap_valid {P:SPO α} {k:ℕ} {t:IntervalToken α} {x y:α}
    (h:IntervalValid P k t) (hne:x≠y) (hxy:¬P.le y x) (hyx:¬P.le x y):
    intervalMap x y t∈(intervalTokens (P.add x y) k).disjSum (intervalTokens (P.add y x) k) := by
  classical
  rcases t with ⟨s,w⟩
  by_cases hm:s x=1∧s y=1
  · obtain ⟨hx,hy⟩:=hm
    cases w with
    | nil=>exact False.elim ((intervalToken_nonempty_word h hne hx hy) rfl)
    | cons v w=>
      have hh:=(intervalToken_move h hne hx hy hxy hyx).2
      rw [intervalMap]
      simp only [Prod.fst,Prod.snd,hx,hy,and_self,if_true,Finset.mem_disjSum]
      exact Or.inr ⟨_,mem_intervalTokens.mpr hh,rfl⟩
  · by_cases h0:s x≤s y
    · have hh:IntervalValid (P.add x y) k (s,w):=
        ⟨intervalBlocks_add h.1 hxy h0 hm,h.2⟩
      simp only [intervalMap,Prod.fst,hm,if_false,h0,if_true,Finset.mem_disjSum]
      exact Or.inl ⟨_,mem_intervalTokens.mpr hh,rfl⟩
    · have h1:s y≤s x:=le_of_not_ge h0
      have h2:¬(s y=1∧s x=1):=fun z=>hm z.symm
      have hh:IntervalValid (P.add y x) k (s,w):=
        ⟨intervalBlocks_add h.1 hyx h1 h2,h.2⟩
      simp only [intervalMap,Prod.fst,hm,if_false,h0,Finset.mem_disjSum]
      exact Or.inr ⟨_,mem_intervalTokens.mpr hh,rfl⟩

theorem intervalTokens_subadd (P:SPO α) (k:ℕ) (x y:α)
    (hne:x≠y) (hxy:¬P.le y x) (hyx:¬P.le x y):
    (intervalTokens P k).card≤(intervalTokens (P.add x y) k).card+
      (intervalTokens (P.add y x) k).card := by
  classical
  rw [←Finset.card_disjSum]
  apply Finset.card_le_card_of_injOn (intervalMap x y)
  · intro t ht
    exact intervalMap_valid (mem_intervalTokens.mp ht) hne hxy hyx
  · intro t ht u hu he
    have h1:=intervalMap_leftInverse (mem_intervalTokens.mp ht) hne
    have h2:=intervalMap_leftInverse (mem_intervalTokens.mp hu) hne
    rw [he,h2] at h1
    exact h1.symm

#print axioms intervalTokens_subadd
end LB

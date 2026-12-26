import PathDouble

namespace CycleCut
open CycleSplice

theorem chain_split {A : Type} (a b:A) (l:List A) :
    (a,b)∈chain l ↔ ∃ p q,l=p++a::b::q := by
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [chain,List.not_mem_nil,false_iff]
      intro ⟨p,q,h⟩
      have H := congrArg List.length h
      simp at H
      omega
    | cons y l =>
      rw [show chain (x::y::l)=(x,y)::chain (y::l) from rfl,List.mem_cons]
      constructor
      · intro h
        rcases h with h|h
        · have ha := congrArg Prod.fst h
          have hb := congrArg Prod.snd h
          exact ⟨[],l,by change a=x at ha; change b=y at hb; simp [ha,hb]⟩
        · obtain ⟨p,q,hp⟩ := ih.mp h
          exact ⟨x::p,q,by simp only [List.cons_append]; rw [←hp]⟩
      · intro ⟨p,q,h⟩
        cases p with
        | nil =>
          left
          simp only [List.nil_append,List.cons.injEq] at h
          exact Prod.ext h.1.symm h.2.1.symm
        | cons z p =>
          right
          apply ih.mpr
          simp only [List.cons_append,List.cons.injEq] at h
          exact ⟨p,q,h.2⟩

theorem last_mem {A:Type} (l:List A) (h:l≠[]) : l.getLast h ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      apply List.mem_cons.mpr
      right
      rw [List.getLast_cons (by simp : b::l≠[])]
      exact ih (by simp)

theorem chain_not_last {A:Type} (l:List A) (hl:l≠[]) (nd:l.Nodup) (b:A) :
    (l.getLast hl,b)∉chain l := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp [chain]
    | cons c l =>
      have hn : c::l≠[] := by simp
      rw [List.getLast_cons hn]
      have H := List.nodup_cons.mp nd
      simp only [chain,List.mem_cons,not_or]
      refine ⟨?_,ih hn H.2⟩
      intro h
      have he := congrArg Prod.fst h
      change (c::l).getLast hn=a at he
      exact H.1 (he ▸ last_mem (c::l) hn)

structure Cut (A:Type) (l:List A) (u v:A) where
  row : List A
  perm : row.Perm l
  start : row.head?=some v
  finish : row.getLast?=some u
  arcs : ∀ (a b:A) (hl:l≠[]), (a,b)∈chain row ↔ (a,b)∈closed l hl ∧ (a,b)≠(u,v)

-- A cycle represented by X++Y cut between X and Y is Y++X.
def rotate_cross {A:Type} (X Y:List A) (hx:X≠[]) (hy:Y≠[])
    (nd:(X++Y).Nodup) : Cut A (X++Y) (X.getLast hx) (Y.head hy) := by
  let u:=X.getLast hx
  let v:=Y.head hy
  have p : (Y++X).Perm (X++Y) := List.perm_append_comm
  have hn : (Y++X)≠[] := by cases Y <;> simp_all
  have nd' := p.nodup_iff.mpr nd
  refine ⟨Y++X,p,?_,?_,?_⟩
  · rw [List.head?_append,List.head?_eq_some_head hy]
    rfl
  · rw [List.getLast?_append,List.getLast?_eq_some_getLast hx]
    rfl
  · intro a b hl
    have H : (u,v)∉chain (Y++X) := by
      have h:=chain_not_last (Y++X) hn nd' v
      rw [List.getLast_append_right hx] at h
      exact h
    have E : (a,b)∈closed (X++Y) hl ↔ (a,b)∈chain (Y++X) ∨ (a,b)=(u,v) := by
      rw [two_cycle_join X Y hx hy hl,chain_append Y X hy hx]
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro h
        rcases h with ((h|h)|h)|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
      · intro h
        rcases h with ((h|h)|h)|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
    rw [E]
    constructor
    · intro h
      refine ⟨Or.inl h,?_⟩
      intro he
      exact H (he ▸ h)
    · intro ⟨h,hne⟩
      exact h.elim id (fun he=>False.elim (hne he))

theorem cut_at {A:Type} (l:List A) (hl:l≠[]) (nd:l.Nodup) (u v:A)
    (h:(u,v)∈closed l hl) : Nonempty (Cut A l u v) := by
  unfold closed at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨p,q,hpq⟩ := (chain_split u v l).mp h
    have hx : p++[u]≠[] := by simp
    have hy : v::q≠[] := by simp
    have he : l=(p++[u])++v::q := by simp [hpq,List.append_assoc]
    rw [he] at nd ⊢
    have H := rotate_cross (p++[u]) (v::q) hx hy nd
    have hu : (p++[u]).getLast hx=u := by
      have H := List.getLast?_eq_some_getLast hx
      rw [List.getLast?_concat] at H
      exact (Option.some.inj H).symm
    have hv : (v::q).head hy=v := by rfl
    rw [hu,hv] at H
    exact ⟨H⟩
  · have he := List.mem_singleton.mp h
    have hu : u=l.getLast hl := congrArg Prod.fst he
    have hv : v=l.head hl := congrArg Prod.snd he
    refine ⟨⟨l,.refl l,?_,?_,?_⟩⟩
    · rw [hv,List.head?_eq_some_head hl]
    · rw [hu,List.getLast?_eq_some_getLast hl]
    · intro a b hn
      unfold closed
      simp only [List.mem_append,List.mem_singleton]
      have H : (u,v)∉chain l := by
        rw [hu]
        exact chain_not_last l hl nd v
      rw [←hu,←hv]
      constructor
      · intro h
        exact ⟨Or.inl h,fun e=>H (e ▸ h)⟩
      · intro ⟨h,ne⟩
        exact h.elim id (fun e=>False.elim (ne e))

end CycleCut

#print axioms CycleCut.cut_at

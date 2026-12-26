import Mathlib.Tactic
namespace IntegerLiftUniqueness
set_option maxHeartbeats 0

/-- If one transfers the unique -3 lift of a ternary difference
necklace to another centered 2 entry, the corresponding integer word
is (up to a common translation) suffix ++ (prefix-4).
If both cuts give ternary words, this forces two constant runs:
prefix all 2, suffix all 0. -/
theorem second_cut_two_runs (p q:List Int) (hp:p≠[]) (hq:q≠[])
    (range:∀x∈p++q,0≤x∧x≤2)
    (width:∀x∈q++p.map (fun a=>a-4),∀y∈q++p.map (fun a=>a-4),x-y≤2):
    (∀x∈p,x=2)∧(∀y∈q,y=0):=by
  have Ep:∃x,x∈p:=by
    cases p with
    | nil=>contradiction
    | cons x xs=>exact ⟨x,by simp⟩
  have Eq:∃x,x∈q:=by
    cases q with
    | nil=>contradiction
    | cons x xs=>exact ⟨x,by simp⟩
  constructor
  · intro x hx
    obtain ⟨y,hy⟩:=Eq
    have X:=range x (List.mem_append_left _ hx)
    have Y:=range y (List.mem_append_right _ hy)
    have H:=width y (List.mem_append_left _ hy) (x-4)
      (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    omega
  · intro y hy
    obtain ⟨x,hx⟩:=Ep
    have X:=range x (List.mem_append_left _ hx)
    have Y:=range y (List.mem_append_right _ hy)
    have H:=width y (List.mem_append_left _ hy) (x-4)
      (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    omega

theorem second_cut_shape (p q:List Int) (hp:p≠[]) (hq:q≠[])
    (range:∀x∈p++q,0≤x∧x≤2)
    (width:∀x∈q++p.map (fun a=>a-4),∀y∈q++p.map (fun a=>a-4),x-y≤2):
    p=List.replicate p.length 2∧q=List.replicate q.length 0:=by
  obtain ⟨P,Q⟩:=second_cut_two_runs p q hp hq range width
  have E (l:List Int) (a:Int) (H:∀x∈l,x=a):l=List.replicate l.length a:=by
    induction l with
    | nil=>rfl
    | cons x xs ih=>
      have H1:x=a:=H x (by simp)
      rw [H1,List.length_cons,List.replicate_succ,←ih (fun y hy=>H y (by simp [hy]))]
  exact ⟨E p 2 P,E q 0 Q⟩

end IntegerLiftUniqueness
#print axioms IntegerLiftUniqueness.second_cut_shape

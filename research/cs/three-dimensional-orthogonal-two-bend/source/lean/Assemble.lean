import BlockGluing
import FitGadgets
import OMAReductions.R_e_topp46_3d_orth_2bend_R1
import Mathlib.Tactic

namespace OrthAssemble
open OMA.S_e_topp46_3d_orth_2bend
open OMA.R_e_topp46_3d_orth_2bend_R1
open OrthBlock
open Finset

def orderedPath {k : Nat} (r : Fin k → Fin k → Set Point) (u v : Fin k) : Set Point :=
  if u < v then r u v else r v u

lemma unoriented {k : Nat} {G : SimpleGraph (Fin k)} {p : Fin k → Point}
    {r : Fin k → Fin k → Set Point} (d : Drawing G p r) {u v : Fin k} (e : G.Adj u v) :
    Route (p u) (p v) (orderedPath r u v) ∧
    (∀ w, p w ∈ orderedPath r u v → w = u ∨ w = v) ∧
    ∀ s t, G.Adj s t → (u,v) ≠ (s,t) → (u,v) ≠ (t,s) →
      ∀ z, z ∈ orderedPath r u v → z ∈ orderedPath r s t →
      ∃ w, (w=u ∨ w=v) ∧ (w=s ∨ w=t) ∧ z=p w := by
  by_cases uv : u < v
  · have h := d.2 u v uv e
    simp only [orderedPath,uv,if_true]
    refine ⟨h.1,h.2.1,?_⟩
    intro s t adj ne ne' z a b
    by_cases st : s < t
    · exact h.2.2 s t st adj ne z a (by simpa [orderedPath,st] using b)
    · have ts : t < s := lt_of_le_of_ne (le_of_not_gt st) adj.ne.symm
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 t s ts adj.symm ne' z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw,hw'.symm,eq⟩
  · have vu : v < u := lt_of_le_of_ne (le_of_not_gt uv) e.ne.symm
    have h := d.2 v u vu e.symm
    simp only [orderedPath,uv,if_false]
    refine ⟨route_rev h.1,fun w hw => (h.2.1 w hw).symm,?_⟩
    intro s t adj ne ne' z a b
    by_cases st : s < t
    · have neq : (v,u) ≠ (s,t) := by
        intro h
        exact ne' (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 s t st adj neq z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw.symm,hw',eq⟩
    · have ts : t < s := lt_of_le_of_ne (le_of_not_gt st) adj.ne.symm
      have neq : (v,u) ≠ (t,s) := by
        intro h
        exact ne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 t s ts adj.symm neq z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw.symm,hw'.symm,eq⟩

variable {n m : Nat} (G : SimpleGraph (Fin n)) (blk : Fin n → Fin m)
variable (k : Fin m → Nat) (lab : ∀ b, {v : Fin n // blk v = b} ≃ Fin (k b))
variable (shape : ∀ b, SimpleGraph (Fin (k b)))
variable (S : ∀ b, Finset (Fin (k b))) (X : ∀ b, Fin (k b) → Int)
variable (Y Z : Fin m → Int) (sgn : ∀ b, Fin (k b) → Bool)

def ix (v : Fin n) (b : Fin m) (h : blk v = b) : Fin (k b) := lab b ⟨v,h⟩

/-- Given a finite labeled block decomposition and compatible terminal keys,
assemble the entire graph. This statement separates all geometry from
the combinatorics that chooses the terminal labels, signs, and heights. -/
theorem assemble
    (placed : ∀ b, FitGadgets.Placed (shape b) (S b) (X b) (Y b) (Z b) (sgn b))
    (adj : ∀ u v, G.Adj u v → ∀ b (hu : blk u = b) (hv : blk v = b),
      (shape b).Adj (ix blk k lab u b hu) (ix blk k lab v b hv))
    (nonisolated : ∀ a, ∃ b, G.Adj a b ∧ blk a = blk b)
    (Ysep : ∀ b c, b ≠ c → ∀ y, Y b-15 ≤ y → y ≤ Y b+15 → Y c-15 ≤ y → y ≤ Y c+15 → False)
    (keys : ∀ u v, outEdge G blk u v →
      X (blk u) (ix blk k lab u (blk u) rfl) = X (blk v) (ix blk k lab v (blk v) rfl))
    (unique : ∀ u v s t, outEdge G blk u v → outEdge G blk s t → (u,v) ≠ (s,t) →
      X (blk u) (ix blk k lab u (blk u) rfl) ≠ X (blk s) (ix blk k lab s (blk s) rfl))
    (terminal : ∀ u v, outEdge G blk u v →
      ix blk k lab u (blk u) rfl ∈ S (blk u) ∧ ix blk k lab v (blk v) rfl ∈ S (blk v))
    (height : Fin n → Fin n → Int)
    (gap : ∀ u v, outEdge G blk u v → ∀ b, ¬ (Z b-15 ≤ height u v ∧ height u v ≤ Z b+15))
    (direction : ∀ u v, outEdge G blk u v → ∀ w, w = u ∨ w = v →
      if sgn (blk w) (ix blk k lab w (blk w) rfl) then Z (blk w)+15 < height u v
      else height u v < Z (blk w)-15) :
    ∃ p r, Drawing G p r := by
  classical
  choose q r d hx bounds pathbounds ray using placed
  let p (v : Fin n) := q (blk v) (ix blk k lab v (blk v) rfl)
  let ir (u v : Fin n) : Set Point := if eq : blk v = blk u then
    orderedPath (r (blk u)) (ix blk k lab u (blk u) rfl) (ix blk k lab v (blk u) eq) else ∅
  have peq (v : Fin n) (b : Fin m) (h : blk v = b) :
      p v = q b (ix blk k lab v b h) := by subst b; rfl
  have req (u v : Fin n) (b : Fin m) (hu : blk u = b) (hv : blk v = b) :
      ir u v = orderedPath (r b) (ix blk k lab u b hu) (ix blk k lab v b hv) := by
    subst b
    simp [ir,hv]
  have vY (v : Fin n) : inY (fun b => Y b-15) (fun b => Y b+15) (blk v) (p v 1) :=
    ⟨(bounds _ _).1,(bounds _ _).2.1⟩
  have vZ (v : Fin n) : inZ (fun b => Z b-15) (fun b => Z b+15) (blk v) (p v 2) :=
    (bounds _ _).2.2
  have iBoth (u v : Fin n) (eq : blk u = blk v) (z : Point) (hz : z ∈ ir u v) :
      Y (blk u)-15 ≤ z 1 ∧ z 1 ≤ Y (blk u)+15 ∧
      Z (blk u)-15 ≤ z 2 ∧ z 2 ≤ Z (blk u)+15 := by
    rw [req u v (blk u) rfl eq.symm] at hz
    unfold orderedPath at hz
    split at hz <;> exact pathbounds _ _ _ _ hz
  have index_eq (u v : Fin n) (b : Fin m) (hu : blk u = b) (hv : blk v = b)
      (eq : ix blk k lab u b hu = ix blk k lab v b hv) : u = v :=
    congrArg Subtype.val ((lab b).injective eq)
  have pinj : Function.Injective p := by
    intro u v e
    have eq : blk u = blk v := by
      by_contra ne
      exact Ysep _ _ ne _ (vY u).1 (vY u).2
        (by rw [e]; exact (vY v).1) (by rw [e]; exact (vY v).2)
    apply index_eq u v (blk u) rfl eq.symm
    exact (d (blk u)).1 (by rw [← peq u _ rfl,← peq v _ eq.symm,e])
  have intern : Drawing (inside G blk) p ir := by
    refine ⟨pinj,?_⟩
    intro u v uv e
    have b := e.2
    have lo := unoriented (d (blk u)) (adj u v e.1 (blk u) rfl b.symm)
    refine ⟨?_,?_,?_⟩
    · rw [req u v (blk u) rfl b.symm,peq u _ rfl,peq v _ b.symm]
      exact lo.1
    · intro w hw
      have wy := iBoth u v b (p w) hw
      have wb : blk w = blk u := by
        by_contra ne
        exact Ysep _ _ ne _ (vY w).1 (vY w).2 wy.1 wy.2.1
      rw [req u v (blk u) rfl b.symm,peq w _ wb] at hw
      exact (lo.2.1 _ hw).elim (fun h => Or.inl (index_eq w u _ wb rfl h))
        (fun h => Or.inr (index_eq w v _ wb b.symm h))
    · intro s t st f neq z a aa
      have sb : blk s = blk u := by
        by_contra ne
        have h1 := iBoth u v b z a
        have h2 := iBoth s t f.2 z aa
        exact Ysep _ _ ne _ h2.1 h2.2.1 h1.1 h1.2.1
      have tb : blk t = blk u := f.2.symm.trans sb
      have ne1 : (ix blk k lab u (blk u) rfl, ix blk k lab v (blk u) b.symm) ≠
          (ix blk k lab s (blk u) sb, ix blk k lab t (blk u) tb) := by
        intro h
        exact neq (Prod.ext (index_eq _ _ _ _ _ (congrArg Prod.fst h))
          (index_eq _ _ _ _ _ (congrArg Prod.snd h)))
      have ne2 : (ix blk k lab u (blk u) rfl, ix blk k lab v (blk u) b.symm) ≠
          (ix blk k lab t (blk u) tb, ix blk k lab s (blk u) sb) := by
        intro h
        have eq1 := index_eq u t _ _ _ (congrArg Prod.fst h)
        have eq2 := index_eq v s _ _ _ (congrArg Prod.snd h)
        omega
      rw [req u v (blk u) rfl b.symm] at a
      rw [req s t (blk u) sb tb] at aa
      obtain ⟨i,ia,ib,eq⟩ := lo.2.2 _ _ (adj s t f.1 _ sb tb) ne1 ne2 z a aa
      let w : Fin n := ((lab (blk u)).symm i).val
      have wb : blk w = blk u := ((lab (blk u)).symm i).property
      have wi : ix blk k lab w (blk u) wb = i := (lab (blk u)).apply_symm_apply i
      refine ⟨w,?_,?_,?_⟩
      · rw [← wi] at ia
        exact ia.elim (fun h => Or.inl (index_eq _ _ _ _ _ h)) (fun h => Or.inr (index_eq _ _ _ _ _ h))
      · rw [← wi] at ib
        exact ib.elim (fun h => Or.inl (index_eq _ _ _ _ _ h)) (fun h => Or.inr (index_eq _ _ _ _ _ h))
      · rwa [peq w _ wb,wi]
  have terminalRay (u v : Fin n) (he : outEdge G blk u v) (w : Fin n)
      (hw : w=u ∨ w=v) (z : Point) (hzm : z ∈ vert (p w) (height u v)) :
      z 0 = p w 0 ∧ z 1 = p w 1 ∧
      (if sgn (blk w) (ix blk k lab w (blk w) rfl) then p w 2 ≤ z 2 else z 2 ≤ p w 2) := by
    have a := vert_fixed _ _ _ hzm
    have h := hzm 2
    have dir := direction u v he w hw
    have zz := vZ w
    change min (p w 2) (onHeight (p w) (height u v) 2) ≤ z 2 ∧
      z 2 ≤ max (p w 2) (onHeight (p w) (height u v) 2) at h
    rw [onHeight_two] at h
    refine ⟨a.1,a.2,?_⟩
    change Z (blk w)-15 ≤ p w 2 ∧ p w 2 ≤ Z (blk w)+15 at zz
    split_ifs at dir ⊢ <;> omega
  have terminalMem (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v) :
      ix blk k lab w (blk w) rfl ∈ S (blk w) := by
    rcases hw with hw|hw
    · rw [hw]
      exact (terminal u v he).1
    · rw [hw]
      exact (terminal u v he).2
  have ri (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v)
      (s t : Fin n) (st : s<t) (es : G.Adj s t) (eq : blk s = blk t) (sw : blk s = blk w)
      (z : Point) (hz : z ∈ vert (p w) (height u v)) (hi : z ∈ ir s t) : z = p w := by
    have a := terminalRay u v he w hw z hz
    rw [req s t (blk w) sw (eq.symm.trans sw)] at hi
    unfold orderedPath at hi
    split at hi
    · exact ray _ _ (terminalMem u v he w hw) z a.1 a.2.1 a.2.2 _ _ ‹_› (adj s t es _ sw (eq.symm.trans sw)) hi
    · have revadj := adj t s es.symm (blk w) (eq.symm.trans sw) sw
      exact ray _ _ (terminalMem u v he w hw) z a.1 a.2.1 a.2.2 _ _
        (lt_of_le_of_ne (le_of_not_gt ‹¬ _ < _›) revadj.ne) revadj hi
  -- Vertex clearance follows from any incident edge in its local block.
  -- This is supplied separately below in the global theorem, since arbitrary local
  -- templates could otherwise have an isolated vertex on a ray.
  have vx (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v)
      (a : Fin n) (same : blk a = blk w) (h : p a ∈ vert (p w) (height u v)) : a = w := by
    obtain ⟨b,ab,bb⟩ := nonisolated a
    have hpath (s t : Fin n) (st : s<t) (e : G.Adj s t) (eq : blk s = blk t)
        (sa : s=a ∨ t=a) (sw : blk s = blk w) : p a ∈ ir s t := by
      have route := (intern.2 s t st ⟨e,eq⟩).1
      rcases route with ⟨i,hi,hr⟩ | ⟨c,i,j,hi,hj,ij,hr⟩ | ⟨c,d,i,j,k,hi,hj,hk,ij,jk,dis,hr⟩
      all_goals rw [hr]
      all_goals rcases sa with rfl|rfl
      all_goals try simp only [Set.mem_union]
      all_goals first
        | exact fun _ => ⟨min_le_left _ _,le_max_left _ _⟩
        | exact fun _ => ⟨min_le_right _ _,le_max_right _ _⟩
        | exact Or.inl (fun _ => ⟨min_le_left _ _,le_max_left _ _⟩)
        | exact Or.inr (fun _ => ⟨min_le_right _ _,le_max_right _ _⟩)
        | exact Or.inl (Or.inl (fun _ => ⟨min_le_left _ _,le_max_left _ _⟩))
    apply pinj
    by_cases ht : a<b
    · exact ri u v he w hw a b ht ab bb same _ h (hpath a b ht ab bb (Or.inl rfl) same)
    · have bt : b<a := lt_of_le_of_ne (le_of_not_gt ht) ab.ne.symm
      exact ri u v he w hw b a bt ab.symm bb.symm (bb.symm.trans same) _ h
        (hpath b a bt ab.symm bb.symm (Or.inr rfl) (bb.symm.trans same))
  refine ⟨p,?_⟩
  exact glue G blk p ir (fun b => Y b-15) (fun b => Y b+15) (fun b => Z b-15) (fun b => Z b+15)
    height intern vY vZ (fun b c ne y a h => Ysep b c ne y a.1 a.2 h.1 h.2)
    (fun u v _ _ eq z h => ⟨(iBoth u v eq z h).1,(iBoth u v eq z h).2.1⟩)
    (fun u v _ _ eq z h => (iBoth u v eq z h).2.2)
    (fun u v he => by
      have h := terminal u v he
      exact (hx _ _ h.1).trans ((keys u v he).trans (hx _ _ h.2).symm))
    gap
    (fun u v s t he hs ne => by
      have h := terminal u v he
      have h' := terminal s t hs
      rw [show p u 0 = X (blk u) _ from hx _ _ h.1,show p s 0 = X (blk s) _ from hx _ _ h'.1]
      exact unique u v s t he hs ne)
    vx ri

#print axioms assemble
end OrthAssemble

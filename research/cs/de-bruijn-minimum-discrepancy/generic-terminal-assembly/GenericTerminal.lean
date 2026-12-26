import GenericRegister
import GenericSurj
import GenericReservoirStar
import Mathlib.Tactic
namespace GenericTerminal
open Equiv Equiv.Perm Relation GenericFree GenericSurj GenericRegister GenericReservoirStar

theorem cut_edge {α:Type*} {E:α→α→Prop} {S:α→Prop} {s t:α}
    (H:ReflTransGen E s t) (hs:S s) (ht:¬S t) :
    ∃ x y,S x ∧ ¬S y ∧ E x y := by
  induction H with
  | refl => exact False.elim (ht hs)
  | @tail b c H h ih =>
    by_cases hb:S b
    · exact ⟨b,c,hb,ht,h⟩
    · exact ih hb

def Edge {m k:Nat} (s t:Word m k):Prop :=
  Free s ∧ Free t ∧ ∃ p a,t=Function.update s p a

theorem path_of_walk {m k:Nat} {s t:Word m k} (hs:Free s) (H:Walk s t):
    ReflTransGen Edge s t:=by
  induction H with
  | refl=>exact ReflTransGen.refl
  | step H p a ht ih=>exact ReflTransGen.tail ih ⟨walk_free hs H,ht,p,a,rfl⟩

/-- Once all nonfree orbits and all free neighbors of covered
    nonflexible orbits are covered, no further branching search is
    needed for the remaining free orbits, on ANY alphabet. -/
theorem terminal_extension {m k:Nat} (hm:k+1<m)
    (S Flexible:Word m k→Prop)
    (hclosed:∀ x y,S x→¬Flexible x→Edge x y→S y)
    {s t:Word m k} (hs:Free s) (ht:Free t) (hsi:S s) (hti:¬S t):
    ∃ x y,S x ∧ Flexible x ∧ ¬S y ∧ Edge x y:=by
  obtain ⟨x,y,hx,hy,he⟩:=cut_edge (path_of_walk hs (free_connected hm hs ht)) hsi hti
  refine ⟨x,y,hx,?_,hy,he⟩
  by_contra hn
  exact hy (hclosed x y hx hn he)

theorem rotate_edit {n k:Nat} (s:State n k) (i:Fin (n+1)) (a:Fin (k+1)):
    (F n k^i.val) (Function.update s i a)=
      Function.update ((F n k^i.val) s) 0 a:=by
  funext j
  rw [pow_index _ _ (by have :=i.isLt;omega)]
  by_cases H:j.val+i.val<n+1
  · rw [dif_pos H]
    by_cases J:j=0
    · subst j
      simp
    · rw [Function.update_of_ne J,pow_index _ _ (by have :=i.isLt;omega),dif_pos H]
      apply Function.update_of_ne
      intro E;apply J;apply Fin.ext
      have V:=congrArg Fin.val E
      change j.val+i.val=i.val at V
      change j.val=0
      omega
  · rw [dif_neg H]
    have J:j≠0:=by intro E;subst j;exact H (by simpa using i.isLt)
    rw [Function.update_of_ne J,pow_index _ _ (by have :=i.isLt;omega),dif_neg H]
    congr 1
    apply Function.update_of_ne
    intro E
    have V:=congrArg Fin.val E
    change j.val+i.val-(n+1)=i.val at V
    have :=j.isLt
    omega

/-- Any one-coordinate edit of a free orbit can become an actual
    equal-tail switch compatible with a chosen star reservoir, by
    rotating the edited coordinate to the head and translating h.
    The destination accepts another star reservoir. -/
theorem star_contact {n k:Nat} (s:State n k) (i:Fin (n+1))
    (a anchor depth:Fin (k+1)) :
    ∃ u v:State n k,∃ depth':Fin (k+1),
      (F n k).SameCycle s u ∧
      (F n k).SameCycle (Function.update s i a) v ∧
      (∀ j,j≠0→u j=v j) ∧
      (∀ b,star anchor depth' b=star anchor depth b+
        token b (u 0+1)-token b (v 0+1)):=by
  let x:=(F n k^i.val) s
  let y:=(F n k^i.val) (Function.update s i a)
  let q:=depth-(x 0+1)
  let u:=translate x q
  let v:=translate y q
  let depth':=v 0+1
  have hy:y=Function.update x 0 a:=rotate_edit s i a
  have E:u 0+1=depth:=by dsimp [u,translate,q];abel
  refine ⟨u,v,depth',SameCycle.trans SameCycle.rfl.pow_right (translate_cycle x q),
    SameCycle.trans SameCycle.rfl.pow_right (translate_cycle y q),?_,?_⟩
  · intro j hj
    simp [u,v,translate,hy,Function.update_of_ne hj]
  · intro b
    rw [E]
    change star anchor depth' b=star anchor depth b+token b depth-token b depth'
    unfold GenericReservoirStar.star
    abel
end GenericTerminal
#print axioms GenericTerminal.terminal_extension
#print axioms GenericTerminal.star_contact

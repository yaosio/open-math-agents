import FiveSurj
import FiveRegister
import Mathlib.Tactic
namespace FiveTerminal
open FiveFree FiveSurj
open Relation

/-- A connected graph can be grown from any covered core, provided
    all neighbors of its inflexible vertices have already been covered.
    Only flexible vertices ever need new outgoing work. -/
theorem cut_edge {α:Type*} {E:α→α→Prop} {S:α→Prop} {s t:α}
    (H:ReflTransGen E s t) (hs:S s) (ht:¬S t) :
    ∃ x y,S x ∧ ¬S y ∧ E x y := by
  induction H with
  | refl => exact False.elim (ht hs)
  | @tail b c H h ih =>
    by_cases hb:S b
    · exact ⟨b,c,hb,ht,h⟩
    · exact ih hb

theorem flexible_cut {α:Type*} {E:α→α→Prop} {S Flexible:α→Prop} {s t:α}
    (hclosed:∀ x y,S x→¬Flexible x→E x y→S y)
    (hpath:ReflTransGen E s t) (hs:S s) (ht:¬S t) :
    ∃ x y,S x ∧ Flexible x ∧ ¬S y ∧ E x y := by
  obtain ⟨x,y,hx,hy,he⟩:=cut_edge hpath hs ht
  refine ⟨x,y,hx,?_,hy,he⟩
  by_contra hn
  exact hy (hclosed x y hx hn he)

/-- When the source color is a single transferable token, every
    nonzero edit is compatible with another color after translation.
    This identity is independent of word length. -/
def token (a b:Fin 5) : Int := if a=b then 1 else 0
def star (anchor depth a:Fin 5) : Int := 1+token a anchor-token a depth

theorem transfer (anchor depth old new : Fin 5) :
    ∃ q depth', ∀ a,star anchor depth a + token a (old+q+1) -
      token a (new+q+1)=star anchor depth' a := by
  let q:=depth-(old+1)
  let depth':=new+q+1
  refine ⟨q,depth',?_⟩
  intro a
  have E:old+q+1=depth:=by dsimp [q];abel
  rw [E]
  unfold star
  change 1+token a anchor-token a depth+token a depth-token a depth' =
    1+token a anchor-token a depth'
  abel

def Edge {m:Nat} (s t:Fin m→Fin 5) : Prop :=
  Free s ∧ Free t ∧ ∃ p a,t=Function.update s p a

theorem path_of_freeWalk {m:Nat} {s t:Fin m→Fin 5} (hs:Free s)
    (H:FreeWalk s t) : ReflTransGen Edge s t := by
  induction H with
  | refl => exact ReflTransGen.refl
  | step H p a ht ih => exact ReflTransGen.tail ih ⟨walk_free hs H,ht,p,a,rfl⟩

/-- If the selected subsystem covers the neighbors of all its
    non-star orbits, there is always a free edit leaving a star orbit
    whenever a free word has not yet been included. -/
theorem terminal_extension {m:Nat} (hm:5<m) (Included Flexible:(Fin m→Fin 5)→Prop)
    (hclosed:∀ x y,Included x→¬Flexible x→Edge x y→Included y)
    {s t:Fin m→Fin 5} (hs:Free s) (ht:Free t) (hsi:Included s) (hti:¬Included t) :
    ∃ x y,Included x ∧ Flexible x ∧ ¬Included y ∧ Edge x y :=
  flexible_cut hclosed (path_of_freeWalk hs (free_connected hm hs ht)) hsi hti

end FiveTerminal
#print axioms FiveTerminal.transfer
#print axioms FiveTerminal.terminal_extension

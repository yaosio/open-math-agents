import FiveMarker
import FiveTerminal
import Mathlib.Tactic
namespace FiveRichMarker
open FiveMarker FiveRegister FiveTerminal

def Ternary {n:Nat} (w:State n):Prop := ∀ i,(w i).val≤2
def Rich {n:Nat} (w:State n):Prop :=
  ∀ a:Fin 5,a.val≤2→4≤(Finset.univ.filter (fun i=>w i=a)).card

/-- An intermediate with head marker 3 and at most one other edited
    ternary letter has a unique orbit representative when the original
    word has four copies of each ternary symbol. -/
theorem rich_marker {n:Nat} {w:State n} (hw:Ternary w) (hr:Rich w)
    (j:Fin (n+1)) (hj:j≠0) (d:Fin 5) (hd:d.val≤2) :
    Marker (Function.update (Function.update w 0 3) j d) := by
  classical
  let u:=Function.update (Function.update w 0 3) j d
  have Hu : ∀ i,i≠0→(u i).val≤2 := by
    intro i hi
    by_cases H:i=j
    · subst i;simpa [u] using hd
    · simpa [u,H,hi] using hw i
  refine ⟨?_,Hu,?_⟩
  · simp [u,hj.symm]
  · intro i hi
    let bad:Finset (Fin (n+1)):={0,j,i}
    have hbad:bad.card≤3:=Finset.card_le_three
    have hgt:bad.card<(Finset.univ.filter (fun x=>w x=u i)).card:=
      lt_of_le_of_lt hbad (lt_of_lt_of_le (by decide) (hr (u i) (Hu i hi)))
    obtain ⟨x,hx,hxb⟩:=Finset.exists_mem_notMem_of_card_lt_card hgt
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
    have H:x≠0∧x≠j∧x≠i:=by simpa [bad,not_or] using hxb
    exact ⟨x,H.2.2,by simpa [u,H.1,H.2.1] using hx⟩

def total {n:Nat} (w:State n):Fin 5 := ∑ i,w i

theorem total_update {n:Nat} (w:State n) (i:Fin (n+1)) (a:Fin 5):
    total (Function.update w i a)=total w+a-w i:=by
  classical
  unfold total
  have H : (∑ j∈Finset.univ.erase i, Function.update w i a j)=
      ∑ j∈Finset.univ.erase i,w j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) a w
  have E:=Finset.sum_erase_add (s:=Finset.univ) (f:=w) (Finset.mem_univ i)
  have E':=Finset.sum_erase_add (s:=Finset.univ) (f:=Function.update w i a) (Finset.mem_univ i)
  rw [H,Function.update_self] at E'
  rw [←E',←E]
  abel

/-- Fixed-sum marker colors cannot conflict with another representation
    of the same marker orbit. -/
def depth {n:Nat} (S:Fin 5) (w:State n):Fin 5:=total w-S

theorem consistent {n:Nat} (S:Fin 5) {u v:State n}
    (hu:Marker u) (hv:Marker v) (h:(F n).SameCycle u v) :
    depth S u=depth S v:=by rw [marker_unique hu hv h]

theorem bridge_depths {n:Nat} (w:State n) (j:Fin (n+1)) (hj:j≠0)
    (c d:Fin 5) (h:w 0+w j=c+d) :
    let u:=Function.update w 0 (3:Fin 5)
    let v:=Function.update u j d
    let t:=Function.update v 0 c
    depth (total w) u=3-w 0 ∧
    depth (total w) v=3-c ∧ total t=total w := by
  dsimp only [depth]
  simp only [total_update,Function.update_self,Function.update_of_ne hj,Function.update_of_ne hj.symm]
  constructor
  · abel
  · constructor
    · -- the total-sum condition determines the second marker depth
      have E:d=w 0+w j-c:=by rw [h];abel
      rw [E];abel
    · rw [show d=w 0+w j-c by rw [h];abel];abel
end FiveRichMarker
#print axioms FiveRichMarker.rich_marker
#print axioms FiveRichMarker.bridge_depths
#print axioms FiveRichMarker.consistent

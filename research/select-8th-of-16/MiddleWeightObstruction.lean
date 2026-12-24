import IntervalChild
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

def Incomparable (P:SPO α) (x y:α):Prop :=
  x≠y ∧ ¬P.lt x y ∧ ¬P.lt y x

/-- Any non-antichain, non-chain on at least five vertices has an
incomparable pair whose deletion retains a known edge. This is the
obstruction to improving the antichain interval bound simply by
allowing arbitrary internal partial orders and removing both queried
vertices to the same side. -/
theorem exists_incomp_preserve_edge (P:SPO α)
    (hn:5≤Fintype.card α)
    (he:∃ a b,P.lt a b) (hi:∃ x y,Incomparable P x y):
    ∃ x y a b,Incomparable P x y ∧ P.lt a b ∧
      a≠x ∧ a≠y ∧ b≠x ∧ b≠y := by
  classical
  obtain ⟨a,b,hab⟩:=he
  have habne:a≠b:=fun e=>P.irrefl a (e.symm ▸ hab)
  let R:Finset α:=univ\{a,b}
  have hR:R.card=Fintype.card α-2:=by
    change (({a,b}:Finset α)ᶜ).card=Fintype.card α-2
    rw [Finset.card_compl]
    simp [habne]
  by_cases hex:∃ c∈R,∃ d∈R,Incomparable P c d
  · obtain ⟨c,hc,d,hd,hcd⟩:=hex
    have hc':c≠a∧c≠b:=by simpa [R] using hc
    have hd':d≠a∧d≠b:=by simpa [R] using hd
    exact ⟨c,d,a,b,hcd,hab,Ne.symm hc'.1,Ne.symm hd'.1,Ne.symm hc'.2,Ne.symm hd'.2⟩
  · obtain ⟨x,y,hxy⟩:=hi
    let T:Finset α:=R\{x,y}
    have hc: (R∩{x,y}).card≤1:=by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      by_contra huv
      obtain ⟨hur,hpair⟩:=Finset.mem_inter.mp hu
      obtain ⟨hvr,hpair'⟩:=Finset.mem_inter.mp hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hpair hpair'
      rcases hpair with rfl|rfl <;> rcases hpair' with rfl|rfl
      · exact huv rfl
      · exact hex ⟨_,hur,_,hvr,hxy⟩
      · exact hex ⟨_,hur,_,hvr,⟨Ne.symm hxy.1,hxy.2.2,hxy.2.1⟩⟩
      · exact huv rfl
    have hcard:T.card+(R∩{x,y}).card=R.card:=by
      have h:=Finset.card_sdiff_add_card_inter R ({x,y}:Finset α)
      simpa [T] using h
    have hT:1<T.card:=by omega
    obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp hT
    have hur:u∈R:=(Finset.mem_sdiff.mp hu).1
    have hvr:v∈R:=(Finset.mem_sdiff.mp hv).1
    have hun:u≠x∧u≠y:=by simpa using (Finset.mem_sdiff.mp hu).2
    have hvn:v≠x∧v≠y:=by simpa using (Finset.mem_sdiff.mp hv).2
    have hcomp:P.lt u v∨P.lt v u:=by
      by_contra! hh
      exact hex ⟨u,hur,v,hvr,⟨huv,hh.1,hh.2⟩⟩
    rcases hcomp with h|h
    · exact ⟨x,y,u,v,hxy,h,hun.1,hun.2,hvn.1,hvn.2⟩
    · exact ⟨x,y,v,u,hxy,h,hvn.1,hvn.2,hun.1,hun.2⟩

#print axioms exists_incomp_preserve_edge
end LB

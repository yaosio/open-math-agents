import BalancedTail
import FreeHeadRunReduction
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic
namespace BalancedTailSparse
open BalancedTail GenericFree FreeHeadRunReduction
set_option maxHeartbeats 0

def res (x:Int):Fin 5:=⟨(x%5).toNat,by have H:=Int.emod_nonneg x (by decide:(5:Int)≠0);have E:=Int.emod_lt_of_pos x (by decide:(0:Int)<5);omega⟩
theorem res_int (x:Int):(res x).val=x%5:=by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem res_inj {x y:Int} (hl: -3≤x-y) (hu:x-y≤3) (h:res x=res y):x=y:=by
  have E:=congrArg Fin.val h
  have Hx:=res_int x
  have Hy:=res_int y
  omega

theorem res_adj {x y:Int} (hl: -3≤x-y) (hu:x-y≤3)
    (h:res x-res y=1∨res x-res y=4):x=y+1∨y=x+1:=by
  have Hx:=res_int x
  have Hy:=res_int y
  have Hx': (res x).val<5:=(res x).isLt
  have Hy': (res y).val<5:=(res y).isLt
  rcases h with h|h
  · have E:=congrArg Fin.val h
    simp only [Fin.val_sub] at E
    change ((5-(res y).val+(res x).val)%5)=1 at E
    omega
  · have E:=congrArg Fin.val h
    simp only [Fin.val_sub] at E
    change ((5-(res y).val+(res x).val)%5)=4 at E
    omega

theorem destutter_len (xs:List Int) (h:xs≠[]):
    (xs.destutter (·≠·)).length=changes xs+1:=by
  induction xs with
  | nil=>contradiction
  | cons x xs ih=>
    cases xs with
    | nil=>simp [changes]
    | cons y ys=>
      have H:=ih (by simp)
      by_cases E:x=y
      · subst y
        simpa [List.destutter_cons_cons,changes,List.destutter_cons'] using H
      · rw [List.destutter_cons_cons,if_pos E,List.length_cons]
        rw [←List.destutter_cons',H]
        simp [changes,E];omega

def tailword (xs:List Int):Word xs.length 4:=fun i=>res (xs.get i)

/-- At most four adjacent integer changes are possible in any
mean-balanced bounded-range tail that has no repairing head. -/
theorem bounded_changes {head:Int} {xs:List Int}
    (hh:-1≤head∧head≤3) (mean:head+xs.sum=xs.length+1)
    (range:∀x∈xs,∀y∈xs,-3≤x-y∧x-y≤3)
    (no:∀b:Fin 5,¬Free (Fin.cons b (tailword xs))):changes xs≤4:=by
  by_contra H;push_neg at H
  have Hnil:xs≠[]:=by intro e;subst xs;simp [changes] at H
  let r:=xs.destutter (·≠·)
  have Hr:r.length=changes xs+1:=destutter_len xs Hnil
  let t:=r.take 4
  have Ht:t.length=4:=by simp [t,Hr,Nat.min_eq_left (by omega:4≤changes xs+1)]
  have sub:List.Sublist t xs:=(List.take_sublist 4 r).trans (List.destutter_sublist _ xs)
  obtain ⟨f,hf⟩:=List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let i₀:Fin xs.length:=f ⟨0,by omega⟩
  let i₁:Fin xs.length:=f ⟨1,by omega⟩
  let i₂:Fin xs.length:=f ⟨2,by omega⟩
  let i₃:Fin xs.length:=f ⟨3,by omega⟩
  have h01:i₀ < i₁:=f.strictMono (by change (0:Nat)<1;decide)
  have h12:i₁ < i₂:=f.strictMono (by change (1:Nat)<2;decide)
  have h23:i₂ < i₃:=f.strictMono (by change (2:Nat)<3;decide)
  have Ch:t.IsChain (·≠·):=(List.isChain_destutter _ xs).take _
  have H01:xs.get i₀≠xs.get i₁:=by
    have E:=List.isChain_iff_getElem.mp Ch 0 (by omega)
    change xs.get (f ⟨0,by omega⟩)≠xs.get (f ⟨1,by omega⟩)
    rw [←hf ⟨0,by omega⟩,←hf ⟨1,by omega⟩]
    exact E
  have H12:xs.get i₁≠xs.get i₂:=by
    have E:=List.isChain_iff_getElem.mp Ch 1 (by omega)
    change xs.get (f ⟨1,by omega⟩)≠xs.get (f ⟨2,by omega⟩)
    rw [←hf ⟨1,by omega⟩,←hf ⟨2,by omega⟩]
    exact E
  have H23:xs.get i₂≠xs.get i₃:=by
    have E:=List.isChain_iff_getElem.mp Ch 2 (by omega)
    change xs.get (f ⟨2,by omega⟩)≠xs.get (f ⟨3,by omega⟩)
    rw [←hf ⟨2,by omega⟩,←hf ⟨3,by omega⟩]
    exact E
  have rr (i j:Fin xs.length): -3≤xs.get i-xs.get j ∧ xs.get i-xs.get j≤3:=
    range _ (List.get_mem _ _) _ (List.get_mem _ _)
  have ne (i j:Fin xs.length) (H:xs.get i≠xs.get j):tailword xs i≠tailword xs j:=
    fun e=>H (res_inj (rr i j).1 (rr i j).2 e)
  obtain ⟨Had,Hsup⟩:=run_reduction (tailword xs) i₀ i₁ i₂ i₃ h01 h12 h23 (ne _ _ H01) (ne _ _ H12) (ne _ _ H23) no
  have Adj:=res_adj (rr i₀ i₁).1 (rr i₀ i₁).2 Had
  have support : ∀x∈xs,x=xs.get i₀∨x=xs.get i₁:=by
    intro x hx
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hx
    rcases Hsup j with E|E
    · exact Or.inl (res_inj (rr j i₀).1 (rr j i₀).2 E)
    · exact Or.inr (res_inj (rr j i₁).1 (rr j i₁).2 E)
  rcases Adj with A|A
  · apply Nat.not_le.mpr H
    apply adjacent_changes head xs (xs.get i₁) hh mean
    intro x hx;rw [←A];exact (support x hx).symm
  · apply Nat.not_le.mpr H
    apply adjacent_changes head xs (xs.get i₀) hh mean
    intro x hx;rw [←A];exact support x hx
end BalancedTailSparse
#print axioms BalancedTailSparse.bounded_changes

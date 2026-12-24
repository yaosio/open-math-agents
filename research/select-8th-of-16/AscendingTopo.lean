import MinPivotLeaf
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def ascendingWord : ℕ := 0x8000c000e000f000f800fc00fe00ff00ff80ffc0ffe0fff0fff8fffcfffe

def ascendingTopo (n:ℕ) : PackedTopo :=
  ⟨(List.range n).toArray,(List.range n).toArray,((List.range n).map fun i=>2^(i+1)-1).toArray⟩

theorem ascendingTopo_base : ∀ n:Fin 16, packedTopoCheck (n.val+1) ascendingWord (ascendingTopo (n.val+1))=true := by decide +kernel

theorem packedTopo_mono {n P Q : ℕ} {Z : PackedTopo}
    (hsub:P&&&Q=P) (h:packedTopoCheck n Q Z=true) :
    packedTopoCheck n P Z=true := by
  by_cases hn:0<n
  · simp only [packedTopoCheck,dif_pos hn,Bool.and_eq_true,allFin_iff,beq_iff_eq,decide_eq_true_eq] at h ⊢
    refine ⟨h.1,?_⟩
    intro i
    apply (and_eq_zero_iff_bits _ _).mpr
    intro j hp
    have hp':P.testBit (16*i.val+j)=true:=by
      simp only [wordRow,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hp
      exact hp.1
    have hq':Q.testBit (16*i.val+j)=true:=(and_eq_left_iff_bits _ _).mp hsub _ hp'
    have hq:(wordRow Q i.val).testBit j=true:=by
      simp only [wordRow,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hp ⊢
      exact ⟨hq',hp.2⟩
    exact (and_eq_zero_iff_bits _ _).mp (h.2 i) j hq
  · simp [packedTopoCheck,hn] at h

theorem ascendingTopo_sound {n P:ℕ} (hn:0<n) (h16:n≤16)
    (h:P&&&ascendingWord=P) : packedTopoCheck n P (ascendingTopo n)=true := by
  have hv: (n-1)+1=n:=by omega
  have hbase:=ascendingTopo_base ⟨n-1,by omega⟩
  change packedTopoCheck (n-1+1) ascendingWord (ascendingTopo (n-1+1))=true at hbase
  rw [hv] at hbase
  exact packedTopo_mono h hbase

#print axioms ascendingTopo_sound
end SelectionProjection.Certificate.WideGeneral

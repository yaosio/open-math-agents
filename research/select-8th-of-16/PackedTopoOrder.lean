import SparseBlockOrder
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure PackedTopo where
  z : Array ℕ
  order : Array ℕ
  pref : Array ℕ

def PackedTopo.rank {n : ℕ} (Z : PackedTopo) (hn:0<n) (i:Fin n) : Fin n :=
  ⟨Z.z[i.val]!%n,Nat.mod_lt _ hn⟩
def PackedTopo.vertex {n : ℕ} (Z : PackedTopo) (hn:0<n) (i:Fin n) : Fin n :=
  ⟨Z.order[i.val]!%n,Nat.mod_lt _ hn⟩

def packedTopoCheck (n P : ℕ) (Z : PackedTopo) : Bool :=
  if hn:0<n then
    allFin n (fun i=>Z.vertex hn (Z.rank hn i)==i) &&
    allFin n (fun i=>decide
      (Z.pref[i.val]! =(if i.val=0 then 0 else Z.pref[i.val-1]!)|||2^(Z.vertex hn i).val)) &&
    allFin n (fun i=>decide (wordRow P i.val&&&Z.pref[(Z.rank hn i).val]! =0))
  else false

theorem packedTopoCheck_sound {n P : ℕ} {Z : PackedTopo} (hn:0<n) (h16:n≤16)
    (h:packedTopoCheck n P Z=true) :
    Function.Injective (Z.rank hn) ∧
      ∀ i j:Fin n,rel (wordMatrix n P) i j → Z.rank hn i<Z.rank hn j := by
  simp only [packedTopoCheck,dif_pos hn,Bool.and_eq_true,allFin_iff,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hinv,hpref⟩,hrows⟩:=h
  have hbit : ∀ a b:Fin n,a.val≤b.val → Z.pref[b.val]!.testBit (Z.vertex hn a).val=true := by
    intro a b
    have H : ∀ r:ℕ, ∀ hr:r<n, a.val≤r →
        Z.pref[r]!.testBit (Z.vertex hn a).val=true := by
      intro r
      induction r with
      | zero =>
        intro hr ha
        have he:a=(⟨0,hr⟩:Fin n):=Fin.ext (by change a.val=0; omega)
        have hh:=hpref ⟨0,hr⟩
        change Z.pref[0]! = (if 0=0 then 0 else Z.pref[0-1]!)|||2^(Z.vertex hn (⟨0,hr⟩:Fin n)).val at hh
        rw [he,hh]
        simp [Nat.testBit_or,Nat.testBit_two_pow]
      | succ r ih =>
        intro hr ha
        have hh:=hpref ⟨r+1,hr⟩
        change Z.pref[r+1]! = (if r+1=0 then 0 else Z.pref[r+1-1]!)|||2^(Z.vertex hn (⟨r+1,hr⟩:Fin n)).val at hh
        rw [hh]
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
        by_cases he:a.val=r+1
        · exact Or.inr (congrArg Fin.val (congrArg (Z.vertex hn) (Fin.ext he.symm)))
        · exact Or.inl (ih (by omega) (by omega))
    exact H b.val b.isLt
  refine ⟨?_,?_⟩
  · intro i j he
    rw [←hinv i,←hinv j,he]
  · intro i j hp
    by_contra hlt
    have hle:(Z.rank hn j).val≤(Z.rank hn i).val:=by omega
    have hb:=hbit (Z.rank hn j) (Z.rank hn i) hle
    rw [hinv j] at hb
    have rowbit:(wordRow P i.val).testBit j.val=true := by
      unfold wordRow
      rw [Nat.testBit_and,Nat.testBit_shiftRight]
      have hh:∀ a:Fin 16,(65535:ℕ).testBit a.val=true:=by decide +kernel
      simp [hh ⟨j.val,j.isLt.trans_le h16⟩,show P.testBit (16*i.val+j.val)=true from hp]
    have hh:=(and_eq_zero_iff_bits _ _).mp (hrows i) j.val rowbit
    simp [hb] at hh

#print axioms packedTopoCheck_sound
end SelectionProjection.Certificate.WideGeneral

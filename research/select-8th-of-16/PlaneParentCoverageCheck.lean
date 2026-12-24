import PlaneTwinExpansion
namespace SelectionProjection.Certificate.WideGeneral

/-- Entire variable-length parent segments supply their own coverage
mask. Twin expansion is proved, not guessed; the check only requires
the parent-start lanes selected by Start. -/
def planeParentCoverageCheck (P F E U Start width:ℕ):Bool :=
  strictNat (planeIncomparable P F width&&&repeatWord Start width 8) fun need=>
    decide (E&&&planeRect F F width=E) &&
    decide (U&&&planeDiagMask width=0) &&
    planeTwinCheck P E width &&
    decide (need&&&planeExpandTwinCoverage E U width=need) &&
    decide (Start&&&spreadOr width 8 need=Start)

theorem planeParentCoverageCheck_rep {P F E U Start width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (hS:Start<2^width) (hs:Start.testBit l=true)
    (h:planeParentCoverageCheck P F E U Start width=true)
    (i j:Fin n) (hne:i≠j)
    (hij:¬rel (wordMatrix n (planeWord P width l 256)) i j)
    (hji:¬rel (wordMatrix n (planeWord P width l 256)) j i):
    ∃ x y:Fin n,x≠y ∧ Twins (wordMatrix n (planeWord P width l 256)) i x ∧
      Twins (wordMatrix n (planeWord P width l 256)) j y ∧
      (planeWord U width l 256).testBit (16*x.val+y.val)=true := by
  simp only [planeParentCoverageCheck,strictNat_eq,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨he,hd,ht,hcov,_⟩:=h
  have hneed:=planeIncomparable_has hl hn hF i j hne hij hji
  have hp:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
  have hreal:(planeIncomparable P F width).testBit (width*(16*i.val+j.val)+l)=true:=by
    simpa [planeWord_bit,hp] using hneed
  have hmask:(repeatWord Start width 8).testBit (width*(16*i.val+j.val)+l)=true:=by
    rw [repeatWord_bit hS]
    have hh:width*(16*i.val+j.val)+l<width*256:=by
      have h:=Nat.mul_le_mul_left width (show 16*i.val+j.val+1≤256 by omega)
      rw [Nat.mul_succ] at h
      omega
    have hm:(width*(16*i.val+j.val)+l)%width=l:=by rw [Nat.add_mod,Nat.mul_mod];simp [Nat.mod_eq_of_lt hl]
    simp [hh,hm,hs]
  have hb:(planeIncomparable P F width&&&repeatWord Start width 8).testBit (width*(16*i.val+j.val)+l)=true:=by simp [Nat.testBit_and,hreal,hmask]
  have hbit:=(and_eq_left_iff_bits _ _).mp hcov _ hb
  have hbit':(planeWord (planeExpandTwinCoverage E U width) width l 256).testBit
      (16*i.val+j.val)=true:=by simpa [planeWord_bit,hp] using hbit
  exact planeExpandTwinCoverage_sound hl hn hF he hd ht i j hbit'

#print axioms planeParentCoverageCheck_rep
end SelectionProjection.Certificate.WideGeneral

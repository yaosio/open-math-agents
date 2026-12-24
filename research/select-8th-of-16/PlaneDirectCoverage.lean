import NoLeafOverhead
import PlaneOrient
import CompactClaimTable
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def planeIncomparable (P F width:ℕ):ℕ :=
  planeRect F F width&&&(planeFull width 256^^^(P|||planeTranspose P width|||planeDiag F width))

theorem planeWord_xor (A B width l n:ℕ):
    planeWord (A^^^B) width l n=planeWord A width l n^^^planeWord B width l n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeWord_bit,Nat.testBit_xor]
  cases decide (i<n) <;> simp

theorem planeFull_extract {width l n:ℕ} (hl:l<width):
    planeWord (planeFull width n) width l n=2^n-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<n
  · have h:width*i+l<width*n:=by
      have hh:=Nat.mul_le_mul_left width (show i+1≤n by omega)
      rw [Nat.mul_succ] at hh
      omega
    simp [planeWord_bit,planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi,h]
  · simp [planeWord_bit,Nat.testBit_two_pow_sub_one,hi]

theorem planeIncomparable_extract {P F width l:ℕ} (hl:l<width):
    let f:=planeWord F width l 16
    let p:=planeWord P width l 256
    planeWord (planeIncomparable P F width) width l 256=
      rectWord f f&&&((2^256-1)^^^(p|||transposeWord16 p|||diagWord f)) := by
  simp only [planeIncomparable,planeWord_and,planeWord_xor,planeWord_or,
    planeWord_rect hl,planeFull_extract hl,planeTranspose_extract hl,planeDiag_extract hl]

theorem planeIncomparable_has {P F width l n:ℕ} (hl:l<width) (hn:n≤16)
    (hF:planeWord F width l 16=2^n-1)
    (i j:Fin n) (hne:i≠j)
    (hij:¬rel (wordMatrix n (planeWord P width l 256)) i j)
    (hji:¬rel (wordMatrix n (planeWord P width l 256)) j i):
    (planeWord (planeIncomparable P F width) width l 256).testBit (16*i.val+j.val)=true := by
  let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
  have hne':x≠y:=fun h=>hne (Fin.ext (congrArg (fun z:Fin 16=>z.val) h))
  have hlt:16*x.val+y.val<256:=by have:=x.isLt;have:=y.isLt;omega
  have h0:(planeWord P width l 256).testBit (16*x.val+y.val)=false:=by
    cases e:(planeWord P width l 256).testBit (16*x.val+y.val)
    · rfl
    · exact False.elim (hij e)
  have h1:(transposeWord16 (planeWord P width l 256)).testBit (16*x.val+y.val)=false:=by
    have hh:=transposeWord16_bit (planeWord P width l 256) x y
    change (transposeWord16 (planeWord P width l 256)).testBit (16*x.val+y.val)=_ at hh
    rw [hh]
    change (planeWord P width l 256).testBit (16*y.val+x.val)=false
    cases e:(planeWord P width l 256).testBit (16*y.val+x.val)
    · rfl
    · exact False.elim (hji e)
  rw [planeIncomparable_extract hl,hF]
  change (rectWord (2^n-1) (2^n-1)&&&((2^256-1)^^^
    (planeWord P width l 256|||transposeWord16 (planeWord P width l 256)|||diagWord (2^n-1)))).testBit (16*x.val+y.val)=true
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,rectWord_bit,diagWord_bit]
  have hf:(2^256-1:ℕ).testBit (16*x.val+y.val)=true:=by
    rw [Nat.testBit_two_pow_sub_one];simp [hlt]
  rw [hf]
  simp [h0,h1,hne',Nat.testBit_two_pow_sub_one,x,y,i.isLt,j.isLt]

/-- All incomparable pairs are directly refuted (possibly with reversed
orientation); no twin equivalence or representative proof is needed. -/
theorem compactDirectParentStep {T:CompactClaimTable} {id W required width l s:ℕ}
    (hl:l+2^s≤width) (hn:(T.claim id).n≤16) (hb:0<(T.claim id).b)
    (hOR:planeBlockOrCheck (W|||planeTranspose W width) required s=true)
    (hGroup:∀ a,a<2^s→∀ i j:Fin (T.claim id).n,i≠j→
      (planeWord W width (l+a) 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<id ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim id).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim id).n (T.claim id).word))
          (T.claim id).k (T.claim id).b))
    (hRequired:∀ i j:Fin (T.claim id).n,i≠j→
      ¬rel (wordMatrix (T.claim id).n (T.claim id).word) i j→
      ¬rel (wordMatrix (T.claim id).n (T.claim id).word) j i→
      (planeWord required width l 256).testBit (16*i.val+j.val)=true)
    (hOne:∃ i j:Fin (T.claim id).n,i≠j ∧
      (planeWord required width l 256).testBit (16*i.val+j.val)=true)
    (hEarlier:∀ j,j<id→(T.claim j).Sound):(T.claim id).Sound := by
  have hf (i j:Fin (T.claim id).n) (hne:i≠j)
      (hr:(planeWord required width l 256).testBit (16*i.val+j.val)=true):
      ∀ a t:Tree (T.claim id).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim id).n (T.claim id).word)) (T.claim id).k (T.claim id).b := by
    let p:Fin 256:=⟨16*i.val+j.val,by have:=i.isLt;have:=j.isLt;omega⟩
    obtain ⟨a,ha,hbit⟩:=planeBlockOrCheck_sound hOR hl p hr
    have hla:l+a<width:=by omega
    rw [planeWord_or,planeTranspose_extract hla,Nat.testBit_or,Bool.or_eq_true] at hbit
    rcases hbit with h|h
    · obtain ⟨r,hr,hproof⟩:=hGroup a ha i j hne h
      exact hproof (hEarlier r hr)
    · let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
      let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
      have ht:=transposeWord16_bit (planeWord W width (l+a) 256) x y
      change (transposeWord16 (planeWord W width (l+a) 256)).testBit (16*i.val+j.val)=
        (planeWord W width (l+a) 256).testBit (16*j.val+i.val) at ht
      change (transposeWord16 (planeWord W width (l+a) 256)).testBit (16*i.val+j.val)=true at h
      rw [ht] at h
      obtain ⟨r,hr,hproof⟩:=hGroup a ha j i hne.symm h
      exact cmp_swap_forbidden hne.symm (hproof (hEarlier r hr))
  obtain ⟨i,j,hne,hr⟩:=hOne
  exact hard_of_covered_comparisons hb ⟨i,j,hf i j hne hr⟩
    (fun i j hne hij hji=>hf i j hne (hRequired i j hne hij hji))

#print axioms planeIncomparable_has
#print axioms compactDirectParentStep
end SelectionProjection.Certificate.WideGeneral

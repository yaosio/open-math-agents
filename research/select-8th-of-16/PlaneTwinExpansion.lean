import PlaneBooleanProduct
namespace SelectionProjection.Certificate.WideGeneral

def planeDiffMask (A width:ℕ):ℕ :=
  let B:=planeFull width 16^^^A
  planeRect A B width|||planeRect B A width

theorem planeDiffMask_bit {A width l:ℕ} (hl:l<width) (i j:Fin 16):
    (planeDiffMask A width).testBit (width*(16*i.val+j.val)+l)=
      (A.testBit (width*i.val+l) ^^ A.testBit (width*j.val+l)) := by
  have hi:width*i.val+l<width*16:=by
    have hh:=Nat.mul_le_mul_left width (show i.val+1≤16 by omega)
    rw [Nat.mul_succ] at hh
    omega
  have hj:width*j.val+l<width*16:=by
    have hh:=Nat.mul_le_mul_left width (show j.val+1≤16 by omega)
    rw [Nat.mul_succ] at hh
    omega
  simp only [planeDiffMask,Nat.testBit_or,planeRect_bit hl,Nat.testBit_xor,planeFull,
    Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,hi,hj,decide_true]
  cases A.testBit (width*i.val+l) <;> cases A.testBit (width*j.val+l) <;> decide

def planeTwinCheck (P E width:ℕ):Bool :=
  (List.finRange 16).all fun z=>
    decide (E&&&(planeDiffMask (planeColumn P width z.val) width|||
      planeDiffMask (planeRow P width z.val) width)=0)

theorem planeTwinCheck_sound {P E width l n:ℕ} (hl:l<width) (hn:n≤16)
    (h:planeTwinCheck P E width=true) (i j:Fin n)
    (he:(planeWord E width l 256).testBit (16*i.val+j.val)=true):
      Twins (wordMatrix n (planeWord P width l 256)) i j := by
  let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
  have hxy:16*x.val+y.val<256:=by have:=x.isLt;have:=y.isLt;omega
  change (planeWord E width l 256).testBit (16*x.val+y.val)=true at he
  rw [planeWord_bit,Bool.and_eq_true] at he
  have hbits (z:Fin 16):
      (planeColumn P width z.val).testBit (width*x.val+l)=
        (planeColumn P width z.val).testBit (width*y.val+l) ∧
      (planeRow P width z.val).testBit (width*x.val+l)=
        (planeRow P width z.val).testBit (width*y.val+l) := by
    have hv:=of_decide_eq_true (List.all_eq_true.mp h z (by simp [List.mem_finRange]))
    have hh:=(and_eq_zero_iff_bits _ _).mp hv _ he.2
    rw [Nat.testBit_or,planeDiffMask_bit hl,planeDiffMask_bit hl] at hh
    cases a:(planeColumn P width z.val).testBit (width*x.val+l) <;>
      cases b:(planeColumn P width z.val).testBit (width*y.val+l) <;>
      cases c:(planeRow P width z.val).testBit (width*x.val+l) <;>
      cases d:(planeRow P width z.val).testBit (width*y.val+l) <;>
      simp [a,b,c,d] at hh ⊢
  constructor
  · intro z
    let w:Fin 16:=⟨z.val,z.isLt.trans_le hn⟩
    have hh:=(hbits w).1
    rw [planeColumn_bit hl,planeColumn_bit hl] at hh
    have h1:16*x.val+w.val<256:=by have:=x.isLt;have:=w.isLt;omega
    have h2:16*y.val+w.val<256:=by have:=y.isLt;have:=w.isLt;omega
    change (planeWord P width l 256).testBit (16*x.val+w.val)=
      (planeWord P width l 256).testBit (16*y.val+w.val)
    simpa [planeWord_bit,h1,h2] using hh
  · intro z
    let w:Fin 16:=⟨z.val,z.isLt.trans_le hn⟩
    have hh:=(hbits w).2
    rw [planeRow_bit hl,planeRow_bit hl] at hh
    have h1:16*w.val+x.val<256:=by have:=x.isLt;have:=w.isLt;omega
    have h2:16*w.val+y.val<256:=by have:=y.isLt;have:=w.isLt;omega
    change (planeWord P width l 256).testBit (16*w.val+x.val)=
      (planeWord P width l 256).testBit (16*w.val+y.val)
    simpa [planeWord_bit,h1,h2] using hh

def planeExpandTwinCoverage (E C width:ℕ):ℕ :=
  planeBoolProduct (planeBoolProduct E C width) (planeTranspose E width) width

theorem planeExpandTwinCoverage_sound {P E C F width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (he:E&&&planeRect F F width=E)
    (hd:C&&&planeDiagMask width=0)
    (ht:planeTwinCheck P E width=true)
    (i j:Fin n)
    (hc:(planeWord (planeExpandTwinCoverage E C width) width l 256).testBit
      (16*i.val+j.val)=true):
    ∃ u v:Fin n,u≠v ∧ Twins (wordMatrix n (planeWord P width l 256)) i u ∧
      Twins (wordMatrix n (planeWord P width l 256)) j v ∧
      (planeWord C width l 256).testBit (16*u.val+v.val)=true := by
  let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
  rw [planeWord_bit,Bool.and_eq_true] at hc
  have hc':=(hc.2)
  change (planeBoolProduct (planeBoolProduct E C width) (planeTranspose E width) width).testBit
    (width*(16*x.val+y.val)+l)=true at hc'
  obtain ⟨v,hv,hvy⟩:=(planeBoolProduct_bit hl x y).mp hc'
  obtain ⟨u,hxu,huv⟩:=(planeBoolProduct_bit hl x v).mp hv
  have hword (A:ℕ) (a b:Fin 16):
    (planeWord A width l 256).testBit (16*a.val+b.val)=
      A.testBit (width*(16*a.val+b.val)+l):=by
    have hh:16*a.val+b.val<256:=by have:=a.isLt;have:=b.isLt;omega
    simp [planeWord_bit,hh]
  have hyve:E.testBit (width*(16*y.val+v.val)+l)=true:=by
    have htr:=congrArg (fun z:ℕ=>z.testBit (16*v.val+y.val)) (planeTranspose_extract (W:=E) hl)
    rw [hword, hvy] at htr
    have hT:=transposeWord16_bit (planeWord E width l 256) v y
    change (transposeWord16 (planeWord E width l 256)).testBit (16*v.val+y.val)=
      (planeWord E width l 256).testBit (16*y.val+v.val) at hT
    rw [hT,hword] at htr
    exact htr.symm
  have hrange (a b:Fin 16) (hb:E.testBit (width*(16*a.val+b.val)+l)=true):b.val<n:=by
    have hh:=(and_eq_left_iff_bits _ _).mp he _ hb
    rw [planeRect_bit hl,Bool.and_eq_true] at hh
    have hh':(planeWord F width l 16).testBit b.val=true:=by
      simpa [planeWord_bit,b.isLt] using hh.2
    rw [hF,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hh'
    exact hh'
  let u':Fin n:=⟨u.val,hrange x u hxu⟩
  let v':Fin n:=⟨v.val,hrange y v hyve⟩
  have hne:u'≠v':=by
    intro heq
    have he':u=v:=Fin.ext (congrArg (fun w:Fin n=>w.val) heq)
    subst v
    have hh:=congrArg (fun z:ℕ=>planeWord z width l 256) hd
    rw [planeWord_and,planeDiagMask_extract hl,planeWord_zero] at hh
    have hbit:(planeWord C width l 256).testBit (16*u.val+u.val)=true:=(hword C u u).trans huv
    have hfalse:=(and_eq_zero_iff_bits _ _).mp hh _ hbit
    rw [diagConst_bit] at hfalse
    simp at hfalse
  refine ⟨u',v',hne,?_,?_,?_⟩
  · exact planeTwinCheck_sound hl hn ht i u' ((hword E x u).trans hxu)
  · exact planeTwinCheck_sound hl hn ht j v' ((hword E y v).trans hyve)
  · exact (hword C u v).trans huv

#print axioms planeExpandTwinCoverage_sound
#print axioms planeTwinCheck_sound
end SelectionProjection.Certificate.WideGeneral

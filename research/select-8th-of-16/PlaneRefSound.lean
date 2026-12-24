import PlaneVertexSound
import DiagonalBatchGroupFast
namespace SelectionProjection.Certificate.WideGeneral

theorem planeWord_and (A B width l n:ℕ) :
    planeWord (A&&&B) width l n=planeWord A width l n&&&planeWord B width l n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeWord_bit,Nat.testBit_and]
  cases decide (i<n) <;> simp

theorem planeWord_or (A B width l n:ℕ) :
    planeWord (A|||B) width l n=planeWord A width l n|||planeWord B width l n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeWord_bit,Nat.testBit_or]
  cases decide (i<n) <;> simp

theorem planeDiagMask_extract {width l:ℕ} (hl:l<width) :
    planeWord (planeDiagMask width) width l 256=diagConst := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<256
  · let f:=fun i:ℕ=>if i/16=i%16 then (1<<<width)-1 else 0
    have hh:((List.range 256).map f)[i]?=some (f i):=by simp [hi]
    have hr:=congrArg (fun x:ℕ=>x.testBit l) (packLaneList_at hh (width:=width))
    change (laneSlice (planeDiagMask width) width i).testBit l=_ at hr
    simp only [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hl,decide_true,Bool.and_true] at hr
    rw [planeWord_bit,hr]
    let a:Fin 16:=⟨i/16,by omega⟩
    let b:Fin 16:=⟨i%16,by omega⟩
    have hidx:16*a.val+b.val=i:=by dsimp [a,b];omega
    have hd:=diagConst_bit a b
    rw [hidx] at hd
    rw [hd]
    have hEq:a=b↔i/16=i%16 := by
      constructor
      · exact fun h=>congrArg Fin.val h
      · intro h
        apply Fin.ext
        exact h
    unfold f
    by_cases h:i/16=i%16
    · simp [h,hEq.mpr h,hi,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]
    · have h':a≠b:=fun e=>h (hEq.mp e)
      simp [h,h',hi]
  · have hf:=Nat.testBit_lt_two_pow ((show diagConst<2^256 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 256≤i)))
    simp [planeWord_bit,hi,hf]

theorem planeDiag_extract {A width l:ℕ} (hl:l<width) :
    planeWord (planeDiag A width) width l 256=diagWord (planeWord A width l 16) := by
  rw [planeDiag,planeWord_and,planeWord_rect hl,planeDiagMask_extract hl,diagWord,fastRect_eq]

theorem planeRefCheck_sound {P S W width l:ℕ} (hl:l<width)
    (h:planeRefCheck P S W width=true) :
    let A:=(planeWord P width l 256&&&rectWord (planeWord S width l 16) (planeWord S width l 16))
            |||diagWord (planeWord S width l 16)
    A&&&planeWord W width l 256=A := by
  simp only [planeRefCheck,decide_eq_true_eq] at h
  have hh:=congrArg (fun x:ℕ=>planeWord x width l 256) h
  simpa only [planeWord_and,planeWord_or,planeWord_rect hl,planeDiag_extract hl] using hh

theorem planeCoverCheck_sound {W S E C width l:ℕ} (hl:l<width)
    (h:planeCoverCheck W S E C width=true) :
    let s:=planeWord S width l 16
    let c:=planeWord C width l 256
    c&&&((planeWord W width l 256&&&rectWord s s)|||planeWord E width l 256)=c := by
  simp only [planeCoverCheck,decide_eq_true_eq] at h
  have hh:=congrArg (fun x:ℕ=>planeWord x width l 256) h
  simpa only [planeWord_and,planeWord_or,planeWord_rect hl] using hh

theorem planeRenamed_sound {Q T W width l:ℕ} {rs:Route} (hl:l<width)
    (hv:rs.all (planeVertexValid width)=true)
    (h:planeVertexRoute (Q|||planeDiag T width) width rs=W) :
    planeWord W width l 256=
      routeWord (planeWord Q width l 256 ||| diagWord (planeWord T width l 16))
      (rs.map fun p=>(p.1,planeWord p.2 width l 16)) := by
  rw [←h,planeVertexRoute_extract hl hv,planeWord_or,planeDiag_extract hl]

#print axioms planeRefCheck_sound
#print axioms planeCoverCheck_sound
#print axioms planeRenamed_sound
end SelectionProjection.Certificate.WideGeneral

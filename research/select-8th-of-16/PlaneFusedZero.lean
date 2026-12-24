import PlaneZeroGroup
namespace SelectionProjection.Certificate.WideGeneral

/-- Zero charge: every comparison involving a deleted key is wasted.
Merge the retained coverage and order inclusion into one subset test.
No separate routed relation W or outside mask E has to be supplied. -/
def planeFusedZeroCheck (P S Q T C width:ℕ) (rs:Route):Bool :=
  let R:=planeRect S S width
  let A:=((P|||C)&&&R)|||planeDiag S width
  decide (A&&&planeVertexRoute (Q|||planeDiag T width) width rs=A)

theorem fusedLocalSubset {P S W C:ℕ}
    (h:(((P|||C)&&&rectWord S S)|||diagWord S)&&&W=
      (((P|||C)&&&rectWord S S)|||diagWord S)):
    let E:=C^^^(C&&&rectWord S S)
    ((P&&&rectWord S S)|||diagWord S)&&&W=((P&&&rectWord S S)|||diagWord S) ∧
    E&&&rectWord S S=0 ∧
    C&&&((W&&&rectWord S S)|||E)=C := by
  dsimp only
  rw [and_eq_left_iff_bits] at h
  refine ⟨?_,?_,?_⟩
  · rw [and_eq_left_iff_bits]
    intro i hi
    apply h i
    simp only [Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true] at hi ⊢
    rcases hi with ⟨hp,hr⟩|hd
    · exact Or.inl ⟨Or.inl hp,hr⟩
    · exact Or.inr hd
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases C.testBit i <;> cases (rectWord S S).testBit i <;> decide
  · rw [and_eq_left_iff_bits]
    intro i hc
    cases hr:(rectWord S S).testBit i
    · simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hc,hr]
    · have hw:=h i (by simp [Nat.testBit_and,Nat.testBit_or,hc,hr])
      simp [Nat.testBit_and,Nat.testBit_or,hw,hr]

theorem planeFusedZero_extract {P S Q T C width l:ℕ} {rs:Route}
    (hl:l<width) (hv:rs.all (planeVertexValid width)=true)
    (h:planeFusedZeroCheck P S Q T C width rs=true) :
    let p:=planeWord P width l 256
    let s:=planeWord S width l 16
    let q:=planeWord Q width l 256
    let t:=planeWord T width l 16
    let c:=planeWord C width l 256
    let w:=routeWord (q|||diagWord t) (rs.map fun x=>(x.1,planeWord x.2 width l 16))
    let e:=c^^^(c&&&rectWord s s)
    ((p&&&rectWord s s)|||diagWord s)&&&w=((p&&&rectWord s s)|||diagWord s) ∧
    e&&&rectWord s s=0 ∧ c&&&((w&&&rectWord s s)|||e)=c := by
  simp only [planeFusedZeroCheck,decide_eq_true_eq] at h
  have hW:=planeRenamed_sound (Q:=Q) (T:=T) hl hv rfl
  have hh:=congrArg (fun w:ℕ=>planeWord w width l 256) h
  simp only [planeWord_or,planeWord_and,planeWord_rect hl,planeDiag_extract hl] at hh
  rw [hW] at hh
  dsimp only
  exact fusedLocalSubset hh

open Finset MaskGeneral

theorem planeFusedZeroGroup_sound {PP QQ DD UU SS CC NN MM KK JJ BB width l:ℕ}
    {q:WordClaim} {rev:Bool} {rs:Route}
    (hl:l<width) (hn:planeWord NN width l 5≤16)
    (hm:q.n≤16)
    (hqs:q.Sound)
    (hM:planeWord MM width l 5=q.n)
    (hQ:planeWord QQ width l 256=q.oriented rev)
    (hJ:q.k=(if rev then q.n-1-planeWord JJ width l 5 else planeWord JJ width l 5))
    (hB:planeWord BB width l 5-1≤q.b)
    (hSize:planeAddCheck (planePop DD width 16) (planePop UU width 16)
      (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 width 5=true)
    (hN:planeAddCheck (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 MM NN width 5=true)
    (hK:planeAddCheck (planePop DD width 16) JJ KK width 5=true)
    (hLess:planeLessAllCheck JJ MM width 5 (planeFullMask width)=true)
    (hCut:planeCutMasksCheck PP (planeRange16 NN width) DD UU SS width=true)
    (hAsc:PP&&&planeAscendingMask width=PP)
    (hDiag:QQ&&&planeDiagMask width=0)
    (hv:rs.all (planeVertexValid width)=true)
    (hFused:planeFusedZeroCheck PP SS QQ (planeRange16 MM width) CC width rs=true)
    {i j:Fin (planeWord NN width l 5)} (hne:i≠j)
    (hc:(planeWord CC width l 256).testBit (16*i.val+j.val)=true):
    ∀ a t:Tree (planeWord NN width l 5),¬selectsWithin (.cmp i j a t)
      (rel (wordMatrix (planeWord NN width l 5) (planeWord PP width l 256)))
      (planeWord KK width l 5) (planeWord BB width l 5) := by
  let n:=planeWord NN width l 5
  let d:=planeWord DD width l 16
  let u:=planeWord UU width l 16
  let s:=planeWord SS width l 16
  let p:=planeWord PP width l 256
  let k:=planeWord KK width l 5
  let b:=planeWord BB width l 5
  let rsl:=rs.map fun x=>(x.1,planeWord x.2 width l 16)
  have hrs:∀ r∈rsl,stageValid r.2 r.1:=by
    intro r hr
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hr
    rcases x with ⟨a,S⟩
    exact planeVertexValid_local hl (List.all_eq_true.mp hv _ hx)
  have hF:=planeRange16_extract hl hn
  have hT:=planeRange16_extract (N:=MM) hl (by rw [hM];exact hm)
  have hmask:=planeCutMasks_extract hl hCut
  dsimp only at hmask
  rw [hF] at hmask
  obtain ⟨hd,hu,hs,hdisj,hS,hIdeal,hFilter⟩:=localCutMasks_sound hn hmask.1 hmask.2.1 hmask.2.2.1 hmask.2.2.2.1 hmask.2.2.2.2.1 hmask.2.2.2.2.2
  have hdc:=planePop16_count hl hn hd
  have huc:=planePop16_count hl hn hu
  rw [countFin_eq] at hdc
  change planeWord (planePop DD width 16) width l 5=(maskSet n d).card at hdc
  rw [countFin_eq] at huc
  change planeWord (planePop UU width 16) width l 5=(maskSet n u).card at huc
  have hdu:=planeAddCheck_sound hl hSize
  have hnum:=planeAddCheck_sound hl hN
  have hkk:=planeAddCheck_sound hl hK
  rw [hdc,huc] at hdu
  rw [←hdu,hM] at hnum
  rw [hdc] at hkk
  have hlt:=planeLessAllCheck_sound hl (mask:=planeFullMask width)
    (by simp [planeFullMask,Nat.shiftLeft_eq,hl,Nat.testBit_two_pow_sub_one]) hLess
  rw [hM] at hlt
  have hcard:(maskSet n d).card+q.n+(maskSet n u).card=n:=by omega
  have hk:(maskSet n d).card≤k:=by omega
  have hkm:k<(maskSet n d).card+q.n:=by omega
  have hj:k-(maskSet n d).card=planeWord JJ width l 5:=by omega
  have hhard:=wordClaim_orientedHard hqs hm hlt hJ hB
  rw [←hj] at hhard
  have hTopo:=planeAscending_sound hl hn hAsc
  have hPd (i:Fin 16):p.testBit (16*i.val+i.val)=false:=by
    cases h:p.testBit (16*i.val+i.val)
    · rfl
    · exfalso
      change (planeWord PP width l 256).testBit (16*i.val+i.val)=true at h
      rw [planeWord_bit,Bool.and_eq_true] at h
      have hh:=(and_eq_left_iff_bits _ _).mp hAsc _ h.2
      rw [planeAscendingMask_bit hl] at hh
      simp at hh
  have hQd (i:Fin 16):(q.oriented rev).testBit (16*i.val+i.val)=false:=by
    have hh:=congrArg (fun w:ℕ=>planeWord w width l 256) hDiag
    rw [planeWord_and,planeDiagMask_extract hl,planeWord_zero,hQ] at hh
    cases h:(q.oriented rev).testBit (16*i.val+i.val)
    · rfl
    · exfalso
      have hz:=(and_eq_zero_iff_bits _ _).mp hh _ h
      rw [diagConst_bit] at hz
      simp at hz
  have hFuse:=planeFusedZero_extract hl hv hFused
  dsimp only at hFuse
  rw [hQ,hT,hM] at hFuse
  obtain ⟨hRef,hE,hCov⟩:=hFuse
  exact localRouteZeroGroup hn hrs hdisj hcard hS hTopo hIdeal hFilter hk hkm hPd hQd hRef rfl hE hCov hhard hne hc

#print axioms planeFusedZero_extract
#print axioms planeFusedZeroGroup_sound
end SelectionProjection.Certificate.WideGeneral

import PlaneChargedMasks
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral
theorem planeChargedGroup_sound {PP QQ DD UU SS NN MM KK JJ BB width l:ℕ}
    {q:WordClaim} {rev:Bool} {rs:Route}
    (hl:l<width) (hn:planeWord NN width l 5≤16)
    (hm:q.n≤16)
    (hqs:q.Sound)
    (hM:planeWord MM width l 5=q.n)
    (hQ:planeWord QQ width l 256=q.oriented rev)
    (hJ:q.k=(if rev then q.n-1-planeWord JJ width l 5 else planeWord JJ width l 5))
    (c:ℕ)
    (hcb:c≤planeWord BB width l 5)
    (hB:planeWord BB width l 5-c-1≤q.b)
    (hCharge:c≤planeWord (planePop (planeChargedX PP (planeRange16 NN width) DD UU width) width 16) width l 5+
      planeWord (planePop (planeChargedY PP (planeRange16 NN width) DD UU width) width 16) width l 5)
    (hSize:planeAddCheck (planePop DD width 16) (planePop UU width 16)
      (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 width 5=true)
    (hN:planeAddCheck (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 MM NN width 5=true)
    (hK:planeAddCheck (planePop DD width 16) JJ KK width 5=true)
    (hLess:planeLessAllCheck JJ MM width 5 (planeFullMask width)=true)
    (hCut:planeCutMasksCheck PP (planeRange16 NN width) DD UU SS width=true)
    (hAsc:PP&&&planeAscendingMask width=PP)
    (hDiag:QQ&&&planeDiagMask width=0)
    (hv:rs.all (planeVertexValid width)=true)
    (hRef:planeRefCheck PP SS (planeVertexRoute (QQ|||planeDiag (planeRange16 MM width) width) width rs) width=true)
    {i j:Fin (planeWord NN width l 5)} (hne:i≠j)
    (hc:(planeWord (planeVertexRoute (QQ|||planeDiag (planeRange16 MM width) width) width rs&&&
      planeRect SS SS width|||planeChargedExtras DD UU SS
        (planeChargedX PP (planeRange16 NN width) DD UU width)
        (planeChargedY PP (planeRange16 NN width) DD UU width) width) width l 256).testBit (16*i.val+j.val)=true):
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
  have hX:=planeChargedX_count (P:=PP) (U:=UU) hl hn hF hd
  have hY:=planeChargedY_count (P:=PP) (D:=DD) hl hn hF hu
  rw [hX,hY] at hCharge
  have hA:=of_decide_eq_true hRef
  have hA':=congrArg (fun v:ℕ=>planeWord v width l 256) hA
  simp only [planeWord_and,planeWord_or,planeWord_rect hl,planeDiag_extract hl] at hA'
  rw [planeRenamed_sound (Q:=QQ) (T:=planeRange16 MM width) hl hv rfl,hQ,hT,hM] at hA'
  obtain ⟨hmap,hinc⟩:=localDiagonalFacts hrs hPd hQd hA' rfl
  let f:Fin n→ℕ:=fun x=>routeMap rsl x.val
  have hf:∀ x,x∉maskSet n d→x∉maskSet n u→f x<q.n:=by
    intro x hd hu
    exact hmap ⟨x.val,x.isLt.trans_le hn⟩ ((hS x).mpr ⟨hd,hu⟩)
  have hi:∀ x y,f x=f y→x=y:=by
    intro x y h
    have he:=routeMap_inj rsl hrs ⟨x.val,x.isLt.trans_le hn⟩ ⟨y.val,y.isLt.trans_le hn⟩ h
    exact Fin.ext (congrArg (fun z:Fin 16=>z.val) he)
  refine routeChargedNaturalRefute hdisj hcard hf hi hTopo hIdeal hFilter hk hkm ?_ hCharge hcb hhard hne ?_
  · intro x y hxd hxu hyd hyu hp
    let x':Fin 16:=⟨x.val,x.isLt.trans_le hn⟩
    let y':Fin 16:=⟨y.val,y.isLt.trans_le hn⟩
    have hbit:(p&&&rectWord s s).testBit (16*x.val+y.val)=true:=by
      rw [Nat.testBit_and]
      change (p.testBit (16*x'.val+y'.val) && (rectWord s s).testBit (16*x'.val+y'.val))=true
      rw [rectWord_bit]
      simp only [Bool.and_eq_true]; exact ⟨hp,(hS x).mpr ⟨hxd,hxu⟩,(hS y).mpr ⟨hyd,hyu⟩⟩
    have h:= (and_eq_left_iff_bits _ _).mp hinc _ hbit
    have hh:=routeWord_bit (q.oriented rev) rsl hrs x' y'
    change (routeWord (q.oriented rev) rsl).testBit (16*x.val+y.val)=
      (q.oriented rev).testBit (16*f x+f y) at hh
    rw [hh] at h
    exact h
  · rw [planeWord_or,Nat.testBit_or,Bool.or_eq_true] at hc
    rcases hc with hc|hc
    · right
      rw [planeWord_and,planeWord_rect hl,Nat.testBit_and,Bool.and_eq_true] at hc
      let i':Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
      let j':Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
      have hr: (rectWord s s).testBit (16*i'.val+j'.val)=true:=hc.2
      rw [rectWord_bit,Bool.and_eq_true] at hr
      have ⟨hiD,hiU⟩:=(hS i).mp hr.1
      have ⟨hjD,hjU⟩:=(hS j).mp hr.2
      refine ⟨hiD,hiU,hjD,hjU,Or.inl ?_⟩
      rw [planeRenamed_sound (Q:=QQ) (T:=planeRange16 MM width) hl hv rfl,hQ,hT,hM] at hc
      have hbit:=hc.1
      have hh:=routeWord_bit (q.oriented rev|||diagWord (2^q.n-1)) rsl hrs i' j'
      change (routeWord (q.oriented rev|||diagWord (2^q.n-1)) rsl).testBit (16*i.val+j.val)=
        (q.oriented rev|||diagWord (2^q.n-1)).testBit (16*f i+f j) at hh
      change (routeWord (q.oriented rev|||diagWord (2^q.n-1)) rsl).testBit (16*i.val+j.val)=true at hbit
      rw [hh,Nat.testBit_or,Bool.or_eq_true] at hbit
      rcases hbit with hh|hh
      · exact hh
      · exfalso
        have hne':routeMap rsl i.val≠routeMap rsl j.val:=fun e=>hne (hi i j e)
        let a:Fin 16:=⟨routeMap rsl i.val,routeMap_bound rsl hrs i'⟩
        let b':Fin 16:=⟨routeMap rsl j.val,routeMap_bound rsl hrs j'⟩
        change (diagWord (2^q.n-1)).testBit (16*a.val+b'.val)=true at hh
        rw [diagWord_bit,Bool.and_eq_true] at hh
        exact hne' (congrArg Fin.val (of_decide_eq_true hh.2))
    · left
      have hx:=planeChargedExtras_sound hl hn hF hdisj hS i j hc
      exact ⟨(i,j),by simp [hx.1],hx.2⟩


#print axioms planeChargedGroup_sound
end SelectionProjection.Certificate.WideGeneral

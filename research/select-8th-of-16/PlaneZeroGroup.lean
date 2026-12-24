import PlaneCutMasks
import PlanePop
import LocalRouteZeroGroup
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

/-- A zero-charge comparison group is certified by whole-table bit
operations, without individual cut-permutation witnesses. The hard
claim and its size/rank/budget must still be linked to the claim ledger. -/
theorem planeZeroGroup_sound {PP QQ DD UU SS EE CC WW NN MM KK JJ BB width l:ℕ}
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
    (hExtra:EE&&&planeRect SS SS width=0)
    (hv:rs.all (planeVertexValid width)=true)
    (hR:planeVertexRoute (QQ|||planeDiag (planeRange16 MM width) width) width rs=WW)
    (hI:planeRefCheck PP SS WW width=true)
    (hC:planeCoverCheck WW SS EE CC width=true)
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
  have hW:=planeRenamed_sound hl hv hR
  rw [hQ,hT,hM] at hW
  change planeWord WW width l 256=routeWord (q.oriented rev|||diagWord (2^q.n-1)) rsl at hW
  have hRef:=planeRefCheck_sound hl hI
  have hCov:=planeCoverCheck_sound hl hC
  dsimp only at hRef hCov
  rw [hW] at hRef hCov
  have hE:planeWord EE width l 256&&&rectWord s s=0:=by
    simpa only [planeWord_and,planeWord_rect hl,planeWord_zero] using
      congrArg (fun w:ℕ=>planeWord w width l 256) hExtra
  exact localRouteZeroGroup hn hrs hdisj hcard hS hTopo hIdeal hFilter hk hkm hPd hQd hRef rfl hE hCov hhard hne hc

#print axioms planeZeroGroup_sound
end SelectionProjection.Certificate.WideGeneral

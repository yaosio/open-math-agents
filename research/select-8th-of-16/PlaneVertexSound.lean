import PlaneSwapWord
namespace SelectionProjection.Certificate.WideGeneral

theorem rectRow_disjoint {S d:ℕ} (h:stageValid S d):
    rectWord S 65535&&&(rectWord S 65535<<<(16*d))=0 := by
  apply (and_eq_zero_iff_bits _ _).mpr
  intro t ht
  by_cases he:t<256
  · let i:Fin 16:=⟨t/16,by omega⟩
    let j:Fin 16:=⟨t%16,by omega⟩
    have hidx:16*i.val+j.val=t:=by dsimp [i,j];omega
    rw [←hidx,rectWord_bit,full16_bit,Bool.and_true] at ht
    rw [←hidx,rectRowShift_bit]
    exact (and_eq_zero_iff_bits _ _).mp h.2.2.1 _ ht
  · have hf:=Nat.testBit_lt_two_pow ((rectWord_bound S 65535).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 256≤t)))
    rw [ht] at hf
    contradiction

theorem rectCol_disjoint {S d:ℕ} (h:stageValid S d):
    rectWord 65535 S&&&(rectWord 65535 S<<<d)=0 := by
  apply (and_eq_zero_iff_bits _ _).mpr
  intro t ht
  by_cases he:t<256
  · let i:Fin 16:=⟨t/16,by omega⟩
    let j:Fin 16:=⟨t%16,by omega⟩
    have hidx:16*i.val+j.val=t:=by dsimp [i,j];omega
    rw [←hidx,rectWord_bit,full16_bit,Bool.true_and] at ht
    rw [←hidx,rectColShift_bit h]
    exact (and_eq_zero_iff_bits _ _).mp h.2.2.1 _ ht
  · have hf:=Nat.testBit_lt_two_pow ((rectWord_bound 65535 S).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 256≤t)))
    rw [ht] at hf
    contradiction

theorem planeVertexStage_extract {W S width d l:ℕ} (hl:l<width)
    (hv:planeVertexValid width (d,S)=true) :
    planeWord (planeVertexStage W S width d) width l 256=
    benesStage (planeWord W width l 256) (planeWord S width l 16) d := by
  have hs:=planeVertexValid_local hl hv
  have hR:=planeWord_rect (A:=S) (B:=planeFull width 16) hl
  rw [planeWord_full hl] at hR
  have hC:=planeWord_rect (A:=planeFull width 16) (B:=S) hl
  rw [planeWord_full hl] at hC
  unfold planeVertexStage
  dsimp only
  rw [planeWord_swap (d:=16*d) hl (by rw [hR];exact stageRow_bound hs)
      (by rw [hR];exact rectRow_disjoint hs),
    planeWord_swap (d:=d) hl (by rw [hC];exact stageCol_bound hs)
      (by rw [hC];exact rectCol_disjoint hs),hR,hC]
  rfl

theorem planeVertexRoute_extract {W width l:ℕ} {rs:Route} (hl:l<width)
    (hv:rs.all (planeVertexValid width)=true) :
    planeWord (planeVertexRoute W width rs) width l 256=
      routeWord (planeWord W width l 256) (rs.map fun p=>(p.1,planeWord p.2 width l 16)) := by
  induction rs with
  |nil=>rfl
  |cons r rs ih=>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    rcases r with ⟨d,S⟩
    simp only [planeVertexRoute,List.map_cons,routeWord]
    rw [planeVertexStage_extract hl hv.1,ih hv.2]

#print axioms planeVertexRoute_extract
end SelectionProjection.Certificate.WideGeneral

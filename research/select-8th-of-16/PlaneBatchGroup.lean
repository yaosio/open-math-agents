import LocalDiagonalRef
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

theorem localDiagonalCoverage {Q T S E C:ℕ} {rs:Route}
    (hrs:∀ r∈rs,stageValid r.2 r.1)
    (hc:C&&&((routeWord (Q|||diagWord T) rs&&&rectWord S S)|||E)=C)
    (i j:Fin 16) (hne:i≠j) (hbit:C.testBit (16*i.val+j.val)=true) :
    (wordGroupMask (routeWord Q rs) (transposeWord16 (routeWord Q rs)) S E).testBit (16*i.val+j.val)=true := by
  let W:=routeWord (Q|||diagWord T) rs
  have hh:=(and_eq_left_iff_bits _ _).mp hc _ hbit
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hh
  rcases hh with ⟨hw,hs⟩|he
  · have hx:=routeWord_bit (Q|||diagWord T) rs hrs i j
    change W.testBit (16*i.val+j.val)=_ at hx
    rw [hw] at hx
    let a:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    let d:Fin 16:=⟨routeMap rs j.val,routeMap_bound rs hrs j⟩
    have hne':a≠d:=fun h=>hne (routeMap_inj rs hrs i j (congrArg Fin.val h))
    have hq:(Q|||diagWord T).testBit (16*a.val+d.val)=true:=hx.symm
    simp only [Nat.testBit_or,diagWord_bit,hne',decide_false,Bool.and_false,Bool.or_false] at hq
    have hh':=routeWord_bit Q rs hrs i j
    change (routeWord Q rs).testBit (16*i.val+j.val)=Q.testBit (16*a.val+d.val) at hh'
    rw [hq] at hh'
    simp [wordGroupMask,Nat.testBit_or,Nat.testBit_and,hh',hs]
  · simp [wordGroupMask,Nat.testBit_or,Nat.testBit_and,he]


/-- From three bulk packed checks, extract a single mathematical branch
refutation. All data-linkage and semantic cut hypotheses are explicit. -/
theorem planeBatchGroup_sound {PP QQ SS TT EE CC WW width l n P k b:ℕ}
    {G:WordCut} {q:WordClaim} {rev:Bool} {rs:Route}
    (hl:l<width)
    (hn:0<n) (h16:n≤16)
    (hv:rs.all (planeVertexValid width)=true)
    (hR:planeVertexRoute (QQ|||planeDiag TT width) width rs=WW)
    (hI:planeRefCheck PP SS WW width=true)
    (hC:planeCoverCheck WW SS EE CC width=true)
    (hp:planeWord PP width l 256=P)
    (hq:planeWord QQ width l 256=q.oriented rev)
    (hs:planeWord SS width l 16=G.kept)
    (ht:planeWord TT width l 16=2^G.cut.m-1)
    (he:planeWord EE width l 256=G.extra)
    (hPd:∀ i:Fin 16,P.testBit (16*i.val+i.val)=false)
    (hQd:∀ i:Fin 16,(q.oriented rev).testBit (16*i.val+i.val)=false)
    (hcut:BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧
      (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧
      (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
      ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true →
        (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true)
    (hm:0<G.cut.m) (hm16:G.cut.m≤16) (hqn:q.n=G.cut.m) (hqs:q.Sound)
    (hj:k-(maskSet n G.cut.d).card<G.cut.m)
    (hk:q.k=(if rev then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card))
    (hb:b-G.charge-1≤q.b) {i j:Fin n} (hne:i≠j)
    (hc:(planeWord CC width l 256).testBit (16*i.val+j.val)=true):
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  let rsl:=rs.map fun p=>(p.1,planeWord p.2 width l 16)
  have hrs:∀ r∈rsl,stageValid r.2 r.1:=by
    intro r hr
    obtain ⟨p,hp',rfl⟩:=List.mem_map.mp hr
    rcases p with ⟨d,S⟩
    exact planeVertexValid_local hl (List.all_eq_true.mp hv _ hp')
  have hW:=planeRenamed_sound hl hv hR
  have hRef:=planeRefCheck_sound hl hI
  have hCov:=planeCoverCheck_sound hl hC
  rw [hq,ht] at hW
  change planeWord WW width l 256=routeWord (q.oriented rev|||diagWord (2^G.cut.m-1)) rsl at hW
  dsimp only at hRef hCov
  rw [hp,hs,hW] at hRef
  rw [hs,he,hW] at hCov
  obtain ⟨hvcut,hkeep,hmap,hx⟩:=hcut
  have hmap':allNat G.cut.m (fun i=>G.kept.testBit (G.cut.embed[i]!%n))=true:=by
    apply allNat_iff.mpr
    exact hmap
  have href:=localDiagonalRefCheck h16 hn hrs hPd hQd hRef rfl hmap'
  let i':Fin 16:=⟨i.val,i.isLt.trans_le h16⟩
  let j':Fin 16:=⟨j.val,j.isLt.trans_le h16⟩
  have hne':i'≠j':=fun h=>hne (Fin.ext (congrArg (fun x:Fin 16=>x.val) h))
  have hcoverage:=localDiagonalCoverage hrs hCov i' j' hne' hc
  exact wordClaim_groupMask_sound_blocks hn h16 hm hqn hm16 hqs hvcut hj hk hb href hkeep hx hne hcoverage

#print axioms planeBatchGroup_sound
end SelectionProjection.Certificate.WideGeneral

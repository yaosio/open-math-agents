import ModelLayout
import OMAReductions.R_e_topp46_3d_orth_2bend_R1_H2_R1
import Mathlib.Tactic

namespace OrthH1
open Equiv Finset OrthLabel OrthPortModel OrthWiring PortFactors ModelLayout
open OMA.S_e_topp46_3d_orth_2bend OrthBlock OrthAssemble
variable {n : Nat} {G : SimpleGraph (Fin n)}

set_option maxHeartbeats 2000000 in
theorem draw_model (L : Model G) : ∃ p r, Drawing G p r := by
  classical
  obtain ⟨M,hm,pair,external⟩ := OrthPortModel.matching L
  obtain ⟨X,s,c,out,level,levinj,matchkey,uniq,spacing,slots,grp,ord,opp,near_sign,face⟩ :=
    OrthWiring.wire M hm external
  let Xv := vx L X
  let Sv := vs L s
  let lv (b : Fin L.m) : Nat := if h : ∃ a, blockMap L a = b then level h.choose else 0
  have lvl (a : Fin (sixCount L) ⊕ Fin (nearCount L)) : lv (blockMap L a) = level a := by
    have h : ∃ v, blockMap L v = blockMap L a := ⟨a,rfl⟩
    simp only [lv,dif_pos h]
    rw [blockMap_inj L h.choose_spec]
  let Y (b : Fin L.m) : Int := 100*b.val
  let Z (b : Fin L.m) : Int := 100*lv b
  let top : Int := 100*((univ.sup lv : Nat)+1)
  have top_gt (b : Fin L.m) : Z b+15 < top := by
    have l : lv b ≤ univ.sup lv := le_sup (f:=lv) (mem_univ b)
    change 100*(lv b : Int)+15 < 100*((univ.sup lv : Nat)+1)
    omega
  have bottom_lt (b : Fin L.m) : (-50:Int) < Z b-15 := by
    change -50 < 100*(lv b:Int)-15
    omega
  have ysep : ∀ b d, b ≠ d → ∀ y, Y b-15 ≤ y → y ≤ Y b+15 → Y d-15 ≤ y → y ≤ Y d+15 → False := by
    intro b d ne y h1 h2 h3 h4
    change 100*(b.val:Int)-15 ≤ y at h1
    change y ≤ 100*(b.val:Int)+15 at h2
    change 100*(d.val:Int)-15 ≤ y at h3
    change y ≤ 100*(d.val:Int)+15 at h4
    exact ne (Fin.ext (by omega))
  have edgeports (u v : Fin n) (he : outEdge G L.blk u v) :
      ∃ a b : P L, (ver L a).val = u ∧ (ver L b).val = v ∧ M a = b ∧
        block a ≠ block b := by
    have tu : isTerminal L u := L.terminal u v he.2.2 he.2.1
    have tv : isTerminal L v := L.terminal v u he.2.2.symm he.2.1.symm
    let a := (portEq L).symm ⟨u,tu⟩
    let b := (portEq L).symm ⟨v,tv⟩
    have ea : (ver L a).val = u := congrArg Subtype.val ((portEq L).apply_symm_apply ⟨u,tu⟩)
    have eb : (ver L b).val = v := congrArg Subtype.val ((portEq L).apply_symm_apply ⟨v,tv⟩)
    have ne : block a ≠ block b := by
      intro eq
      apply he.2.2
      rw [← ea,← eb,ver_block,ver_block,eq]
    exact ⟨a,b,ea,eb,pair a b ⟨by rw [ea,eb]; exact he.2.1,ne⟩,ne⟩
  have portX (v : Fin n) (a : P L) (eq : (ver L a).val = v) : Xv v = X a := by
    rw [← eq]
    exact vx_port L X a
  have portS (v : Fin n) (a : P L) (eq : (ver L a).val = v) : Sv v = s a := by
    rw [← eq]
    exact vs_port L s a
  have portL (v : Fin n) (a : P L) (eq : (ver L a).val = v) : lv (L.blk v) = level (block a) := by
    rw [← eq,ver_block,lvl]
  have sameX (u v : Fin n) (he : outEdge G L.blk u v) : Xv u = Xv v := by
    obtain ⟨a,b,ea,eb,ma,ne⟩ := edgeports u v he
    rw [portX u a ea,portX v b eb,← ma,matchkey]
  have differentX (u v w t : Fin n) (he : outEdge G L.blk u v) (hf : outEdge G L.blk w t)
      (ne : (u,v) ≠ (w,t)) : Xv u ≠ Xv w := by
    obtain ⟨a,b,ea,eb,ma,ab⟩ := edgeports u v he
    obtain ⟨d,f,ed,ef,md,df⟩ := edgeports w t hf
    rw [portX u a ea,portX w d ed]
    intro eq
    rcases uniq a d eq with h|h
    · have h1 : u=w := ea.symm.trans ((congrArg (fun p => (ver L p).val) h).trans ed)
      have h2 : b=f := ma.symm.trans ((congrArg M h).trans md)
      have h3 : v=t := eb.symm.trans ((congrArg (fun p => (ver L p).val) h2).trans ef)
      exact ne (Prod.ext h1 h3)
    · have h1 : a=f := h.trans md
      have h2 : b=d := ma.symm.trans ((congrArg M h).trans (hm d))
      have ut : u=t := ea.symm.trans ((congrArg (fun p => (ver L p).val) h1).trans ef)
      have vw : v=w := eb.symm.trans ((congrArg (fun p => (ver L p).val) h2).trans ed)
      have hu := he.1
      have hw := hf.1
      omega
  have facing (u v : Fin n) (he : outEdge G L.blk u v) :
      (Sv u = true → Sv v = false → lv (L.blk u) < lv (L.blk v)) ∧
      (Sv v = true → Sv u = false → lv (L.blk v) < lv (L.blk u)) := by
    obtain ⟨a,b,ea,eb,ma,ab⟩ := edgeports u v he
    rw [portS u a ea,portS v b eb,portL u a ea,portL v b eb]
    have mb : M b = a := by rw [← ma,hm a]
    have an : M a ≠ a := by rw [ma]; exact fun eq => ab (congrArg block eq.symm)
    have bn : M b ≠ b := by rw [mb]; exact fun eq => ab (congrArg block eq)
    exact ⟨fun x y => by rw [← ma] at y ⊢; exact face a an x y,
      fun x y => by rw [← mb] at y ⊢; exact face b bn x y⟩
  let height (u v : Fin n) : Int :=
    if Sv u then
      if Sv v then top else Z (L.blk u)+50
    else if Sv v then Z (L.blk v)+50 else -50
  have middle_gap (a b : Fin L.m) : ¬ (Z b-15 ≤ Z a+50 ∧ Z a+50 ≤ Z b+15) := by
    intro h
    change 100*(lv b:Int)-15 ≤ 100*(lv a:Int)+50 ∧
      100*(lv a:Int)+50 ≤ 100*(lv b:Int)+15 at h
    omega
  have gap (u v : Fin n) (_ : outEdge G L.blk u v) (b : Fin L.m) :
      ¬ (Z b-15 ≤ height u v ∧ height u v ≤ Z b+15) := by
    cases hu : Sv u <;> cases hv : Sv v
    · have q := bottom_lt b
      simp [height,hu,hv]
      omega
    · simpa [height,hu,hv] using middle_gap (L.blk v) b
    · simpa [height,hu,hv] using middle_gap (L.blk u) b
    · have q := top_gt b
      simp [height,hu,hv]
      omega
  have direction (u v : Fin n) (he : outEdge G L.blk u v) (w : Fin n) (hw : w=u ∨ w=v) :
      if Sv w then Z (L.blk w)+15 < height u v else height u v < Z (L.blk w)-15 := by
    have fac := facing u v he
    rcases hw with h|h
    · subst w
      cases hu : Sv u <;> cases hv : Sv v
      · simpa [height,hu,hv] using bottom_lt (L.blk u)
      · have h := fac.2 hv hu
        simp [height,hu,hv]
        change 100*(lv (L.blk v):Int)+50 < 100*(lv (L.blk u):Int)-15
        omega
      · simp [height,hu,hv]
      · simpa [height,hu,hv] using top_gt (L.blk u)
    · subst w
      cases hu : Sv u <;> cases hv : Sv v
      · simpa [height,hu,hv] using bottom_lt (L.blk v)
      · simp [height,hu,hv]
      · have h := fac.1 hu hv
        simp [height,hu,hv]
        change 100*(lv (L.blk u):Int)+50 < 100*(lv (L.blk v):Int)-15
        omega
      · simpa [height,hu,hv] using top_gt (L.blk v)
  let D (b : Fin L.m) : Plan L b (L.kind b) Xv Sv (Y b) (Z b) :=
    Classical.choice (ModelLayout.plans L M external X s c out uniq spacing slots grp ord opp near_sign Y Z b)
  let lab (b : Fin L.m) := (D b).lab
  let K (b : Fin L.m) := (L.kind b).size
  let Sh (b : Fin L.m) := (L.kind b).shape
  let S (b : Fin L.m) := (L.kind b).terminals
  let Xlocal (b : Fin L.m) (i : Fin (K b)) := Xv ((lab b).symm i).val
  let slocal (b : Fin L.m) (i : Fin (K b)) := Sv ((lab b).symm i).val
  have local_x (v : Fin n) : Xlocal (L.blk v) (ix L.blk K lab v (L.blk v) rfl) = Xv v := by
    simp [Xlocal,ix]
  have local_s (v : Fin n) : slocal (L.blk v) (ix L.blk K lab v (L.blk v) rfl) = Sv v := by
    simp [slocal,ix]
  apply OrthAssemble.assemble G L.blk K lab Sh S Xlocal Y Z slocal
    (fun b => (D b).fitted) (fun u v e b hu hv => (D b).adj ⟨u,hu⟩ ⟨v,hv⟩ e) L.nonisolated ysep
  · intro u v he
    rw [local_x,local_x]
    exact sameX u v he
  · intro u v a b he hf ne
    rw [local_x,local_x]
    exact differentX u v a b he hf ne
  · intro u v he
    exact ⟨(D (L.blk u)).term u v rfl he.2.2.symm he.2.1 rfl,
      (D (L.blk v)).term v u rfl he.2.2 he.2.1.symm rfl⟩
  · exact gap
  · intro u v he w hw
    rw [local_s]
    exact direction u v he w hw

theorem main : OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1.H1 := by
  intro n G inst degree cover
  obtain ⟨L⟩ := OrthLabel.label_model G degree (fun v => by
    obtain ⟨C,hv,card,adj⟩ := cover v
    exact ⟨C,⟨card,adj⟩,hv⟩)
  exact draw_model L

#print axioms main
end OrthH1

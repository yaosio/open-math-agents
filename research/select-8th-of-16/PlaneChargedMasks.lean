import DirectAutoCoverage
import RouteChargedNatural
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

/-- Per lane, keep exactly the deleted vertices with no forbidden edge
to the retained side of the projection. -/
def planeBadRows (P H width:ℕ):ℕ :=
  packLaneList width ((List.range 16).map fun i=>
    laneSlice (spreadOr width 4 (planeRow P width i&&&H)) width 0)

theorem planeBadRows_bit {P H width l:ℕ} (hl:l<width) (i:Fin 16):
    (planeBadRows P H width).testBit (width*i.val+l)=true ↔
      ∃ j:Fin 16,P.testBit (width*(16*i.val+j.val)+l)=true ∧
        H.testBit (width*j.val+l)=true := by
  let f:=fun i:ℕ=>laneSlice (spreadOr width 4 (planeRow P width i&&&H)) width 0
  have hh:((List.range 16).map f)[i.val]?=some (f i.val):=by simp [i.isLt]
  have he:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hh)
  change (laneSlice (planeBadRows P H width) width i.val).testBit l=(f i.val&&&(2^width-1)).testBit l at he
  have hf:(planeBadRows P H width).testBit (width*i.val+l)=
      (spreadOr width 4 (planeRow P width i.val&&&H)).testBit l:=by
    simpa [laneSlice_bit,hl,f,Nat.testBit_and,Nat.testBit_two_pow_sub_one] using he
  rw [hf,spreadOr_bit]
  constructor
  · rintro ⟨j,hj,h⟩
    let q:Fin 16:=⟨j,hj⟩
    rw [Nat.add_comm] at h
    simp only [Nat.testBit_and,Bool.and_eq_true] at h
    exact ⟨q,(planeRow_bit hl i q).symm ▸ h.1,h.2⟩
  · rintro ⟨j,hp,hH⟩
    refine ⟨j.val,j.isLt,?_⟩
    rw [Nat.add_comm,Nat.testBit_and,Bool.and_eq_true,planeRow_bit hl i j]
    exact ⟨hp,hH⟩

def planeChargedX (P F D U width:ℕ):ℕ :=
  D^^^(D&&&planeBadRows P (F^^^(F&&&U)) width)
def planeChargedY (P F D U width:ℕ):ℕ :=
  U^^^(U&&&planeBadRows (planeTranspose P width) (F^^^(F&&&D)) width)

theorem planeChargedX_bit {P F D U width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (i:Fin n):
    (planeWord (planeChargedX P F D U width) width l 16).testBit i.val=true ↔
      i∈(maskSet n (planeWord D width l 16)).filter
        (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) x y→
          y∈maskSet n (planeWord U width l 16)) := by
  let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  have hi:i.val<16:=x.isLt
  have hD:(planeWord D width l 16).testBit i.val=D.testBit (width*i.val+l):=by simp [planeWord_bit,hi]
  change (planeWord (planeChargedX P F D U width) width l 16).testBit x.val=true ↔ _
  rw [planeWord_bit]
  simp only [hi,decide_true,Bool.true_and,planeChargedX,Nat.testBit_xor,Nat.testBit_and]
  have hbad: (planeBadRows P (F^^^(F&&&U)) width).testBit (width*x.val+l)=true ↔
      ∃ y:Fin n,rel (wordMatrix n (planeWord P width l 256)) i y ∧
        y∉maskSet n (planeWord U width l 16) := by
    rw [planeBadRows_bit hl x]
    constructor
    · rintro ⟨y,hp,houtside⟩
      have hF' : F.testBit (width*y.val+l)=true := by
        simp only [Nat.testBit_xor,Nat.testBit_and] at houtside
        cases h:F.testBit (width*y.val+l) <;> simp_all
      have hu:U.testBit (width*y.val+l)=false:=by
        simp [Nat.testBit_xor,Nat.testBit_and,hF'] at houtside
        simpa using houtside
      have hy:(planeWord F width l 16).testBit y.val=true:=by simp [planeWord_bit,y.isLt,hF']
      rw [hF,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hy
      let j:Fin n:=⟨y.val,hy⟩
      refine ⟨j,?_,?_⟩
      · change (planeWord P width l 256).testBit (16*x.val+y.val)=true
        have hh:16*x.val+y.val<256:=by have:=x.isLt;have:=y.isLt;omega
        simp [planeWord_bit,hh,hp]
      · simp [maskSet,j,planeWord_bit,y.isLt,hu]
    · rintro ⟨j,hp,hu⟩
      let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
      have hh:16*x.val+y.val<256:=by have:=x.isLt;have:=y.isLt;omega
      change (planeWord P width l 256).testBit (16*x.val+y.val)=true at hp
      have hp':P.testBit (width*(16*x.val+y.val)+l)=true:=by simpa [planeWord_bit,hh] using hp
      have hf:(planeWord F width l 16).testBit y.val=true:=by simp [hF,Nat.testBit_two_pow_sub_one,y,j.isLt]
      have hf':F.testBit (width*y.val+l)=true:=by simpa [planeWord_bit,y.isLt] using hf
      have hu':U.testBit (width*y.val+l)=false:=by simpa [maskSet,planeWord_bit,y.isLt,y] using hu
      exact ⟨y,hp',by simp [Nat.testBit_xor,Nat.testBit_and,hf',hu']⟩
  rw [Finset.mem_filter]
  have hm:i∈maskSet n (planeWord D width l 16) ↔
      (planeWord D width l 16).testBit i.val=true:=by simp [maskSet]
  rw [hm,hD]
  simp only [x,hi,decide_true,Bool.true_and] at *

  cases hd:D.testBit (width*i.val+l)
  · simp [x,hd]
  · simp only [x,hd,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and]
    constructor
    · intro h y hp
      by_contra hy
      have he:=hbad.mpr ⟨y,hp,hy⟩
      simp [he] at h
    · intro h
      cases he:(planeBadRows P (F^^^(F&&&U)) width).testBit (width*i.val+l)
      · rfl
      · obtain ⟨y,hp,hu⟩:=hbad.mp he
        exact False.elim (hu (h y hp))

#print axioms planeChargedX_bit

theorem planeChargedY_bit {P F D U width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (i:Fin n):
    (planeWord (planeChargedY P F D U width) width l 16).testBit i.val=true ↔
      i∈(maskSet n (planeWord U width l 16)).filter
        (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) y x→
          y∈maskSet n (planeWord D width l 16)) := by
  have h:=planeChargedX_bit (P:=planeTranspose P width) (D:=U) (U:=D) hl hn hF i
  unfold planeChargedY
  change (planeWord (planeChargedX (planeTranspose P width) F U D width) width l 16).testBit i.val=true ↔ _
  rw [h,Finset.mem_filter,Finset.mem_filter]
  rw [planeTranspose_extract hl]
  simp only [transposeWord_eq_dual hn,dual,rel]

def planeChargedExtras (D U S X Y width:ℕ):ℕ :=
  let a:=D^^^(D&&&X)
  let b:=U^^^(U&&&Y)
  planeRect D U width ||| planeRect a S width ||| planeRect S b width |||
    ((planeRect a D width|||planeRect U b width)&&&planeAscendingMask width)

#print axioms planeChargedY_bit

theorem planeChargedX_count {P F D U width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (hd:planeWord D width l 16<2^n):
    planeWord (planePop (planeChargedX P F D U width) width 16) width l 5=
      ((maskSet n (planeWord D width l 16)).filter
        (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) x y→
          y∈maskSet n (planeWord U width l 16))).card := by
  have hb:planeWord (planeChargedX P F D U width) width l 16<2^n:=by
    simp only [planeChargedX,planeWord_xor,planeWord_and]
    exact Nat.xor_lt_two_pow hd (Nat.and_le_left.trans_lt hd)
  rw [planePop16_count hl hn hb,countFin_eq]
  congr 1
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  exact planeChargedX_bit hl hn hF i

theorem planeChargedY_count {P F D U width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (hd:planeWord U width l 16<2^n):
    planeWord (planePop (planeChargedY P F D U width) width 16) width l 5=
      ((maskSet n (planeWord U width l 16)).filter
        (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) y x→
          y∈maskSet n (planeWord D width l 16))).card := by
  have hb:planeWord (planeChargedY P F D U width) width l 16<2^n:=by
    simp only [planeChargedY,planeWord_xor,planeWord_and]
    exact Nat.xor_lt_two_pow hd (Nat.and_le_left.trans_lt hd)
  rw [planePop16_count hl hn hb,countFin_eq]
  congr 1
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  exact planeChargedY_bit hl hn hF i

#print axioms planeChargedX_count
#print axioms planeChargedY_count

/-- Every oriented extra bit is genuinely wasted, even when the cut
charges deleted vertices. The natural ordering suffices for these bits. -/
theorem planeChargedExtras_sound {P F D U S width l n:ℕ}
    (hl:l<width) (hn:n≤16) (hF:planeWord F width l 16=2^n-1)
    (hdisj:Disjoint (maskSet n (planeWord D width l 16)) (maskSet n (planeWord U width l 16)))
    (hS:∀ i:Fin n,(planeWord S width l 16).testBit i.val=true ↔
      i∉maskSet n (planeWord D width l 16) ∧ i∉maskSet n (planeWord U width l 16))
    (i j:Fin n)
    (h:(planeWord (planeChargedExtras D U S (planeChargedX P F D U width)
      (planeChargedY P F D U width) width) width l 256).testBit (16*i.val+j.val)=true):
    let d:=planeWord D width l 16
    let u:=planeWord U width l 16
    let XX:=(maskSet n d).filter (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) x y→y∈maskSet n u)
    let YY:=(maskSet n u).filter (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) y x→y∈maskSet n d)
    naturalFixed d u i j=true ∧ (i∈maskSet n d∨j∈maskSet n u) ∧
      ¬(i∈XX ∧ j∉maskSet n u) ∧ ¬(j∈YY ∧ i∉maskSet n d) := by
  let a:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  let b:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
  have hi:a.val<16:=a.isLt
  have hj:b.val<16:=b.isLt
  have hD (z:Fin n):(D.testBit (width*z.val+l)=true) ↔
      z∈maskSet n (planeWord D width l 16):=by
    have hz:z.val<16:=z.isLt.trans_le hn
    simp [maskSet,planeWord_bit,hz]
  have hU (z:Fin n):(U.testBit (width*z.val+l)=true) ↔
      z∈maskSet n (planeWord U width l 16):=by
    have hz:z.val<16:=z.isLt.trans_le hn
    simp [maskSet,planeWord_bit,hz]
  have hSS (z:Fin n):(S.testBit (width*z.val+l)=true) ↔
      z∉maskSet n (planeWord D width l 16) ∧ z∉maskSet n (planeWord U width l 16):=by
    have hz:z.val<16:=z.isLt.trans_le hn
    simpa [planeWord_bit,hz] using hS z
  let X:=planeChargedX P F D U width
  let Y:=planeChargedY P F D U width
  let XX:=(maskSet n (planeWord D width l 16)).filter
    (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) x y→y∈maskSet n (planeWord U width l 16))
  let YY:=(maskSet n (planeWord U width l 16)).filter
    (fun x=>∀ y,rel (wordMatrix n (planeWord P width l 256)) y x→y∈maskSet n (planeWord D width l 16))
  have hX (z:Fin n):(X.testBit (width*z.val+l)=true) ↔ z∈XX:=by
    have hz:z.val<16:=z.isLt.trans_le hn
    simpa [planeWord_bit,hz,X,XX] using planeChargedX_bit hl hn hF z
  have hY (z:Fin n):(Y.testBit (width*z.val+l)=true) ↔ z∈YY:=by
    have hz:z.val<16:=z.isLt.trans_le hn
    simpa [planeWord_bit,hz,Y,YY] using planeChargedY_bit hl hn hF z
  have hdnot (z:Fin n):(D^^^(D&&&X)).testBit (width*z.val+l)=true ↔
      z∈maskSet n (planeWord D width l 16) ∧ z∉XX:=by
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases hd:D.testBit (width*z.val+l) <;> cases hx:X.testBit (width*z.val+l) <;>
      simp [←hD,←hX,hd,hx]
  have hunot (z:Fin n):(U^^^(U&&&Y)).testBit (width*z.val+l)=true ↔
      z∈maskSet n (planeWord U width l 16) ∧ z∉YY:=by
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases hu:U.testBit (width*z.val+l) <;> cases hy:Y.testBit (width*z.val+l) <;>
      simp [←hU,←hY,hu,hy]
  have hh:16*i.val+j.val<256:=by have:=a.isLt;have:=b.isLt;omega
  rw [planeWord_bit,Bool.and_eq_true] at h
  have h':(planeChargedExtras D U S X Y width).testBit (width*(16*a.val+b.val)+l)=true:=h.2
  simp only [planeChargedExtras,Nat.testBit_or,Nat.testBit_and,
    planeRect_bit hl,planeAscendingMask_bit hl,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at h'
  change (((D.testBit (width*i.val+l)=true ∧ U.testBit (width*j.val+l)=true) ∨
     ((D^^^(D&&&X)).testBit (width*i.val+l)=true ∧ S.testBit (width*j.val+l)=true)) ∨
     (S.testBit (width*i.val+l)=true ∧ (U^^^(U&&&Y)).testBit (width*j.val+l)=true)) ∨
     (((D^^^(D&&&X)).testBit (width*i.val+l)=true ∧ D.testBit (width*j.val+l)=true) ∨
       (U.testBit (width*i.val+l)=true ∧ (U^^^(U&&&Y)).testBit (width*j.val+l)=true)) ∧ i<j at h'
  simp only [hD,hU,hSS,hdnot,hunot] at h'
  dsimp only
  change naturalFixed (planeWord D width l 16) (planeWord U width l 16) i j=true ∧
    (_∨_) ∧ ¬(i∈XX ∧ _) ∧ ¬(j∈YY ∧ _)
  have hxd:∀ z∈XX,z∈maskSet n (planeWord D width l 16):=Finset.filter_subset _ _
  have hyu:∀ z∈YY,z∈maskSet n (planeWord U width l 16):=Finset.filter_subset _ _
  have hfix (di dj ui uj:Bool)
      (hdi:(planeWord D width l 16).testBit i.val=di)
      (hdj:(planeWord D width l 16).testBit j.val=dj)
      (hui:(planeWord U width l 16).testBit i.val=ui)
      (huj:(planeWord U width l 16).testBit j.val=uj):
      naturalFixed (planeWord D width l 16) (planeWord U width l 16) i j=
      (if di then if dj then decide (i<j) else true else if ui then if uj then decide (i<j) else false else if dj then false else true):=by
    simp [naturalFixed,hdi,hdj,hui,huj]
  rcases h' with ((hDU|hDS)|hSU)|(⟨hDD|hUU,hij⟩)
  · have hnj:=fun h=>Finset.disjoint_left.mp hdisj h hDU.2
    refine ⟨?_,Or.inl hDU.1,fun h=>h.2 hDU.2,fun h=>h.2 hDU.1⟩
    have hni:=fun h=>Finset.disjoint_left.mp hdisj hDU.1 h
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and] at hDU hnj hni
    simp [naturalFixed,hDU.1,show (planeWord D width l 16).testBit j.val=false by simpa using hnj,hDU.2]
  · obtain ⟨⟨hd,hx⟩,hjd,hju⟩:=hDS
    refine ⟨?_,Or.inl hd,fun h=>hx h.1,fun h=>hju (hyu _ h.1)⟩
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and] at hd hjd
    simp [naturalFixed,hd,show (planeWord D width l 16).testBit j.val=false by simpa using hjd]
  · obtain ⟨⟨hid,hiu⟩,hu,hy⟩:=hSU
    have hjd:=fun h=>Finset.disjoint_left.mp hdisj h hu
    refine ⟨?_,Or.inr hu,fun h=>hid (hxd _ h.1),fun h=>hy h.1⟩
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and] at hid hiu hjd
    simp [naturalFixed,show (planeWord D width l 16).testBit i.val=false by simpa using hid,
      show (planeWord U width l 16).testBit i.val=false by simpa using hiu,
      show (planeWord D width l 16).testBit j.val=false by simpa using hjd]
  · obtain ⟨⟨hd,hx⟩,hdj⟩:=hDD
    refine ⟨?_,Or.inl hd,fun h=>hx h.1,fun h=>h.2 hd⟩
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and] at hd hdj
    simp [naturalFixed,hd,hdj,hij]
  · obtain ⟨hu,huj,hy⟩:=hUU
    have hid:=fun h=>Finset.disjoint_left.mp hdisj h hu
    have hjd:=fun h=>Finset.disjoint_left.mp hdisj h huj
    refine ⟨?_,Or.inr huj,fun h=>h.2 huj,fun h=>hy h.1⟩
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and] at hu huj hid hjd
    simp [naturalFixed,show (planeWord D width l 16).testBit i.val=false by simpa using hid,hu,huj,hij]

#print axioms planeChargedExtras_sound
end SelectionProjection.Certificate.WideGeneral

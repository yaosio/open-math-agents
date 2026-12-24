import PlaneRefSound
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

/-- Local semantic reference check from already-validated packed inclusion.
The expensive permutation and inclusion are supplied as equalities. -/
theorem localDiagonalRefCheck {P Q S T n m:ℕ} {rs:Route} {embed:Array ℕ}
    (h16:n≤16) (hn:0<n)
    (hrs:∀ r∈rs,stageValid r.2 r.1)
    (hPd:∀ i:Fin 16,P.testBit (16*i.val+i.val)=false)
    (hQd:∀ i:Fin 16,Q.testBit (16*i.val+i.val)=false)
    (hA:((P&&&rectWord S S)|||diagWord S)&&&routeWord (Q|||diagWord T) rs=
      ((P&&&rectWord S S)|||diagWord S))
    (ht:T=2^m-1)
    (he:allNat m (fun i=>S.testBit (embed[i]!%n))=true) :
    benesRefCheck n m P Q S embed rs=true := by
  have hincl (i j:Fin 16) (hh:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+j.val)=true) :
      (Q|||diagWord T).testBit (16*routeMap rs i.val+routeMap rs j.val)=true := by
    have hx:=(and_eq_left_iff_bits _ _).mp hA _ hh
    have hbit:=routeWord_bit (Q|||diagWord T) rs hrs i j
    exact hbit ▸ hx
  have hmap (i:Fin 16) (hi:S.testBit i.val=true) : routeMap rs i.val<m := by
    have hd:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+i.val)=true := by
      simp [Nat.testBit_or,diagWord_bit,hi]
    have hh:=hincl i i hd
    let j:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    change (Q|||diagWord T).testBit (16*j.val+j.val)=true at hh
    simp only [Nat.testBit_or,hQd j,diagWord_bit,decide_true,Bool.and_true,Bool.false_or] at hh
    change T.testBit j.val=true at hh
    rw [ht,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hh
    exact hh
  have hinc:(P&&&rectWord S S)&&&routeWord Q rs=P&&&rectWord S S := by
    rw [and_eq_left_iff_bits]
    intro t hh
    have ht':t<256:=by
      by_contra hbad
      have hz:(P&&&rectWord S S).testBit t=false:=
        Nat.testBit_lt_two_pow ((Nat.and_lt_two_pow _ (rectWord_bound S S)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hz] at hh
    let i:Fin 16:=⟨t/16,by omega⟩
    let j:Fin 16:=⟨t%16,by omega⟩
    have heq:16*i.val+j.val=t:=by
      dsimp [i,j]
      omega
    rw [←heq] at hh ⊢
    have hne:i≠j:=by
      intro heq
      rw [←heq] at hh
      simp only [Nat.testBit_and,hPd i,Bool.false_and,Bool.false_eq_true] at hh
    have hx:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+j.val)=true:=by
      simp [Nat.testBit_or,hh]
    have hv':=hincl i j hx
    let a:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    let d:Fin 16:=⟨routeMap rs j.val,routeMap_bound rs hrs j⟩
    have hne':a≠d:=fun he=>hne (routeMap_inj rs hrs i j (congrArg Fin.val he))
    change (Q|||diagWord T).testBit (16*a.val+d.val)=true at hv'
    simp only [Nat.testBit_or,diagWord_bit,hne',decide_false,Bool.and_false,Bool.or_false] at hv'
    have hb:=routeWord_bit Q rs hrs i j
    change (routeWord Q rs).testBit (16*i.val+j.val)=Q.testBit (16*routeMap rs i.val+routeMap rs j.val) at hb
    rw [hb]
    exact hv'
  simp only [benesRefCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,allNat_iff]
  refine ⟨⟨hrs,?_⟩,hinc⟩
  intro i
  let j:Fin 16:=⟨embed[i.val]!%n,(Nat.mod_lt _ hn).trans_le h16⟩
  have hj:=allNat_iff.mp he i
  exact ⟨hj,hmap j hj⟩

#print axioms localDiagonalRefCheck
end SelectionProjection.Certificate.WideGeneral

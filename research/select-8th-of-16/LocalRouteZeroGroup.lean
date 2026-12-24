import RouteCut
import LocalDiagonalRef
import PlaneBatchGroup
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

/-- The routing map itself is certified by the diagonal inclusion, so
the retained bijection does not need a separate geometry witness. -/
theorem localDiagonalFacts {P Q S T m:ℕ} {rs:Route}
    (hrs:∀ r∈rs,stageValid r.2 r.1)
    (hPd:∀ i:Fin 16,P.testBit (16*i.val+i.val)=false)
    (hQd:∀ i:Fin 16,Q.testBit (16*i.val+i.val)=false)
    (hA:((P&&&rectWord S S)|||diagWord S)&&&routeWord (Q|||diagWord T) rs=
      ((P&&&rectWord S S)|||diagWord S))
    (ht:T=2^m-1):
    (∀ i:Fin 16,S.testBit i.val=true → routeMap rs i.val<m) ∧
    ((P&&&rectWord S S)&&&routeWord Q rs=P&&&rectWord S S) := by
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

  exact ⟨hmap,hinc⟩

/-- The only local proof dependencies are hard target, mask counts and
bulk-certified relation/coverage checks. Geometry follows from routing. -/
theorem localRouteZeroGroup {n m P Q S T E C d u k b:ℕ} {rs:Route}
    (h16:n≤16) (hrs:∀ r∈rs,stageValid r.2 r.1)
    (hdisj:Disjoint (maskSet n d) (maskSet n u))
    (hcard:(maskSet n d).card+m+(maskSet n u).card=n)
    (hS:∀ i:Fin n,S.testBit i.val=true ↔ i∉maskSet n d ∧ i∉maskSet n u)
    (hTopo:∀ x y,rel (wordMatrix n P) x y→x<y)
    (hIdeal:∀ x y,rel (wordMatrix n P) x y→y∈maskSet n d→x∈maskSet n d)
    (hFilter:∀ x y,rel (wordMatrix n P) x y→x∈maskSet n u→y∈maskSet n u)
    (hk:(maskSet n d).card≤k) (hkm:k<(maskSet n d).card+m)
    (hPd:∀ i:Fin 16,P.testBit (16*i.val+i.val)=false)
    (hQd:∀ i:Fin 16,Q.testBit (16*i.val+i.val)=false)
    (hA:((P&&&rectWord S S)|||diagWord S)&&&routeWord (Q|||diagWord T) rs=
      ((P&&&rectWord S S)|||diagWord S))
    (ht:T=2^m-1)
    (hE:E&&&rectWord S S=0)
    (hC:C&&&((routeWord (Q|||diagWord T) rs&&&rectWord S S)|||E)=C)
    (hw:Hard (wordMatrix m Q) (k-(maskSet n d).card) (b-1))
    {i j:Fin n} (hne:i≠j) (hc:C.testBit (16*i.val+j.val)=true):
    ∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  obtain ⟨hmap,hinc⟩:=localDiagonalFacts hrs hPd hQd hA ht
  let f:Fin n→ℕ:=fun x=>routeMap rs x.val
  have hf:∀ x,x∉maskSet n d→x∉maskSet n u→f x<m:=by
    intro x hd hu
    exact hmap ⟨x.val,x.isLt.trans_le h16⟩ ((hS x).mpr ⟨hd,hu⟩)
  have hi:∀ x y,f x=f y→x=y:=by
    intro x y h
    have he:=routeMap_inj rs hrs ⟨x.val,x.isLt.trans_le h16⟩ ⟨y.val,y.isLt.trans_le h16⟩ h
    exact Fin.ext (congrArg (fun z:Fin 16=>z.val) he)
  refine routeZeroRefute hdisj hcard hf hi hTopo hIdeal hFilter hk hkm ?_ hw hne ?_
  · intro x y hxd hxu hyd hyu hp
    let x':Fin 16:=⟨x.val,x.isLt.trans_le h16⟩
    let y':Fin 16:=⟨y.val,y.isLt.trans_le h16⟩
    have hbit:(P&&&rectWord S S).testBit (16*x.val+y.val)=true:=by
      rw [Nat.testBit_and]
      change (P.testBit (16*x'.val+y'.val) && (rectWord S S).testBit (16*x'.val+y'.val))=true
      rw [rectWord_bit]
      simp only [Bool.and_eq_true]; exact ⟨hp,(hS x).mpr ⟨hxd,hxu⟩,(hS y).mpr ⟨hyd,hyu⟩⟩
    have h:= (and_eq_left_iff_bits _ _).mp hinc _ hbit
    have hh:=routeWord_bit Q rs hrs x' y'
    change (routeWord Q rs).testBit (16*x.val+y.val)=Q.testBit (16*f x+f y) at hh
    rw [hh] at h
    exact h
  · by_cases hid:i∈maskSet n d
    · exact Or.inl hid
    by_cases hiu:i∈maskSet n u
    · exact Or.inr (Or.inl hiu)
    by_cases hjd:j∈maskSet n d
    · exact Or.inr (Or.inr (Or.inl hjd))
    by_cases hju:j∈maskSet n u
    · exact Or.inr (Or.inr (Or.inr (Or.inl hju)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hid,hiu,hjd,hju,?_⟩)))
      let i':Fin 16:=⟨i.val,i.isLt.trans_le h16⟩
      let j':Fin 16:=⟨j.val,j.isLt.trans_le h16⟩
      have hne':i'≠j':=fun h=>hne (Fin.ext (congrArg (fun z:Fin 16=>z.val) h))
      have hcov:=localDiagonalCoverage hrs hC i' j' hne' hc
      have hSi: S.testBit i.val=true:=(hS i).mpr ⟨hid,hiu⟩
      have hSj: S.testBit j.val=true:=(hS j).mpr ⟨hjd,hju⟩
      have hEb:E.testBit (16*i.val+j.val)=false:=by
        cases hh:E.testBit (16*i.val+j.val)
        · rfl
        · have hz:=(and_eq_zero_iff_bits _ _).mp hE _ hh
          change (rectWord S S).testBit (16*i'.val+j'.val)=false at hz
          rw [rectWord_bit] at hz
          simp [i',j',hSi,hSj] at hz
      rw [wordGroupMask_bit] at hcov
      change ((((routeWord Q rs).testBit (16*i.val+j.val) ||
        (transposeWord16 (routeWord Q rs)).testBit (16*i.val+j.val)) &&
        (S.testBit i.val&&S.testBit j.val)) || E.testBit (16*i.val+j.val))=true at hcov
      simp only [hSi,hSj,hEb,Bool.and_true,Bool.or_false,Bool.or_eq_true] at hcov
      rcases hcov with h|h
      · left
        have hh:=routeWord_bit Q rs hrs i' j'
        change (routeWord Q rs).testBit (16*i.val+j.val)=Q.testBit (16*f i+f j) at hh
        rw [hh] at h
        exact h
      · right
        have hh:=transposeWord16_bit (routeWord Q rs) i' j'
        change (transposeWord16 (routeWord Q rs)).testBit (16*i.val+j.val)=
          (routeWord Q rs).testBit (16*j.val+i.val) at hh
        rw [hh] at h
        have hh':=routeWord_bit Q rs hrs j' i'
        change (routeWord Q rs).testBit (16*j.val+i.val)=Q.testBit (16*f j+f i) at hh'
        rw [hh'] at h
        exact h

#print axioms localRouteZeroGroup
end SelectionProjection.Certificate.WideGeneral

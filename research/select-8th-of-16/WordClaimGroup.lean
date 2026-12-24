import Transpose16
import WideSetRef
import WordUnionCoverage
namespace SelectionProjection.Certificate
open Finset

structure WordClaim where
  n : ℕ
  k : ℕ
  b : ℕ
  word : ℕ

def WordClaim.Sound (q : WordClaim) : Prop :=
  Hard (wordMatrix q.n q.word) q.k q.b

def WordClaim.oriented (q : WordClaim) (rev : Bool) : ℕ :=
  if rev then transposeWord16 q.word else q.word

theorem wordClaim_orientedHard {q : WordClaim} {rev : Bool} {j b : ℕ}
    (hq : q.Sound) (h16 : q.n≤16) (hj:j<q.n)
    (hk : q.k=(if rev then q.n-1-j else j)) (hb:b≤q.b) :
    Hard (wordMatrix q.n (q.oriented rev)) j b := by
  unfold WordClaim.Sound at hq
  cases rev
  · simp [WordClaim.oriented] at hk ⊢
    rw [←hk]
    exact budget_weaken hb hq
  · simp only [WordClaim.oriented,if_true,transposeWord_eq_dual h16]
    apply dual_sound hj
    have he:q.k=q.n-1-j := by simpa using hk
    rw [←he]
    change Hard (wordMatrix q.n q.word) q.k b
    exact budget_weaken hb hq

/-- A checked group mask is linked to an actual earlier hard claim.
The externally generated wide reference certificate is only a Boolean
premise; WideSetRef proves it by kernel checked packed operations. -/
theorem wordClaim_groupMask_sound {n : ℕ} {P S extra : ℕ}
    {C : PackedCut} {q : WordClaim} {rs : Route} {rev : Bool} {k b c : ℕ}
    (hn:0<n) (h16:n≤16) (hm:0<C.m) (hqN:q.n=C.m) (hm16:C.m≤16)
    (hq:q.Sound)
    (hcut : projectionCheck (wordMatrix n P) (C.unpack hn) k b c=true)
    (hj:k-(maskSet n C.d).card<C.m)
    (hk:q.k=(if rev then C.m-1-(k-(maskSet n C.d).card) else k-(maskSet n C.d).card))
    (hb:b-c-1≤q.b)
    (href:benesRefCheck n C.m P (q.oriented rev) S C.embed rs=true)
    (hs : ∀ i : Fin n,S.testBit i.val=true  →  ∃ j,(C.unpack hn).keep i=some j)
    (hx : ∀ i j : Fin n,extra.testBit (16*i.val+j.val)=true  → 
      (C.unpack hn).extraGuardB (wordMatrix n P) i j=true)
    {i j : Fin n} (hne:i≠j)
    (hc : (wordGroupMask (routeWord (q.oriented rev) rs)
      (transposeWord16 (routeWord (q.oriented rev) rs)) S extra).testBit (16*i.val+j.val)=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  let K:=C.unpack hn
  obtain ⟨hv,_,_,_,_,_,_,_,_⟩ := of_decide_eq_true hcut
  have hhard : Hard (wordMatrix C.m (q.oriented rev)) (k-(maskSet n C.d).card) (b-c-1) := by
    have hh:=wordClaim_orientedHard (q:=q) (rev:=rev)
      (j:=k-(maskSet n C.d).card) (b:=b-c-1) hq (by simpa [hqN] using hm16)
      (by simpa [hqN] using hj) (by simpa [hqN] using hk) hb
    rw [←hqN]
    exact hh
  let f : Fin C.m → Fin C.m :=
    fun i=>⟨routeMap rs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩
  let Q : Matrix C.m := fun i j=>wordMatrix C.m (q.oriented rev) (f i) (f j)
  have hcheck:=benesRefCheck_valid hn hm h16 hv href
  obtain ⟨hQ,hE⟩:=grouped_pullback hcheck hhard
  have hr:=href
  simp only [benesRefCheck,Bool.and_eq_true,List.all_eq_true,allNat_iff,decide_eq_true_eq] at hr
  obtain ⟨⟨horder,hmap⟩,_⟩:=hr
  apply wordGroupMask_sound (Q:=Q) h16 hcut hE hQ hs _ hx hne hc
  intro u v a d hu hd
  have hZu : K.embed a=u := hv.2.2.2.1 u a hu
  have hZv : K.embed d=v := hv.2.2.2.1 v d hd
  have hAu : routeMap rs u.val=(f a).val := by
    change routeMap rs u.val=routeMap rs (C.embed[a.val]!%n)%C.m
    have he : u.val=C.embed[a.val]!%n := (congrArg Fin.val hZu).symm
    rw [he,Nat.mod_eq_of_lt (hmap a).2]
  have hAv : routeMap rs v.val=(f d).val := by
    change routeMap rs v.val=routeMap rs (C.embed[d.val]!%n)%C.m
    have he : v.val=C.embed[d.val]!%n := (congrArg Fin.val hZv).symm
    rw [he,Nat.mod_eq_of_lt (hmap d).2]
  let u16 : Fin 16:=⟨u.val,u.isLt.trans_le h16⟩
  let v16 : Fin 16:=⟨v.val,v.isLt.trans_le h16⟩
  constructor
  · have hh:=routeWord_bit (q.oriented rev) rs horder u16 v16
    change (routeWord (q.oriented rev) rs).testBit (16*u.val+v.val) =
      (q.oriented rev).testBit (16*routeMap rs u.val+routeMap rs v.val) at hh
    rw [hAu,hAv] at hh
    exact hh
  · have hh:=transposeWord16_bit (routeWord (q.oriented rev) rs) u16 v16
    change (transposeWord16 (routeWord (q.oriented rev) rs)).testBit (16*u.val+v.val) =
      (routeWord (q.oriented rev) rs).testBit (16*v.val+u.val) at hh
    have hh' := routeWord_bit (q.oriented rev) rs horder v16 u16
    change (routeWord (q.oriented rev) rs).testBit (16*v.val+u.val)=
      (q.oriented rev).testBit (16*routeMap rs v.val+routeMap rs u.val) at hh'
    rw [hAv,hAu] at hh'
    exact hh.trans hh'

#print axioms wordClaim_groupMask_sound
end SelectionProjection.Certificate

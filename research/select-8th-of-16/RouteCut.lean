import PlaneAdd
import ZeroChargeExtra
namespace SelectionProjection.Certificate
open Finset

/-- A checked routing permutation already supplies the retained-key
bijection. No independently encoded keep/embed arrays are needed. -/
theorem routeCut_exists {n m d u:ℕ} {g:Fin n→ℕ}
    (hdisj:Disjoint (maskSet n d) (maskSet n u))
    (hcard:(maskSet n d).card+m+(maskSet n u).card=n)
    (hmap:∀ i, i∉maskSet n d → i∉maskSet n u → g i<m)
    (hinj:∀ i j, g i=g j → i=j) :
    ∃ C:CutData n m,C.d=d ∧ C.u=u ∧ C.z=id ∧ C.valid ∧
      (∀ i, i∉maskSet n d → i∉maskSet n u → ∃ j:Fin m,C.keep i=some j ∧ j.val=g i) := by
  classical
  let S:=((maskSet n d)∪(maskSet n u))ᶜ
  have hS (i:Fin n):i∈S↔i∉maskSet n d∧i∉maskSet n u:=by simp [S]
  have hSCard:S.card=m:=by
    have h:=Finset.card_compl ((maskSet n d)∪(maskSet n u))
    rw [Finset.card_union_of_disjoint hdisj,Fintype.card_fin] at h
    change S.card=n-((maskSet n d).card+(maskSet n u).card) at h
    omega
  let f:S→Fin m:=fun i=>⟨g i.val,hmap i.val (hS _ |>.mp i.property).1 (hS _ |>.mp i.property).2⟩
  have hf:Function.Injective f:=by
    intro i j h
    apply Subtype.ext
    apply hinj
    exact congrArg Fin.val h
  let e:S≃Fin m:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [Fintype.card_coe,Fintype.card_fin,hSCard]⟩)
  let C:CutData n m:=⟨d,u,fun i=>if h:i∈S then some (e ⟨i,h⟩) else none,
    fun j=>(e.symm j).val,id⟩
  refine ⟨C,rfl,rfl,rfl,?_,?_⟩
  · refine ⟨hdisj,?_,?_,?_,hcard⟩
    · intro i
      change (if h:i∈S then some (e ⟨i,h⟩) else none)≠none ↔ i∉maskSet n d∧i∉maskSet n u
      by_cases h:i∈S <;> simp [h,←hS]
    · intro j
      change (if h:(e.symm j).val∈S then some (e ⟨(e.symm j).val,h⟩) else none)=some j
      rw [dif_pos (e.symm j).property]
      exact congrArg some (e.apply_symm_apply j)
    · intro i j h
      change (if h:i∈S then some (e ⟨i,h⟩) else none)=some j at h
      split at h
      · rename_i hi
        have hh:=Option.some.inj h
        change (e.symm j).val=i
        rw [←hh,e.symm_apply_apply]
      · contradiction
  · intro i hd hu
    have hi: i∈S:=(hS i).mpr ⟨hd,hu⟩
    refine ⟨e ⟨i,hi⟩,?_,rfl⟩
    change (if h:i∈S then some (e ⟨i,h⟩) else none)=some (e ⟨i,hi⟩)
    rw [dif_pos hi]

/-- Zero-charge branch exclusion without checking a single geometry array.
The map into the hard target supplies the whole cut. -/
theorem routeZeroRefute {n m d u k b:ℕ} {P:Matrix n} {Q:Matrix m}
    {g:Fin n→ℕ} {i j:Fin n}
    (hdisj:Disjoint (maskSet n d) (maskSet n u))
    (hcard:(maskSet n d).card+m+(maskSet n u).card=n)
    (hmap:∀ x,x∉maskSet n d→x∉maskSet n u→g x<m)
    (hinj:∀ x y,g x=g y→x=y)
    (hTopo:∀ x y,rel P x y→x<y)
    (hIdeal:∀ x y,rel P x y→y∈maskSet n d→x∈maskSet n d)
    (hFilter:∀ x y,rel P x y→x∈maskSet n u→y∈maskSet n u)
    (hk:(maskSet n d).card≤k) (hkm:k<(maskSet n d).card+m)
    (hRel:∀ x y (hx:x∉maskSet n d) (hx':x∉maskSet n u)
      (hy:y∉maskSet n d) (hy':y∉maskSet n u),rel P x y→ rel Q ⟨g x,hmap x hx hx'⟩ ⟨g y,hmap y hy hy'⟩)
    (hw:Hard Q (k-(maskSet n d).card) (b-1))
    (hne:i≠j)
    (hcmp:i∈maskSet n d∨i∈maskSet n u∨j∈maskSet n d∨j∈maskSet n u∨
      ∃ (hi:i∉maskSet n d) (hi':i∉maskSet n u) (hj:j∉maskSet n d) (hj':j∉maskSet n u),
      rel Q ⟨g i,hmap i hi hi'⟩ ⟨g j,hmap j hj hj'⟩ ∨
      rel Q ⟨g j,hmap j hj hj'⟩ ⟨g i,hmap i hi hi'⟩):
    ∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨C,hd,hu,hz,hv,hkeep⟩:=routeCut_exists hdisj hcard hmap hinj
  have hcut:BlockProjectionValid P C k b 0:=by
    refine ⟨hv,?_,?_,?_,?_,?_,?_,Nat.zero_le _,Nat.zero_le _⟩
    · rw [hz]; exact Function.injective_id
    · intro x y hxy _; rw [hz];exact hTopo x y hxy
    · simpa only [hd] using hIdeal
    · simpa only [hu] using hFilter
    · simpa only [hd] using hk
    · simpa only [hd] using hkm
  have he:∀ x y,rel (C.induced P) x y→ rel Q x y := by
    intro x y hxy
    let K:=C.toCut hv
    have hx:=K.some_outside (K.ret x)
    have hy:=K.some_outside (K.ret y)
    have hxd:(C.embed x)∉maskSet n d:=by simpa [K,CutData.toCut,hd] using hx.1
    have hxu:(C.embed x)∉maskSet n u:=by simpa [K,CutData.toCut,hu] using hx.2
    have hyd:(C.embed y)∉maskSet n d:=by simpa [K,CutData.toCut,hd] using hy.1
    have hyu:(C.embed y)∉maskSet n u:=by simpa [K,CutData.toCut,hu] using hy.2
    obtain ⟨a,ha,hav⟩:=hkeep (C.embed x) hxd hxu
    obtain ⟨b,hb,hbv⟩:=hkeep (C.embed y) hyd hyu
    have eA:a=x:=Option.some.inj (ha.symm.trans (hv.2.2.1 x))
    have eB:b=y:=Option.some.inj (hb.symm.trans (hv.2.2.1 y))
    have hh:=hRel _ _ hxd hxu hyd hyu hxy
    have hx':(⟨g (C.embed x),hmap _ hxd hxu⟩:Fin m)=x:=Fin.ext (hav.symm.trans (congrArg Fin.val eA))
    have hy':(⟨g (C.embed y),hmap _ hyd hyu⟩:Fin m)=y:=Fin.ext (hbv.symm.trans (congrArg Fin.val eB))
    simpa [hx',hy'] using hh
  have hw':Hard Q (k-(maskSet n C.d).card) (b-0-1):=by simpa [hd] using hw
  have hDel (x:Fin n) (hx:x∈maskSet n d∨x∈maskSet n u):C.keep x=none:=by
    by_contra h
    have hh:=hv.2.1 x |>.mp h
    rw [hd,hu] at hh
    exact hx.elim hh.1 hh.2
  rcases hcmp with hdI|huI|hdJ|huJ|⟨hi,hi',hj,hj',hcomp⟩
  · exact grouped_extra_first_zero hcut hne (Or.inl (hDel i (Or.inl hdI))) he (by simpa [hd] using hw)
  · exact grouped_extra_first_zero hcut hne (Or.inl (hDel i (Or.inr huI))) he (by simpa [hd] using hw)
  · exact grouped_extra_first_zero hcut hne (Or.inr (hDel j (Or.inl hdJ))) he (by simpa [hd] using hw)
  · exact grouped_extra_first_zero hcut hne (Or.inr (hDel j (Or.inr huJ))) he (by simpa [hd] using hw)
  · obtain ⟨a,ha,hav⟩:=hkeep i hi hi'
    obtain ⟨b',hb,hbv⟩:=hkeep j hj hj'
    have hia:(⟨g i,hmap i hi hi'⟩:Fin m)=a:=Fin.ext hav.symm
    have hjb:(⟨g j,hmap j hj hj'⟩:Fin m)=b':=Fin.ext hbv.symm
    rw [hia,hjb] at hcomp
    exact grouped_retained_first_blocks hcut ha hb he hw' hcomp

#print axioms routeCut_exists
#print axioms routeZeroRefute
end SelectionProjection.Certificate

import RouteCut
namespace SelectionProjection.Certificate
open Finset
def naturalFixed {n:ℕ} (d u:ℕ) (i j:Fin n):Bool :=
  if d.testBit i.val then
    if d.testBit j.val then decide (i<j) else true
  else if u.testBit i.val then
    if u.testBit j.val then decide (i<j) else false
  else if d.testBit j.val then false else true

theorem routeChargedNaturalRefute {n m d u k b c:ℕ} {P:Matrix n} {Q:Matrix m}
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
    (hcharge:c≤((maskSet n d).filter (fun x=>∀ y,rel P x y→y∈maskSet n u)).card+
      ((maskSet n u).filter (fun x=>∀ y,rel P y x→y∈maskSet n d)).card)
    (hcb:c≤b)
    (hw:Hard Q (k-(maskSet n d).card) (b-c-1))
    (hne:i≠j)
    (hcmp:(∃ p:Fin n×Fin n,
      p=(if naturalFixed d u i j then (i,j) else (j,i)) ∧
      (p.1∈maskSet n d∨p.2∈maskSet n u) ∧
      ¬(p.1∈((maskSet n d).filter (fun x=>∀ y,rel P x y→y∈maskSet n u)) ∧ p.2∉maskSet n u) ∧
      ¬(p.2∈((maskSet n u).filter (fun x=>∀ y,rel P y x→y∈maskSet n d)) ∧ p.1∉maskSet n d)) ∨
      ∃ (hi:i∉maskSet n d) (hi':i∉maskSet n u) (hj:j∉maskSet n d) (hj':j∉maskSet n u),
      rel Q ⟨g i,hmap i hi hi'⟩ ⟨g j,hmap j hj hj'⟩ ∨
      rel Q ⟨g j,hmap j hj hj'⟩ ⟨g i,hmap i hi hi'⟩):
    ∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨C,hd,hu,hz,hv,hkeep⟩:=routeCut_exists hdisj hcard hmap hinj
  have hx:C.X P=(maskSet n d).filter (fun x=>∀ y,rel P x y→y∈maskSet n u):=by
    ext x
    unfold CutData.X; rw [Finset.mem_filter,Finset.mem_filter]; simp [hd,hu,rel]
  have hy:C.Y P=(maskSet n u).filter (fun x=>∀ y,rel P y x→y∈maskSet n d):=by
    ext x
    unfold CutData.Y; rw [Finset.mem_filter,Finset.mem_filter]; simp [hd,hu,rel]
  have hcut:BlockProjectionValid P C k b c:=by
    refine ⟨hv,?_,?_,?_,?_,?_,?_,?_,hcb⟩
    · rw [hz]; exact Function.injective_id
    · intro x y hxy _; rw [hz];exact hTopo x y hxy
    · simpa only [hd] using hIdeal
    · simpa only [hu] using hFilter
    · simpa only [hd] using hk
    · simpa only [hd] using hkm
    · rw [hx,hy]; exact hcharge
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
  have hw':Hard Q (k-(maskSet n C.d).card) (b-c-1):=by simpa [hd] using hw
  have hDel (x:Fin n) (hx:x∈maskSet n d∨x∈maskSet n u):C.keep x=none:=by
    by_contra h
    have hh:=hv.2.1 x |>.mp h
    rw [hd,hu] at hh
    exact hx.elim hh.1 hh.2
  rcases hcmp with ⟨p,hp,hskip,hnoX,hnoY⟩|⟨hi,hi',hj,hj',hcomp⟩
  · apply blockExtraCheck_sound hcut hne ?_ p ?_ ?_ ?_ ?_ (noSelection_weaken he hw')
    · rcases hskip with h|h
      · have hdel:p.1∈maskSet n d∨p.1∈maskSet n u:=Or.inl h
        rw [hp] at hdel
        split at hdel
        · exact Or.inl (hDel i hdel)
        · exact Or.inr (hDel j hdel)
      · have hdel:p.2∈maskSet n d∨p.2∈maskSet n u:=Or.inr h
        rw [hp] at hdel
        split at hdel
        · exact Or.inr (hDel j hdel)
        · exact Or.inl (hDel i hdel)
    · intro hV
      rw [←C.fixedB_eq hV]
      simpa [CutData.fixedB,naturalFixed,hd,hu,hz] using hp
    · simpa [hd,hu] using hskip
    · simpa only [hx,hu] using hnoX
    · simpa only [hy,hd] using hnoY
  · obtain ⟨a,ha,hav⟩:=hkeep i hi hi'
    obtain ⟨b',hb,hbv⟩:=hkeep j hj hj'
    have hia:(⟨g i,hmap i hi hi'⟩:Fin m)=a:=Fin.ext hav.symm
    have hjb:(⟨g j,hmap j hj hj'⟩:Fin m)=b':=Fin.ext hbv.symm
    rw [hia,hjb] at hcomp
    exact grouped_retained_first_blocks hcut ha hb he hw' hcomp


#print axioms routeChargedNaturalRefute
end SelectionProjection.Certificate

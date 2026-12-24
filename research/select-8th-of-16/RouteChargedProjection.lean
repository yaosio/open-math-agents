import RouteChargedNatural
namespace SelectionProjection.Certificate
open Finset
theorem routeChargedProjection {n m d u k b c:ℕ} {P:Matrix n} {Q:Matrix m}
    {g:Fin n→ℕ}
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
    (hw:Hard Q (k-(maskSet n d).card) (b-c)):
    Hard P k b := by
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
  have hw':Hard (C.induced P) (k-(maskSet n C.d).card) (b-c):=by
    exact noSelection_weaken he (by simpa only [hd,Hard] using hw)
  obtain ⟨hV,hzI,hzP,hD,hU,hk',hkm',hcxy,hcb'⟩:=hcut
  let K:=C.toCut hV
  let z:Fin n→ℕ:=fun i=>(C.z i).val
  have hzi:Function.Injective z:=fun a b h=>hzI (Fin.ext h)
  have hzp:∀ i j,rel P i j→(i∈K.D∧j∈K.D)∨(i∈K.U∧j∈K.U)→z i<z j:=hzP
  have hX:C.X P⊆K.D:=Finset.filter_subset _ _
  have hY:C.Y P⊆K.U:=Finset.filter_subset _ _
  have hXL:∀ x∈C.X P,∀ y,rel P x y→y∈K.U:=fun x hx=>(Finset.mem_filter.mp hx).2
  have hYU:∀ x∈C.Y P,∀ y,rel P y x→y∈K.D:=fun x hx=>(Finset.mem_filter.mp hx).2
  let f:Fin m:=⟨0,by omega⟩
  rintro ⟨t,ht⟩
  have hproj:=K.adversarial_projection_blocks (rel P) (rel (C.induced P)) t z hzi hzp
    hD hU (fun _ _ hp=>hp) k b hk' hkm' (C.X P) (C.Y P) hX hY hXL hYU f ht
  apply hw'
  refine ⟨t.project K.keep f (K.fixed z),?_⟩
  intro v hv hp
  obtain ⟨hr,hcost⟩:=hproj v hv hp
  exact ⟨hr,hcost.trans (Nat.sub_le_sub_left hcxy b)⟩

#print axioms routeChargedProjection
end SelectionProjection.Certificate

import QuaternaryExtension
namespace QuaternaryFixed
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension BinaryJoin BinaryGreedy
set_option maxHeartbeats 0
theorem init_fixed {n:Nat} (D:CoreSpec n) (d:State n→Fin 4)
    (hC:∀ x∈D.core,d x=D.d x) (hdepth:∀ x∉D.core,d (F n x)=d x)
    (hglobal:∀ x,Safe x (d x)) : Inv D D.core D.p d := by
  classical
  refine ⟨fun _ h=>h,D.stable,D.cycle,?_,?_,hC,?_,?_⟩
  · intro x h
    by_cases hx:x∈D.core
    · have h2:partner (d) x∉D.core:=h.resolve_left (by simp [hx])
      rcases D.valid x hx with h|h
      · exact h.1
      · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
        rw [h.1] at hp
        have hp':partner D.d x∈D.core:=(D.stable _).1 hp
        exact False.elim (h2 (by rw [partner_same (hC x hx)]; exact hp'))
    · exact D.outside x hx
  · exact hdepth
  · intro x
    by_cases hx:x∈D.core
    · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
      have H:=D.valid x hx
      unfold Valid at *
      rw [hC _ hp,hC _ hx,partner_same (hC x hx)]
      exact H
    · have hF:F n x∉D.core:=fun h=>hx ((D.stable x).1 h)
      exact Or.inl ⟨D.outside x hx,by rw [D.outside x hx];exact hdepth x hx⟩

  · intro x hx;exact hglobal x

theorem extend_fixed {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv D S p d) (a:State n) (ha:a∈S) (hb:partner d a∉S)
    (hmatch:d (partner d a)=head a+1)
    (hglobal:∀ x,Safe x (d x)) :
    ∃ U q, S ⊂ U ∧ Inv D U q d := by
  classical
  let b:=partner d a
  let T:=orbit (F n) b
  let U:=S∪T
  let q:=p*swap a b
  let e:State n→Fin 4:=d
  have hbT:b∈T:=orbit_mem _ _
  have dis:Disjoint S T:=orbit_disjoint I.stable hb
  have aT:a∉T:=fun h=>Finset.disjoint_left.mp dis ha h
  have stableT:∀ x,F n x∈T ↔ x∈T:=fun x=>by simp only [T,mem_orbit,sameCycle_apply_right]
  have pT:∀ x∈T,p x=F n x:=fun x hx=>I.untouched x (Or.inl (fun h=>Finset.disjoint_left.mp dis h hx))
  have pA:p a=F n a:=I.untouched a (Or.inr hb)
  have pB:p b=F n b:=pT b hbT
  have qA:q a=F n b:=by simp [q,mul_apply,pB]
  have qB:q b=F n a:=by simp [q,mul_apply,pA]
  have qOther:∀ x,x≠a → x≠b → q x=p x:=by intro x h1 h2; simp [q,mul_apply,swap_apply_of_ne_of_ne h1 h2]
  have eT:∀ x∈T,e x=head a+1:=by
    intro x h
    have hbC:b∉D.core:=fun h=>hb (I.contains h)
    exact (same_depth I hbC ((mem_orbit _ _ _).1 h)).symm.trans hmatch
  have eN:∀ x∉T,e x=d x:=fun x h=>rfl
  have faT:F n a∉T:=fun h=>aT ((stableT a).1 h)
  have pEA:partner e a=b:=partner_same (eN _ aT)
  have pEB:partner e b=a:=partner_reverse d a b rfl e (eT _ hbT)
  have coreT:∀ x∈D.core,x∉T:=fun x hx hT=>Finset.disjoint_left.mp dis (I.contains hx) hT
  refine ⟨U,q,?_,show Inv D U q e from ?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨fun x hx=>Finset.mem_union_left T (I.contains hx),?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · exact BinaryJoin.join I.cycle (agrees_cycle (orbit_cycle (F n) b) pT) dis ha hbT
  · intro x hx
    by_cases hxa:x=a
    · subst x
      rcases hx with hx|hx
      · exact False.elim (hx (Finset.mem_union_left T ha))
      · rw [pEA] at hx
        exact False.elim (hx (Finset.mem_union_right S hbT))
    · by_cases hxb:x=b
      · subst x
        rcases hx with hx|hx
        · exact False.elim (hx (Finset.mem_union_right S hbT))
        · rw [pEB] at hx
          exact False.elim (hx (Finset.mem_union_left T ha))
      · rw [qOther x hxa hxb]
        by_cases hs:x∉S
        · exact I.untouched x (Or.inl hs)
        · have hxS:x∈S:=by simpa using hs
          have hxT:x∉T:=fun h=>Finset.disjoint_left.mp dis hxS h
          have hP:partner e x=partner d x:=partner_same (eN _ hxT)
          rcases hx with hx|hx
          · exact False.elim (hx (Finset.mem_union_left T hxS))
          · rw [hP] at hx
            exact I.untouched x (Or.inr (fun h=>hx (Finset.mem_union_left T h)))
  · intro x hx
    by_cases h:x∈T
    · rw [eT _ ((stableT x).2 h),eT _ h]
    · rw [eN _ (fun h' => h ((stableT x).1 h')),eN _ h,I.depths x hx]
  · intro x hx
    rw [eN _ (coreT x hx),I.rootdepth x hx]
  · intro x
    by_cases hxa:x=a
    · subst x
      exact Or.inr ⟨by rw [qA,pEA],by rw [qA,eT _ ((stableT b).2 hbT)]⟩
    · by_cases hxb:x=b
      · subst x
        refine Or.inr ⟨by rw [qB,pEB],?_⟩
        rw [qB,eN _ faT]
        have H: d (F n a)=d a := by
          rcases I.valid a with h|h
          · have J:=h.2; rwa [pA] at J
          · have E : a=b := (F n).injective (pA.symm.trans h.1)
            exact False.elim (hb (by change b∈S; rw [←E]; exact ha))
        rw [H]
        exact (partner_head d a).symm
      · by_cases hx:x∈T
        · exact Or.inl ⟨by rw [qOther x hxa hxb,pT x hx],by rw [qOther x hxa hxb,pT x hx,eT _ ((stableT x).2 hx),eT _ hx]⟩
        · have hpx:p x∉T:=by
            intro h
            by_cases hs:x∈S
            · exact Finset.disjoint_left.mp dis (I.cycle.1.mapsTo hs) h
            · rw [I.untouched x (Or.inl hs)] at h
              exact hx ((stableT x).1 h)
          unfold Valid
          rw [qOther x hxa hxb,eN _ hpx,eN _ hx,partner_same (eN _ hx)]
          exact I.valid x

  · intro x _;exact hglobal x


inductive Reach {n:Nat} (D:CoreSpec n) (d:State n→Fin 4) : State n→Prop where
  | core (x) : x∈D.core → Reach D d x
  | orbit {x y} : Reach D d x → (F n).SameCycle x y → Reach D d y
  | attach {a} : Reach D d a → d (partner d a)=head a+1 → Reach D d (partner d a)

theorem fixed_maximal {n:Nat} (D:CoreSpec n) (d:State n→Fin 4)
    (hC:∀ x∈D.core,d x=D.d x) (hdepth:∀ x∉D.core,d (F n x)=d x)
    (hglobal:∀ x,Safe x (d x)) :
    ∃ S p,Inv D S p d ∧ ∀ x,Reach D d x → x∈S := by
  classical
  let C:Finset (Finset (State n)):=Finset.univ.filter (fun S=>∃ p,Inv D S p d)
  have hC':C.Nonempty:=⟨D.core,by simp [C];exact ⟨D.p,init_fixed D d hC hdepth hglobal⟩⟩
  obtain ⟨S,hs,hmax⟩:=Finset.exists_max_image C Finset.card hC'
  have H:∃ p,Inv D S p d:=by simpa [C] using hs
  obtain ⟨p,I⟩:=H
  refine ⟨S,p,I,?_⟩
  intro x hx
  induction hx with
  | core x h=>exact I.contains h
  | orbit h hx ih=>exact (same_mem I.stable hx).1 ih
  | attach h hm ih=>
    by_contra hb
    obtain ⟨U,q,hs,IU⟩:=extend_fixed I _ ih hb hm hglobal
    have hUC:U∈C:=by simp [C];exact ⟨q,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hs))

theorem finish_from_fixed {n:Nat} (D:CoreSpec n) (d:State n→Fin 4)
    (hC:∀ x∈D.core,d x=D.d x) (hdepth:∀ x∉D.core,d (F n x)=d x)
    (hglobal:∀ x,Safe x (d x))
    (nonfree:∀ x,¬Free x→Reach D d x)
    (connected_regular:∀ S:Finset (State n),(∀ x,Reach D d x→x∈S)→
      (∀ x,F n x∈S ↔ x∈S)→(∀ x∈S,x∉D.core→∀ e,changeHead x e∈S)→S=Finset.univ) :
    ∃ (p:Perm (State n)) (d:State n→Fin 4),QuaternaryFinal.Inv p d := by
  obtain ⟨S,p,I,hReach⟩:=fixed_maximal D d hC hdepth hglobal
  apply finish_from_seed I
  · intro x hx
    by_contra H
    exact hx (hReach x (nonfree x H))
  · intro U hU hstable hclosed
    exact connected_regular U (fun x hx=>hU (hReach x hx)) hstable hclosed

end QuaternaryFixed
#print axioms QuaternaryFixed.finish_from_fixed

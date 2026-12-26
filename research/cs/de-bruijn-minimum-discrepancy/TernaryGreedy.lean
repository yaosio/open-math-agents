import TernaryRegister
import BinaryGreedy

namespace TernaryGreedy
open Equiv Equiv.Perm BinaryJoin BinaryGreedy TernaryRegister

noncomputable def partner {n:Nat} (d:State n→Fin 3) (x:State n) : State n :=
  changeHead x (d x-(head x+1))

def Valid {n:Nat} (p:Perm (State n)) (d:State n→Fin 3) (x:State n) : Prop :=
  (p x=F n x ∧ d (p x)=d x) ∨
  (p x=F n (partner d x) ∧ d (p x)=head x+1)

theorem partner_head {n:Nat} (d:State n→Fin 3) (x:State n) :
    head (partner d x)+1=d x := by
  unfold partner
  rw [head_change]
  abel

theorem partner_reverse {n:Nat} (d:State n→Fin 3) (a b:State n) (hb:b=partner d a)
    (e:State n→Fin 3) (he:e b=head a+1) : partner e b=a := by
  unfold partner
  rw [he]
  have H:=partner_head d a
  rw [hb,H]
  unfold partner
  rw [change_twice]
  have E : (d a-(head a+1) + (head a+1-d a))=0 := by abel
  rw [E,change_zero]

structure CoreSpec (n:Nat) where
  core : Finset (State n)
  p : Perm (State n)
  d : State n→Fin 3
  root_mem : root n∈core
  stable : ∀ x,F n x∈core ↔ x∈core
  cycle : p.IsCycleOn (↑core:Set (State n))
  outside : ∀ x∉core,p x=F n x
  valid : ∀ x∈core,Valid p d x
  pure_mem : ∀ a,(fun _=>a)∈core
  pure_ne : ∀ a,d (fun _=>a)≠a
  -- A boundary covering lemma proved from the 15-switch template.
  boundary : ∀ S:Finset (State n), core⊆S → (∀ x,F n x∈S ↔ x∈S) →
    (∀ x∈core,p x=F n x → partner d x∈S) →
    (∀ x∈S,x∉core → ∀ b:Fin 3,changeHead x b∈S) →
    ∀ x∈core,∀ b:Fin 3,changeHead x b∈S

structure Inv {n:Nat} (D:CoreSpec n) (S:Finset (State n)) (p:Perm (State n))
    (d:State n→Fin 3) : Prop where
  contains : D.core⊆S
  stable : ∀ x,F n x∈S ↔ x∈S
  cycle : p.IsCycleOn (↑S:Set (State n))
  untouched : ∀ x,x∉S ∨ partner d x∉S → p x=F n x
  depths : ∀ x∉D.core,d (F n x)=d x
  rootdepth : ∀ x∈D.core,d x=D.d x
  valid : ∀ x,Valid p d x

noncomputable def initDepth {n:Nat} (D:CoreSpec n) (x:State n) : Fin 3 :=
  if x∈D.core then D.d x else 0

theorem partner_same {n:Nat} {d e:State n→Fin 3} {x:State n} (h:d x=e x) :
    partner d x=partner e x := by simp [partner,h]

theorem init {n:Nat} (D:CoreSpec n) : Inv D D.core D.p (initDepth D) := by
  classical
  have hC : ∀ x∈D.core,initDepth D x=D.d x:=fun x hx=>if_pos hx
  refine ⟨fun _ h=>h,D.stable,D.cycle,?_,?_,hC,?_⟩
  · intro x h
    by_cases hx:x∈D.core
    · have h2:partner (initDepth D) x∉D.core:=h.resolve_left (by simp [hx])
      rcases D.valid x hx with h|h
      · exact h.1
      · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
        rw [h.1] at hp
        have hp':partner D.d x∈D.core:=(D.stable _).1 hp
        exact False.elim (h2 (by rw [partner_same (hC x hx)]; exact hp'))
    · exact D.outside x hx
  · intro x hx
    have hF:F n x∉D.core:=fun h=>hx ((D.stable x).1 h)
    simp only [initDepth,if_neg hx,if_neg hF]
  · intro x
    by_cases hx:x∈D.core
    · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
      have H:=D.valid x hx
      unfold Valid at *
      rw [hC _ hp,hC _ hx,partner_same (hC x hx)]
      exact H
    · have hF:F n x∉D.core:=fun h=>hx ((D.stable x).1 h)
      exact Or.inl ⟨D.outside x hx,by rw [D.outside x hx]; simp only [initDepth,if_neg hx,if_neg hF]⟩

theorem same_mem {n:Nat} {S:Finset (State n)} (hs:∀ x,F n x∈S ↔ x∈S)
    {x y:State n} (h:(F n).SameCycle x y) : x∈S ↔ y∈S := by
  constructor
  · intro hx
    exact cycle_reach (orbit_cycle (F n) x) (fun z=>z∈S) (fun z _ hz=>(hs z).2 hz)
      x (orbit_mem _ _) y ((mem_orbit _ _ _).2 h) hx
  · intro hy
    exact cycle_reach (orbit_cycle (F n) y) (fun z=>z∈S) (fun z _ hz=>(hs z).2 hz)
      y (orbit_mem _ _) x ((mem_orbit _ _ _).2 h.symm) hy

theorem same_depth {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n→Fin 3}
    (I:Inv D S p d) {x y:State n} (hx:x∉D.core) (h:(F n).SameCycle x y) : d x=d y := by
  exact cycle_reach (orbit_cycle (F n) x) (fun z=>d x=d z) (fun z hz hz' => by
    have H:z∉D.core:=fun H=>hx ((same_mem D.stable ((mem_orbit _ _ _).1 hz)).2 H)
    rw [I.depths z H]; exact hz')
    x (orbit_mem _ _) y ((mem_orbit _ _ _).2 h) rfl

theorem crossing {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n→Fin 3}
    (I:Inv D S p d) (hS:S≠Finset.univ) : ∃ a, a∈S ∧ partner d a∉S := by
  classical
  by_contra! H
  have rootClosed : ∀ x∈D.core,D.p x=F n x → partner D.d x∈S := by
    intro x hx _
    rw [←partner_same (I.rootdepth x hx)]
    exact H x (I.contains hx)
  have regular : ∀ x∈S,x∉D.core → ∀ e:Fin 3,changeHead x e∈S := by
    intro x hx hxC e
    let v:=changeHead x e
    let t:=d x-(head v+1)
    let x':=translate x t
    let v':=translate v t
    have hx':x'∈S:=(same_mem I.stable (translate_cycle x t)).1 hx
    have Hd:d x'=d x:=(same_depth I hxC (translate_cycle x t)).symm
    have Hhead:head v'+1=d x:=by
      change (v 0+t)+1=d x
      change (head v+(d x-(head v+1)))+1=d x
      abel
    have E:v'=partner d x':=by
      unfold partner
      rw [Hd]
      have J:changeHead x' e=v':=translate_comm x t e
      have He:head v'=head x'+e:=by rw [←J,head_change]
      rw [←Hhead,He]
      have C:head x'+e+1-(head x'+1)=e:=by abel
      rw [C,J]
    have Hv:v'∈S:=by rw [E]; exact H x' hx'
    exact (same_mem I.stable (translate_cycle v t)).2 Hv
  have rootAll:=D.boundary S I.contains I.stable rootClosed regular
  exact hS (connected n S (I.contains D.root_mem) I.stable (fun x hx e=>by
    by_cases h:x∈D.core
    · exact rootAll x h e
    · exact regular x hx h e))

theorem extend {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n→Fin 3}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ U q e, S ⊂ U ∧ Inv D U q e := by
  classical
  obtain ⟨a,ha,hb⟩:=crossing I hS
  let b:=partner d a
  let T:=orbit (F n) b
  let U:=S∪T
  let q:=p*swap a b
  let e:State n→Fin 3:=fun x=>if x∈T then head a+1 else d x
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
  have eT:∀ x∈T,e x=head a+1:=fun x h=>if_pos h
  have eN:∀ x∉T,e x=d x:=fun x h=>if_neg h
  have faT:F n a∉T:=fun h=>aT ((stableT a).1 h)
  have pEA:partner e a=b:=partner_same (eN _ aT)
  have pEB:partner e b=a:=partner_reverse d a b rfl e (eT _ hbT)
  have coreT:∀ x∈D.core,x∉T:=fun x hx hT=>Finset.disjoint_left.mp dis (I.contains hx) hT
  refine ⟨U,q,e,?_,?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨fun x hx=>Finset.mem_union_left T (I.contains hx),?_,?_,?_,?_,?_,?_⟩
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

theorem all {n:Nat} (D:CoreSpec n) : ∃ p d, Inv D Finset.univ p d := by
  classical
  let C:Finset (Finset (State n)):=Finset.univ.filter (fun S=>∃ p d,Inv D S p d)
  have hC:C.Nonempty:=⟨D.core,by simp [C];exact ⟨D.p,initDepth D,init D⟩⟩
  obtain ⟨S,hs,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H:∃ p d,Inv D S p d := by simpa [C] using hs
  obtain ⟨p,d,I⟩:=H
  by_cases he:S=Finset.univ
  · exact ⟨p,d,he ▸ I⟩
  · obtain ⟨U,q,e,hsub,IU⟩:=extend I he
    have hUC:U∈C:=by simp [C];exact ⟨q,e,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))

end TernaryGreedy
#print axioms TernaryGreedy.all
#print axioms TernaryGreedy.crossing

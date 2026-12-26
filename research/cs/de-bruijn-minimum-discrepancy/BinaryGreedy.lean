import BinaryJoin

namespace BinaryGreedy
open Equiv Equiv.Perm BinaryJoin
variable {A:Type} [Fintype A] [DecidableEq A]

noncomputable def orbit (F:Perm A) (a:A) : Finset A := by
  classical
  exact Finset.univ.filter (fun x=>F.SameCycle a x)

theorem mem_orbit (F:Perm A) (a x:A) : x∈orbit F a ↔ F.SameCycle a x := by
  classical
  simp [orbit]

theorem orbit_mem (F:Perm A) (a:A) : a∈orbit F a := (mem_orbit F a a).2 SameCycle.rfl

theorem orbit_cycle (F:Perm A) (a:A) : F.IsCycleOn (↑(orbit F a):Set A) := by
  refine ⟨F.bijOn (fun x=>?_ ),?_⟩
  · change F x∈orbit F a ↔ x∈orbit F a
    simp [mem_orbit,sameCycle_apply_right]
  · intro x hx y hy
    exact ((mem_orbit F a x).1 hx).symm.trans ((mem_orbit F a y).1 hy)

theorem orbit_disjoint {F:Perm A} {S:Finset A} (hs:∀ x,F x∈S ↔ x∈S)
    {a:A} (ha:a∉S) : Disjoint S (orbit F a) := by
  apply Finset.disjoint_left.mpr
  intro x hx hO
  have H:=cycle_reach (orbit_cycle F a) (fun z=>z∈S)
    (fun z _ hz=>(hs z).2 hz) x hO a (orbit_mem F a) hx
  exact ha H

theorem agrees_cycle {p F:Perm A} {S:Finset A}
    (h:F.IsCycleOn (↑S:Set A)) (he:∀ x∈S,p x=F x) : p.IsCycleOn (↑S:Set A) := by
  have H : Set.BijOn p (↑S:Set A) (↑S:Set A) := h.1.congr (fun x hx=> (he x hx).symm)
  apply reach_cycle (Or.inr H)
  intro P st x hx y hy px
  exact cycle_reach h P (fun z hz hzP=>by rw [←he z hz]; exact st z hz hzP) x hx y hy px

structure Data (A:Type) [Fintype A] [DecidableEq A] where
  F : Perm A
  T : Perm A
  C : A→A
  root : A
  h : A→Bool
  w : A→Int
  n : Nat
  Tinvolution : ∀ a,T (T a)=a
  Tne : ∀ a,T a≠a
  Ccycle : ∀ a,F.SameCycle a (C a)
  Ccomm : ∀ a,T (C a)=C (T a)
  Cbit : ∀ a,h (C a)=!(h a)
  Tbit : ∀ a,h (T a)=!(h a)
  inc : ∀ a, w (F a)=w a+(if h a then -1 else 1)
  flat : ∀ a, w (F (T a))=w a
  weight_bound : ∀ a,0≤w a ∧ w a≤n
  top_root : ∀ a,w a=n → F.SameCycle root a
  connected : ∀ S:Finset A, root∈S → (∀ a,F a∈S ↔ a∈S) →
    (∀ a∈S,T a∈S) → S=Finset.univ

def pot (D:Data A) (d:A→Bool) (a:A) : Int := D.w a + if d a then 1 else 0

structure Inv (D:Data A) (S:Finset A) (p:Perm A) (d:A→Bool) : Prop where
  root : D.root∈S
  stable : ∀ a,D.F a∈S ↔ a∈S
  cycle : p.IsCycleOn (↑S:Set A)
  untouched : ∀ a, a∉S ∨ D.T a∉S → p a=D.F a
  depths : ∀ a,d (D.F a)=d a
  root_zero : d D.root=false
  arc : ∀ a,p a=D.F a ∨ p a=D.F (D.T a)
  increment : ∀ a,pot D d (p a)=pot D d a+(if D.h a then -1 else 1)

theorem depth_same {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) {a b:A} (h:D.F.SameCycle a b) : d a=d b := by
  have hO:b∈orbit D.F a := (mem_orbit D.F a b).2 h
  exact (cycle_reach (orbit_cycle D.F a) (fun x=>d a=d x) 
    (fun x _ hx=>by rw [I.depths]; exact hx) a (orbit_mem _ _) b hO rfl)

theorem init (D:Data A) : Inv D (orbit D.F D.root) D.F (fun _=>false) where
  root:=orbit_mem _ _
  stable:=fun a=>by simp [mem_orbit,sameCycle_apply_right]
  cycle:=orbit_cycle _ _
  untouched:=fun _ _=>rfl
  depths:=fun _=>rfl
  root_zero:=rfl
  arc:=fun _=>Or.inl rfl
  increment:=fun a=>by simpa [pot] using D.inc a

theorem oriented_boundary {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ a, a∈S ∧ D.T a∉S ∧ D.h a=d a := by
  have H:¬∀ a∈S,D.T a∈S := fun h=>hS (D.connected S I.root I.stable h)
  push_neg at H
  obtain ⟨a,ha,hT⟩:=H
  by_cases he:D.h a=d a
  · exact ⟨a,ha,hT,he⟩
  · have hS' : D.C a∈S :=
      cycle_reach (orbit_cycle D.F a) (fun x=>x∈S) (fun x _ hx=>(I.stable x).2 hx)
        a (orbit_mem _ _) (D.C a) ((mem_orbit _ _ _).2 (D.Ccycle a)) ha
    have hT' : D.T (D.C a)∉S := by
      rw [D.Ccomm]
      intro hc
      apply hT
      exact cycle_reach (orbit_cycle D.F (D.T a)) (fun x=>x∈S)
        (fun x _ hx=>(I.stable x).2 hx) (D.C (D.T a)) ((mem_orbit _ _ _).2 (D.Ccycle _))
        (D.T a) (orbit_mem _ _) hc
    refine ⟨D.C a,hS',hT',?_⟩
    rw [←depth_same I (D.Ccycle a),D.Cbit]
    cases h:D.h a <;> cases k:d a <;> simp_all

theorem extend {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ (U:Finset A) (q:Perm A) (e:A→Bool), S ⊂ U ∧ Inv D U q e := by
  classical
  obtain ⟨a,ha,hb,hbit⟩:=oriented_boundary I hS
  let b:=D.T a
  let T:=orbit D.F b
  let U:=S∪T
  let q:=p*swap a b
  let e:A→Bool:=fun x=>if x∈T then !(d a) else d x
  have hbT : b∈T:=orbit_mem _ _
  have dis : Disjoint S T:=orbit_disjoint I.stable hb
  have aT : a∉T:=fun h=>Finset.disjoint_left.mp dis ha h
  have rootT : D.root∉T:=fun h=>Finset.disjoint_left.mp dis I.root h
  have ab : a≠b:=(D.Tne a).symm
  have stableT : ∀ x,D.F x∈T ↔ x∈T:=fun x=>by simp [T,mem_orbit,sameCycle_apply_right]
  have pT : ∀ x∈T,p x=D.F x := fun x hx=>I.untouched x (Or.inl (fun h=>Finset.disjoint_left.mp dis h hx))
  have pA : p a=D.F a := I.untouched a (Or.inr hb)
  have pB : p b=D.F b := pT b hbT
  have qA : q a=D.F b := by simp [q,mul_apply,pB]
  have qB : q b=D.F a := by simp [q,mul_apply,pA]
  have qOther : ∀ x,x≠a → x≠b → q x=p x := by
    intro x h1 h2; simp [q,mul_apply,swap_apply_of_ne_of_ne h1 h2]
  have eT : ∀ x∈T,e x=!(d a) := fun x h=>if_pos h
  have eN : ∀ x∉T,e x=d x := fun x h=>if_neg h
  refine ⟨U,q,e,?_,?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨by simp [U,I.root],?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · exact BinaryJoin.join I.cycle (agrees_cycle (orbit_cycle D.F b) pT) dis ha hbT
  · intro x hx
    have hxa : x≠a := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_left T ha)
      · exact hx (Finset.mem_union_right S hbT)
    have hxb : x≠b := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_right S hbT)
      · exact hx (by rw [show D.T b=a from D.Tinvolution a]; exact Finset.mem_union_left T ha)
    rw [qOther x hxa hxb]
    exact I.untouched x (hx.imp (fun h ha=>h (Finset.mem_union_left T ha))
      (fun h ha=>h (Finset.mem_union_left T ha)))
  · intro x
    by_cases h:x∈T
    · rw [eT _ ((stableT x).2 h),eT _ h]
    · rw [eN _ (fun h' => h ((stableT x).1 h')),eN _ h,I.depths]
  · rw [eN _ rootT,I.root_zero]
  · intro x
    by_cases hxa:x=a
    · subst x
      exact Or.inr qA
    · by_cases hxb:x=b
      · subst x
        exact Or.inr (by rw [show D.T b=a from D.Tinvolution a]; exact qB)
      · rw [qOther x hxa hxb]
        exact I.arc x
  · intro x
    by_cases hxa:x=a
    · subst x
      rw [qA,pot,pot,eT _ ((stableT b).2 hbT),eN _ aT,D.flat, hbit]
      cases h:d a <;> simp
    · by_cases hxb:x=b
      · subst x
        have hfa : D.F a∉T := fun h=>aT ((stableT a).1 h)
        have hflat : D.w (D.F a)=D.w b := by
          have H:=D.flat b
          rw [show D.T b=a from D.Tinvolution a] at H
          exact H
        rw [qB,pot,pot,eN _ hfa,eT _ hbT,I.depths,hflat,show D.h b=!(D.h a) from D.Tbit a,hbit]
        cases h:d a <;> simp
      · rw [qOther x hxa hxb]
        by_cases hx:x∈T
        · rw [pT x hx,pot,pot,eT _ ((stableT x).2 hx),eT _ hx,D.inc]
          omega
        · have hpx:p x∉T := by
            intro h
            by_cases hs:x∈S
            · exact Finset.disjoint_left.mp dis (I.cycle.1.mapsTo hs) h
            · rw [I.untouched x (Or.inl hs)] at h
              exact hx ((stableT x).1 h)
          rw [pot,pot,eN _ hpx,eN _ hx]
          exact I.increment x

theorem all (D:Data A) : ∃ p d, Inv D Finset.univ p d := by
  classical
  let C : Finset (Finset A) := Finset.univ.filter (fun S=>∃ p d, Inv D S p d)
  have hC:C.Nonempty:=⟨orbit D.F D.root,by simp [C]; exact ⟨D.F,fun _=>false,init D⟩⟩
  obtain ⟨S,hSC,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H : ∃ p d, Inv D S p d := by simpa [C] using hSC
  obtain ⟨p,d,I⟩:=H
  by_cases he:S=Finset.univ
  · exact ⟨p,d,he ▸ I⟩
  · obtain ⟨U,q,e,hsub,IU⟩:=extend I he
    have hUC:U∈C:=by simp [C]; exact ⟨q,e,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))

theorem potential_bound {D:Data A} {p:Perm A} {d:A→Bool} (I:Inv D Finset.univ p d) :
    ∀ a, 0≤pot D d a ∧ pot D d a≤D.n := by
  intro a
  obtain ⟨lo,hi⟩:=D.weight_bound a
  by_cases h:D.w a=D.n
  · have Hd := depth_same I (D.top_root a h)
    rw [I.root_zero] at Hd
    simp [pot,Hd.symm,lo,hi]
  · cases hd:d a <;> simp [pot,hd] <;> omega

end BinaryGreedy
#print axioms BinaryGreedy.all
#print axioms BinaryGreedy.potential_bound
#print axioms BinaryGreedy.oriented_boundary

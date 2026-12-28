import OMAReductions.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1

-- Step opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1
-- Credit: @yaosio
-- Elementary triangle-corridor contradiction, for the k=2 reduction leaf.

open OMA.S_opg_hoand_reed_conjecture Finset Relation

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ _hsize hloop hdeg hmin hoverlap htri _hanti hspecial
  classical
  exfalso
  obtain ⟨a,b,c,hab,hbc,hca⟩ := htri
  have hab' : a ≠ b := by
    intro h
    subst b
    exact hloop a hab
  let tri : Finset V := {a,b,c}
  have ma : a ∈ tri := by simp [tri]
  have mb : b ∈ tri := by simp [tri]
  have mc : c ∈ tri := by simp [tri]
  let E : V → V → Prop := fun u v => G.Adj u v ∧ v ∉ tri
  let R : V → V → Prop := Relation.ReflTransGen E
  have refl (u : V) : R u u := Relation.ReflTransGen.refl
  have trans {u v w : V} (huv : R u v) (hvw : R v w) : R u w :=
    Relation.ReflTransGen.trans huv hvw
  have tail {u v w : V} (huv : R u v) (hvw : E v w) : R u w :=
    Relation.ReflTransGen.tail huv hvw
  have intoTri {u v : V} (h : R u v) (hv : v ∈ tri) : u = v := by
    rcases Relation.ReflTransGen.cases_tail h with eq | ⟨w,_,hw⟩
    · exact eq.symm
    · change G.Adj w v ∧ v ∉ tri at hw
      exact False.elim (hw.2 hv)
  let A : Finset V := univ.filter fun v => ∃ z ∈ tri, R z v
  have memA (v : V) : v ∈ A ↔ ∃ z ∈ tri, R z v := by simp [A]
  have contained (v : V) (hv : v ∈ tri) : v ∈ A :=
    (memA v).mpr ⟨v,hv,refl v⟩
  have closed (u v : V) (hu : u ∈ A) (huv : G.Adj u v) : v ∈ A := by
    by_cases hv : v ∈ tri
    · exact contained v hv
    obtain ⟨z,hz,hzu⟩ := (memA u).mp hu
    exact (memA v).mpr ⟨z,hz,tail hzu ⟨huv,hv⟩⟩
  have allReach (v : V) : ∃ z ∈ tri, R z v := by
    apply (memA v).mp
    by_contra hn
    obtain ⟨u,hu,hsmall⟩ := hmin A ⟨a,contained a ma⟩ (Finset.card_lt_univ_of_notMem hn)
    have same : A.filter (G.Adj u) = univ.filter (G.Adj u) := by
      ext w
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun hw => ⟨closed u w hu hw,hw⟩⟩
    rw [same] at hsmall
    have hd : 2 ≤ (univ.filter (G.Adj u)).card := hdeg u
    exact (not_lt_of_ge hd) hsmall
  let P (z x : V) : Finset V := univ.filter fun v => R z v ∧ R v x
  have memP (z x v : V) : v ∈ P z x ↔ R z v ∧ R v x := by simp [P]
  have corridor (z x t : V) (hzx : R z x) (hxt : G.Adj x t)
      (htz : t = z ∨ G.Adj t z) :
      (insert t (P z x)).Nonempty ∧
      ∀ v ∈ insert t (P z x), 1 ≤ ((insert t (P z x)).filter (G.Adj v)).card := by
    constructor
    · exact ⟨t,mem_insert_self _ _⟩
    intro v hv
    apply card_pos.mpr
    by_cases hp : v ∈ P z x
    · by_cases hEq : v = x
      · subst v
        exact ⟨t,mem_filter.mpr ⟨mem_insert_self _ _,hxt⟩⟩
      obtain ⟨hzv,hvx⟩ := (memP z x v).mp hp
      rcases Relation.ReflTransGen.cases_head hvx with he | ⟨w,hvw,hwx⟩
      · exact False.elim (hEq he)
      · change G.Adj v w ∧ w ∉ tri at hvw
        exact ⟨w,mem_filter.mpr ⟨mem_insert_of_mem ((memP z x w).mpr
          ⟨tail hzv hvw,hwx⟩),hvw.1⟩⟩
    · have hvt : v = t := (mem_insert.mp hv).resolve_right hp
      subst v
      have hzP : z ∈ P z x := (memP z x z).mpr ⟨refl z,hzx⟩
      rcases htz with e | e
      · exact False.elim (hp (e.symm ▸ hzP))
      · exact ⟨z,mem_filter.mpr ⟨mem_insert_of_mem hzP,e⟩⟩
  have triDeg : ∀ v ∈ tri, 1 ≤ (tri.filter (G.Adj v)).card := by
    intro v hv
    apply card_pos.mpr
    simp only [tri,mem_insert,mem_singleton] at hv
    rcases hv with h | h | h
    · subst v; exact ⟨b,mem_filter.mpr ⟨mb,hab⟩⟩
    · subst v; exact ⟨c,mem_filter.mpr ⟨mc,hbc⟩⟩
    · subst v; exact ⟨a,mem_filter.mpr ⟨ma,hca⟩⟩
  have noBack (z x : V) (hz : z ∈ tri) (hxz : G.Adj x z) : ¬ R z x := by
    intro hzx
    obtain ⟨hs,ds⟩ := corridor z x z hzx hxz (.inl rfl)
    have hmany := hoverlap (insert z (P z x)) tri 1 1 hs ⟨z,hz⟩
      (by decide) (by decide) (by decide) ds triDeg
    have sub : ((insert z (P z x) : Finset V) : Set V) ∩ (tri : Set V) ⊆ {z} := by
      intro v hv
      have hs : v ∈ insert z (P z x) := hv.1
      have ht : v ∈ tri := hv.2
      rcases mem_insert.mp hs with eq | hP
      · exact eq
      · exact (intoTri ((memP z x v).mp hP).1 ht).symm
    have up := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at up
    omega
  obtain ⟨x,nxa,nxb,nxc,hxa,hxb,_⟩ := hspecial a b c hab hbc hca
  obtain ⟨y,nyb,nyc,nya,hyb,hyc,_⟩ := hspecial b c a hbc hca hab
  have hcx : R c x := by
    obtain ⟨z,hz,hzx⟩ := allReach x
    simp only [tri,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h
    · subst z; exact False.elim (noBack a x ma hxa hzx)
    · subst z; exact False.elim (noBack b x mb hxb hzx)
    · subst z; exact hzx
  have hay : R a y := by
    obtain ⟨z,hz,hzy⟩ := allReach y
    simp only [tri,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h
    · subst z; exact hzy
    · subst z; exact False.elim (noBack b y mb hyb hzy)
    · subst z; exact False.elim (noBack c y mc hyc hzy)
  obtain ⟨hs,ds⟩ := corridor c x b hcx hxb (.inr hbc)
  obtain ⟨ht,dt⟩ := corridor a y c hay hyc (.inr hca)
  have hmany := hoverlap (insert b (P c x)) (insert c (P a y)) 1 1 hs ht
    (by decide) (by decide) (by decide) ds dt
  have sub : ((insert b (P c x) : Finset V) : Set V) ∩
      ((insert c (P a y) : Finset V) : Set V) ⊆ {c} := by
    intro v hv
    have hvS : v ∈ insert b (P c x) := hv.1
    have hvT : v ∈ insert c (P a y) := hv.2
    rcases mem_insert.mp hvT with eq | hT
    · exact eq
    have hav := ((memP a y v).mp hT).1
    rcases mem_insert.mp hvS with eq | hS
    · subst v
      exact False.elim (hab' (intoTri hav mb))
    · have hvx := ((memP c x v).mp hS).2
      exact False.elim (noBack a x ma hxa (trans hav hvx))
  have up := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at up
  omega


import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Tactic

open Finset
namespace SmallPacking

abbrev Triple (V : Type*) := V × V × V

def verts {V : Type*} [DecidableEq V] (t : Triple V) : Finset V := {t.1,t.2.1,t.2.2}

def arcs {V : Type*} [DecidableEq V] (t : Triple V) : Finset (V × V) :=
  {(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)}

def IsTT3 {V : Type*} (G : Digraph V) (t : Triple V) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2

def Complete {V : Type*} (G : Digraph V) : Prop :=
  ∀ a b, a ≠ b → G.Adj a b ∨ G.Adj b a

variable {V : Type*} [DecidableEq V] {G : Digraph V}

theorem card_verts {t : Triple V} (h : IsTT3 G t) : (verts t).card = 3 := by
  rcases h with ⟨hab,hac,hbc,_,_,_⟩
  simp [verts,hab,hac,hbc,card_insert_of_notMem]

private theorem arc_mem_verts {t : Triple V} {a b : V} (ht : IsTT3 G t)
    (h : (a,b) ∈ arcs t) : a ∈ verts t ∧ b ∈ verts t ∧ a ≠ b := by
  rcases ht with ⟨hab,hac,hbc,_,_,_⟩
  simp only [arcs,mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [verts, hab, hac, hbc]

theorem arc_disjoint_of_intersect_one {t u : Triple V} (ht : IsTT3 G t)
    (h : ∀ a b, a ∈ verts t → b ∈ verts t → a ∈ verts u → b ∈ verts u → a = b) :
    Disjoint (arcs t) (arcs u) := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ ha hb
  obtain ⟨hat,hbt,ne⟩ := arc_mem_verts ht ha
  simp only [arcs,mem_insert,mem_singleton,Prod.mk.injEq] at hb
  have ha' : a ∈ verts u := by rcases hb with e|e|e <;> simp [verts,e.1]
  have hb' : b ∈ verts u := by rcases hb with e|e|e <;> simp [verts,e.2]
  exact ne (h a b hat hbt ha' hb')

/-- A vertex with two out-neighbors or two in-neighbors yields a transitive triangle. -/
theorem common_neighbor (hc : Complete G) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdir : (G.Adj a b ∧ G.Adj a c) ∨ (G.Adj b a ∧ G.Adj c a)) :
    ∃ t : Triple V, IsTT3 G t ∧ verts t = {a,b,c} := by
  rcases hdir with ⟨ab,ac⟩|⟨ba,ca⟩ <;> rcases hc b c hbc with bc|cb
  · exact ⟨(a,b,c),⟨hab,hac,hbc,ab,ac,bc⟩,rfl⟩
  · refine ⟨(a,c,b),⟨hac,hab,hbc.symm,ac,ab,cb⟩,?_⟩
    ext x; simp [verts]; tauto
  · refine ⟨(b,c,a),⟨hbc,hab.symm,hac.symm,bc,ba,ca⟩,?_⟩
    ext x; simp [verts]; tauto
  · refine ⟨(c,b,a),⟨hbc.symm,hac.symm,hab.symm,cb,ca,ba⟩,?_⟩
    ext x; simp [verts]; tauto

/-- Among at least `2*k-1` other vertices, one side of a vertex contains `k`.
This is independent of the direction of edges within either side. -/
private theorem same_side (hc : Complete G) (S : Finset V) (a : V) (ha : a ∈ S)
    (k : ℕ) (hcard : 2*k ≤ S.card) :
    ∃ T : Finset V, T ⊆ S.erase a ∧ k ≤ T.card ∧
      ((∀ b ∈ T, G.Adj a b) ∨ (∀ b ∈ T, G.Adj b a)) := by
  classical
  let A := (S.erase a).filter (G.Adj a)
  let B := (S.erase a).filter (fun b => ¬ G.Adj a b)
  have hsum : A.card + B.card = S.card-1 := by
    rw [← card_erase_of_mem ha]
    exact card_filter_add_card_filter_not (s := S.erase a) (p := G.Adj a)
  by_cases h : k ≤ A.card
  · exact ⟨A,filter_subset _ _,h,Or.inl (fun b hb => (mem_filter.mp hb).2)⟩
  · refine ⟨B,filter_subset _ _,by omega,Or.inr ?_⟩
    intro b hb
    obtain ⟨ht,hn⟩ := mem_filter.mp hb
    exact (hc a b (mem_erase.mp ht).1.symm).resolve_left hn

/-- Every set of at least four vertices contains a transitive triangle. -/
theorem tt3_four (hc : Complete G) (S : Finset V) (hcard : 4 ≤ S.card) :
    ∃ t : Triple V, IsTT3 G t ∧ verts t ⊆ S := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨T,hT,hTc,hdir⟩ := same_side hc S a ha 2 (by omega)
  obtain ⟨b,hb,c,hcT,hbc⟩ := one_lt_card.mp (by omega : 1 < T.card)
  have hba := mem_erase.mp (hT hb)
  have hca := mem_erase.mp (hT hcT)
  have hd : (G.Adj a b ∧ G.Adj a c) ∨ (G.Adj b a ∧ G.Adj c a) :=
    hdir.elim (fun h => Or.inl ⟨h b hb,h c hcT⟩) (fun h => Or.inr ⟨h b hb,h c hcT⟩)
  obtain ⟨t,ht,he⟩ := common_neighbor hc a b c hba.1.symm hca.1.symm hbc hd
  refine ⟨t,ht,?_⟩
  rw [he]
  simp [insert_subset,ha,hba.2,hca.2]

/-- If `d→e`, either their triple with `v` contains a TT3, or `e→v→d`. -/
private theorem tt3_or_cycle (hc : Complete G) (d e v : V)
    (hde : d ≠ e) (hdv : d ≠ v) (hev : e ≠ v) (de : G.Adj d e) :
    (∃ t : Triple V, IsTT3 G t ∧ verts t = {d,e,v}) ∨ (G.Adj e v ∧ G.Adj v d) := by
  by_cases dv : G.Adj d v
  · exact Or.inl (common_neighbor hc d e v hde hdv hev (Or.inl ⟨de,dv⟩))
  · have vd := (hc d v hdv).resolve_left dv
    rcases hc e v hev with ev|ve
    · exact Or.inr ⟨ev,vd⟩
    · refine Or.inl ⟨(v,d,e),⟨hdv.symm,hev.symm,hde,vd,ve,de⟩,?_⟩
      ext x; simp [verts]; tauto

/-- Five vertices admit two arc-disjoint transitive triangles. -/
theorem tt3_pack_five (hc : Complete G) (S : Finset V) (hcard : 5 ≤ S.card) :
    ∃ t u : Triple V, IsTT3 G t ∧ IsTT3 G u ∧ verts t ⊆ S ∧ verts u ⊆ S ∧
      Disjoint (arcs t) (arcs u) := by
  classical
  obtain ⟨t,ht,htS⟩ := tt3_four hc S (by omega)
  have hct := card_verts ht
  have hrem : 1 < (S \ verts t).card := by rw [card_sdiff_of_subset htS]; omega
  obtain ⟨d,hd,e,he,hde⟩ := one_lt_card.mp hrem
  suffices main : ∀ (d e : V), d ∈ S \ verts t → e ∈ S \ verts t →
      d ≠ e → G.Adj d e →
      ∃ t u : Triple V, IsTT3 G t ∧ IsTT3 G u ∧ verts t ⊆ S ∧ verts u ⊆ S ∧
        Disjoint (arcs t) (arcs u) by
    rcases hc d e hde with de|ed
    · exact main d e hd he hde de
    · exact main e d he hd hde.symm ed
  intro d e hd he hde de
  obtain ⟨hdS,hdT⟩ := mem_sdiff.mp hd
  obtain ⟨heS,heT⟩ := mem_sdiff.mp he
  by_cases hex : ∃ v ∈ verts t, ∃ u : Triple V, IsTT3 G u ∧ verts u = {d,e,v}
  · obtain ⟨v,hv,u,hu,heu⟩ := hex
    refine ⟨t,u,ht,hu,htS,?_,?_⟩
    · rw [heu]; simp [insert_subset,hdS,heS,htS hv]
    · apply arc_disjoint_of_intersect_one ht
      intro a b ha hb hau hbu
      rw [heu] at hau hbu
      simp only [mem_insert,mem_singleton] at hau hbu
      have ea : a=v := by
        rcases hau with h|h|h
        · subst a; contradiction
        · subst a; contradiction
        · exact h
      have eb : b=v := by
        rcases hbu with h|h|h
        · subst b; contradiction
        · subst b; contradiction
        · exact h
      exact ea.trans eb.symm
  · have hcyc (v : V) (hv : v ∈ verts t) : G.Adj e v ∧ G.Adj v d := by
      have nd : d ≠ v := fun h => hdT (h ▸ hv)
      have ne : e ≠ v := fun h => heT (h ▸ hv)
      rcases tt3_or_cycle hc d e v hde nd ne de with h|h
      · exact False.elim (hex ⟨v,hv,h⟩)
      · exact h
    rcases t with ⟨a,b,c⟩
    rcases ht with ⟨hab,hac,hbc,ab,ac,bc⟩
    have ha : a ∈ verts (a,b,c) := by simp [verts]
    have hb : b ∈ verts (a,b,c) := by simp [verts]
    have hcc : c ∈ verts (a,b,c) := by simp [verts]
    have ad := (hcyc a ha).2
    have bd := (hcyc b hb).2
    have eb := (hcyc b hb).1
    have ec := (hcyc c hcc).1
    have nad : a ≠ d := fun h => hdT (h ▸ ha)
    have nbd : b ≠ d := fun h => hdT (h ▸ hb)
    have neb : e ≠ b := fun h => heT (h ▸ hb)
    have nec : e ≠ c := fun h => heT (h ▸ hcc)
    have naE : a ≠ e := fun h => heT (h ▸ ha)
    have ndC : d ≠ c := fun h => hdT (h ▸ hcc)
    have ht' : IsTT3 G (a,b,d) := ⟨hab,nad,nbd,ab,ad,bd⟩
    refine ⟨(a,b,d),(e,b,c),ht',⟨neb,nec,hbc,eb,ec,bc⟩,?_,?_,?_⟩
    · simp [verts,insert_subset,htS ha,htS hb,hdS]
    · simp [verts,insert_subset,heS,htS hb,htS hcc]
    · apply arc_disjoint_of_intersect_one ht'
      intro x y hx hy hx' hy'
      simp only [verts,mem_insert,mem_singleton] at hx hy hx' hy'
      have ex : x=b := by rcases hx with h|h|h <;> rcases hx' with j|j|j <;> subst_vars <;> first | rfl | contradiction
      have ey : y=b := by rcases hy with h|h|h <;> rcases hy' with j|j|j <;> subst_vars <;> first | rfl | contradiction
      exact ex.trans ey.symm

/-- A transitive ordered four-tuple. -/
def IsTT4 (G : Digraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d

/-- Eight vertices contain a transitive ordered four: at least four vertices
on one side of a chosen vertex contain a TT3. -/
theorem tt4_eight (hc : Complete G) (S : Finset V) (hcard : 8 ≤ S.card) :
    ∃ a b c d, IsTT4 G a b c d ∧ ({a,b,c,d} : Finset V) ⊆ S := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨T,hT,hTc,hdir⟩ := same_side hc S x hx 4 (by omega)
  obtain ⟨⟨a,b,c⟩,ht,htT⟩ := tt3_four hc T hTc
  have ha : a ∈ T := htT (by simp [verts])
  have hb : b ∈ T := htT (by simp [verts])
  have hc' : c ∈ T := htT (by simp [verts])
  obtain ⟨nax,haS⟩ := mem_erase.mp (hT ha)
  obtain ⟨nbx,hbS⟩ := mem_erase.mp (hT hb)
  obtain ⟨ncx,hcS⟩ := mem_erase.mp (hT hc')
  rcases ht with ⟨hab,hac,hbc,ab,ac,bc⟩
  rcases hdir with hd|hd
  · refine ⟨x,a,b,c,⟨nax.symm,nbx.symm,ncx.symm,hab,hac,hbc,hd a ha,hd b hb,hd c hc',ab,ac,bc⟩,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h|h|h|h <;> subst v <;> assumption
  · refine ⟨a,b,c,x,⟨hab,hac,nax,hbc,nbx,ncx,ab,ac,hd a ha,bc,hd b hb,hd c hc'⟩,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h|h|h|h <;> subst v <;> assumption

/-- Three prescribed arc-disjoint TT3s contained in a set. -/
def Pack3 (G : Digraph V) (S : Finset V) : Prop :=
  ∃ t u v : Triple V, IsTT3 G t ∧ IsTT3 G u ∧ IsTT3 G v ∧
    verts t ⊆ S ∧ verts u ⊆ S ∧ verts v ⊆ S ∧
    Disjoint (arcs t) (arcs u) ∧ Disjoint (arcs t) (arcs v) ∧ Disjoint (arcs u) (arcs v)

private theorem pack_extensions {S : Finset V} {t u v : Triple V}
    (ht : IsTT3 G t) (hu : IsTT3 G u) (hv : IsTT3 G v) (htS : verts t ⊆ S)
    {a b : V} (ha : a ∈ verts t) (hb : b ∈ verts t) (hab : a ≠ b)
    {D E : Finset V} (hD : D ⊆ S \ verts t) (hE : E ⊆ S \ verts t)
    (hcD : D.card = 2) (hcE : E.card = 2) (hne : D ≠ E)
    (heu : verts u = insert a D) (hev : verts v = insert b E) : Pack3 G S := by
  have huS : verts u ⊆ S := by rw [heu]; exact insert_subset_iff.mpr ⟨htS ha,hD.trans sdiff_subset⟩
  have hvS : verts v ⊆ S := by rw [hev]; exact insert_subset_iff.mpr ⟨htS hb,hE.trans sdiff_subset⟩
  have htu : Disjoint (arcs t) (arcs u) := by
    apply arc_disjoint_of_intersect_one ht
    intro x y hx hy hxu hyu
    rw [heu] at hxu hyu
    have ex : x=a := (mem_insert.mp hxu).resolve_right fun h => (mem_sdiff.mp (hD h)).2 hx
    have ey : y=a := (mem_insert.mp hyu).resolve_right fun h => (mem_sdiff.mp (hD h)).2 hy
    exact ex.trans ey.symm
  have htv : Disjoint (arcs t) (arcs v) := by
    apply arc_disjoint_of_intersect_one ht
    intro x y hx hy hxv hyv
    rw [hev] at hxv hyv
    have ex : x=b := (mem_insert.mp hxv).resolve_right fun h => (mem_sdiff.mp (hE h)).2 hx
    have ey : y=b := (mem_insert.mp hyv).resolve_right fun h => (mem_sdiff.mp (hE h)).2 hy
    exact ex.trans ey.symm
  refine ⟨t,u,v,ht,hu,hv,htS,huS,hvS,htu,htv,?_⟩
  apply arc_disjoint_of_intersect_one hu
  intro x y hx hy hxv hyv
  have common (z : V) (hz : z ∈ verts u) (hzv : z ∈ verts v) : z ∈ D ∧ z ∈ E := by
    rw [heu] at hz; rw [hev] at hzv
    rcases mem_insert.mp hz with h|h
    · subst z
      rcases mem_insert.mp hzv with e|e
      · exact False.elim (hab e)
      · exact False.elim ((mem_sdiff.mp (hE e)).2 ha)
    · rcases mem_insert.mp hzv with e|e
      · subst z; exact False.elim ((mem_sdiff.mp (hD h)).2 hb)
      · exact ⟨h,e⟩
  obtain ⟨hxD,hxE⟩ := common x hx hxv
  obtain ⟨hyD,hyE⟩ := common y hy hyv
  by_contra hn
  have hxy : ({x,y} : Finset V).card = 2 := card_pair_eq_two_iff.mpr hn
  have hEqD : ({x,y} : Finset V) = D := eq_of_subset_of_card_le (by simp [insert_subset,hxD,hyD]) (by omega)
  have hEqE : ({x,y} : Finset V) = E := eq_of_subset_of_card_le (by simp [insert_subset,hxE,hyE]) (by omega)
  exact hne (hEqD.symm.trans hEqE)

/-- Six vertices contain three arc-disjoint transitive triangles.
If all mixed extensions of one triangle use the same pair of the other three
vertices, the latter become a transitive triangle with uniform cross arcs. -/
theorem tt3_pack_six (hc : Complete G) (ha : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (S : Finset V) (hcard : 6 ≤ S.card) : Pack3 G S := by
  classical
  by_contra hno
  obtain ⟨t,ht,htS⟩ := tt3_four hc S (by omega)
  have hct := card_verts ht
  obtain ⟨R,hRS,hR⟩ := exists_subset_card_eq (s := S \ verts t) (n := 3) (by rw [card_sdiff_of_subset htS]; omega)
  have out (v : V) (hv : v ∈ verts t) : v ∉ R := fun h => (mem_sdiff.mp (hRS h)).2 hv
  let Good (v : V) (D : Finset V) : Prop := ∃ u : Triple V, IsTT3 G u ∧ verts u = insert v D
  have existsGood (v : V) (hv : v ∈ verts t) : ∃ D ⊆ R, D.card = 2 ∧ Good v D := by
    have h4 : 4 ≤ (insert v R).card := by rw [card_insert_of_notMem (out v hv), hR]
    obtain ⟨U,hU,hUc,hdir⟩ := same_side hc (insert v R) v (mem_insert_self _ _) 2 (by omega)
    have hUR : U ⊆ R := by simpa [erase_insert (out v hv)] using hU
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < U.card)
    have hva : v ≠ a := fun e => out v hv (e ▸ hUR ha)
    have hvb : v ≠ b := fun e => out v hv (e ▸ hUR hb)
    have hd : (G.Adj v a ∧ G.Adj v b) ∨ (G.Adj a v ∧ G.Adj b v) := hdir.elim (fun h => Or.inl ⟨h a ha,h b hb⟩) (fun h => Or.inr ⟨h a ha,h b hb⟩)
    obtain ⟨u,hu,he⟩ := common_neighbor hc v a b hva hvb hab hd
    exact ⟨{a,b},by simp [insert_subset,hUR ha,hUR hb],card_pair_eq_two_iff.mpr hab,u,hu,he⟩
  have samePair (v w : V) (hv : v ∈ verts t) (hw : w ∈ verts t) (hn : v ≠ w)
      (D E : Finset V) (hD : D ⊆ R) (hE : E ⊆ R) (hd : D.card = 2) (he : E.card = 2)
      (gd : Good v D) (ge : Good w E) : D = E := by
    by_contra hnD
    obtain ⟨u,hu,heq⟩ := gd
    obtain ⟨z,hz,hez⟩ := ge
    exact hno (pack_extensions ht hu hz htS hv hw hn (hD.trans hRS) (hE.trans hRS) hd he hnD heq hez)
  obtain ⟨v0,hv0,v1,hv1,h01⟩ := one_lt_card.mp (by omega : 1 < (verts t).card)
  obtain ⟨D,hDR,hD,gD⟩ := existsGood v0 hv0
  obtain ⟨E,hER,hE,gD1⟩ := existsGood v1 hv1
  have eDE := samePair v0 v1 hv0 hv1 h01 D E hDR hER hD hE gD gD1
  subst E
  have unique (v : V) (hv : v ∈ verts t) (E : Finset V) (hER : E ⊆ R) (hE : E.card = 2) (gE : Good v E) : E = D := by
    by_cases eq : v=v0
    · subst v; exact samePair v0 v1 hv0 hv1 h01 E D hER hDR hE hD gE gD1
    · exact samePair v v0 hv hv0 eq E D hER hDR hE hD gE gD
  obtain ⟨d,hd,e,he,hde⟩ := one_lt_card.mp (by omega : 1 < D.card)
  have hEq : ({d,e} : Finset V) = D := eq_of_subset_of_card_le (by simp [insert_subset,hd,he]) (by rw [card_pair_eq_two_iff.mpr hde,hD])
  obtain ⟨f,hf,hfD⟩ := exists_mem_notMem_of_card_lt_card (s := D) (t := R) (by omega)
  have hdR := hDR hd
  have heR := hDR he
  have hdf : d ≠ f := fun eq => hfD (eq ▸ hd)
  have hef : e ≠ f := fun eq => hfD (eq ▸ he)
  have cycle1 (v : V) (hv : v ∈ verts t) : ¬ ∃ u : Triple V, IsTT3 G u ∧ verts u = {d,f,v} := by
    rintro ⟨u,hu,eq⟩
    have gu : Good v {d,f} := ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩
    have hbad := unique v hv {d,f} (by simp [insert_subset,hdR,hf]) (card_pair_eq_two_iff.mpr hdf) gu
    exact hfD (hbad ▸ (by simp : f ∈ ({d,f} : Finset V)))
  have cycle2 (v : V) (hv : v ∈ verts t) : ¬ ∃ u : Triple V, IsTT3 G u ∧ verts u = {e,f,v} := by
    rintro ⟨u,hu,eq⟩
    have gu : Good v {e,f} := ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩
    have hbad := unique v hv {e,f} (by simp [insert_subset,heR,hf]) (card_pair_eq_two_iff.mpr hef) gu
    exact hfD (hbad ▸ (by simp : f ∈ ({e,f} : Finset V)))
  have nd (v : V) (hv : v ∈ verts t) : d ≠ v := fun eq => out v hv (eq ▸ hdR)
  have ne (v : V) (hv : v ∈ verts t) : e ≠ v := fun eq => out v hv (eq ▸ heR)
  have nf (v : V) (hv : v ∈ verts t) : f ≠ v := fun eq => out v hv (eq ▸ hf)
  have CY (u w : V) (v : V) (hv : v ∈ verts t) (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
      (edge : G.Adj u w) (hn : ¬ ∃ z : Triple V, IsTT3 G z ∧ verts z = {u,w,v}) :
      G.Adj w v ∧ G.Adj v u := (tt3_or_cycle hc u w v huw huv hwv edge).resolve_left hn
  have build (B : Triple V) (hBTT : IsTT3 G B) (hB : verts B = {d,e,f})
      (hdirD : (∀ v ∈ verts t, G.Adj d v) ∨ (∀ v ∈ verts t, G.Adj v d))
      (hdirE : (∀ v ∈ verts t, G.Adj e v) ∨ (∀ v ∈ verts t, G.Adj v e)) : False := by
    rcases t with ⟨a,b,c⟩
    rcases ht with ⟨hab,hac,hbc,_,_,_⟩
    have ha : a ∈ verts (a,b,c) := by simp [verts]
    have hb : b ∈ verts (a,b,c) := by simp [verts]
    have hc' : c ∈ verts (a,b,c) := by simp [verts]
    have hda := nd a ha; have hdb := nd b hb
    have hea := ne a ha; have hec := ne c hc'
    have hd : (G.Adj d a ∧ G.Adj d b) ∨ (G.Adj a d ∧ G.Adj b d) := hdirD.elim (fun h => Or.inl ⟨h a ha,h b hb⟩) (fun h => Or.inr ⟨h a ha,h b hb⟩)
    have he : (G.Adj e a ∧ G.Adj e c) ∨ (G.Adj a e ∧ G.Adj c e) := hdirE.elim (fun h => Or.inl ⟨h a ha,h c hc'⟩) (fun h => Or.inr ⟨h a ha,h c hc'⟩)
    obtain ⟨u,hu,huEq⟩ := common_neighbor hc d a b hda hdb hab hd
    obtain ⟨v,hv,hvEq⟩ := common_neighbor hc e a c hea hec hac he
    have hBR : verts B ⊆ R := by rw [hB]; simp [insert_subset,hdR,heR,hf]
    have hBS : verts B ⊆ S := hBR.trans (hRS.trans sdiff_subset)
    have Aout (w : V) (hw : w ∈ verts (a,b,c)) : w ∈ S \ verts B :=
      mem_sdiff.mpr ⟨htS hw,fun h => out w hw (hBR h)⟩
    have hAB : ({a,b} : Finset V) ⊆ S \ verts B := by simp [insert_subset,Aout a ha,Aout b hb]
    have hAC : ({a,c} : Finset V) ⊆ S \ verts B := by simp [insert_subset,Aout a ha,Aout c hc']
    have hneq : ({a,b} : Finset V) ≠ {a,c} := by
      intro eq
      have hb' : b ∈ ({a,c} : Finset V) := eq ▸ (by simp : b ∈ ({a,b} : Finset V))
      simp [hab.symm,hbc] at hb'
    exact hno (pack_extensions hBTT hu hv hBS (by rw [hB]; simp) (by rw [hB]; simp) hde hAB hAC
      (card_pair_eq_two_iff.mpr hab) (card_pair_eq_two_iff.mpr hac) hneq huEq hvEq)
  rcases hc d f hdf with df|fd <;> rcases hc e f hef with ef|fe
  · have C1 (v) (hv : v ∈ verts t) := CY d f v hv hdf (nd v hv) (nf v hv) df (cycle1 v hv)
    have C2 (v) (hv : v ∈ verts t) := CY e f v hv hef (ne v hv) (nf v hv) ef (cycle2 v hv)
    obtain ⟨B,hBT,hB⟩ := common_neighbor hc f d e hdf.symm hef.symm hde (.inr ⟨df,ef⟩)
    exact build B hBT (by rw [hB]; ext x; simp; tauto) (.inr fun v hv => (C1 v hv).2) (.inr fun v hv => (C2 v hv).2)
  · have C1 := CY d f v0 hv0 hdf (nd v0 hv0) (nf v0 hv0) df (cycle1 v0 hv0)
    have C2 := CY f e v0 hv0 hef.symm (nf v0 hv0) (ne v0 hv0) fe
      (by rintro ⟨u,hu,eq⟩; apply cycle2 v0 hv0; exact ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩)
    exact ha _ _ C1.1 C2.2
  · have C1 := CY f d v0 hv0 hdf.symm (nf v0 hv0) (nd v0 hv0) fd
      (by rintro ⟨u,hu,eq⟩; apply cycle1 v0 hv0; exact ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩)
    have C2 := CY e f v0 hv0 hef (ne v0 hv0) (nf v0 hv0) ef (cycle2 v0 hv0)
    exact ha _ _ C2.1 C1.2
  · have C1 (v) (hv : v ∈ verts t) := CY f d v hv hdf.symm (nf v hv) (nd v hv) fd
      (by rintro ⟨u,hu,eq⟩; apply cycle1 v hv; exact ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩)
    have C2 (v) (hv : v ∈ verts t) := CY f e v hv hef.symm (nf v hv) (ne v hv) fe
      (by rintro ⟨u,hu,eq⟩; apply cycle2 v hv; exact ⟨u,hu,by rw [eq]; ext x; simp; tauto⟩)
    obtain ⟨B,hBT,hB⟩ := common_neighbor hc f d e hdf.symm hef.symm hde (.inl ⟨fd,fe⟩)
    exact build B hBT (by rw [hB]; ext x; simp; tauto) (.inl fun v hv => (C1 v hv).1) (.inl fun v hv => (C2 v hv).1)

/-- A finite family of arc-disjoint transitive triangles. -/
def IsPacking (G : Digraph V) (P : Finset (Triple V)) : Prop :=
  (∀ t ∈ P, IsTT3 G t) ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Disjoint (arcs t) (arcs u)

theorem packing_union {P Q : Finset (Triple V)} (hP : IsPacking G P) (hQ : IsPacking G Q)
    (hcross : ∀ t ∈ P, ∀ u ∈ Q, Disjoint (arcs t) (arcs u)) :
    IsPacking G (P ∪ Q) ∧ (P ∪ Q).card = P.card+Q.card := by
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro t htP htQ
    have h := disjoint_left.mp (hcross t htP t htQ)
    have hm : (t.1,t.2.1) ∈ arcs t := by simp [arcs]
    exact h hm hm
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint hd⟩
  · intro t ht
    rcases mem_union.mp ht with ht|ht
    · exact hP.1 t ht
    · exact hQ.1 t ht
  · intro t ht u hu hne
    rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hu with hu|hu
    · exact hP.2 t ht u hu hne
    · exact hcross t ht u hu
    · exact (hcross u hu t ht).symm
    · exact hQ.2 t ht u hu hne

/-- Adjoin a TT3 to a packing avoiding every internal arc of its containing set. -/
theorem packing_add_triangle {P : Finset (Triple V)} (hP : IsPacking G P)
    (S : Finset V) (t : Triple V) (ht : IsTT3 G t) (htS : verts t ⊆ S)
    (havoid : ∀ u ∈ P, ∀ a ∈ S, ∀ b ∈ S, (a,b) ∉ arcs u) :
    IsPacking G (insert t P) ∧ (insert t P).card = P.card+1 := by
  have htpack : IsPacking G ({t} : Finset (Triple V)) := by
    constructor
    · intro u hu; rw [mem_singleton.mp hu]; exact ht
    · intro u hu v hv hn
      exact False.elim (hn ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have h := packing_union hP htpack (by
    intro u hu v hv
    rw [mem_singleton.mp hv]
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    obtain ⟨haT,hbT,_⟩ := arc_mem_verts ht hb
    exact havoid u hu a (htS haT) b (htS hbT) ha)
  rw [union_singleton] at h
  simpa using h

/-- Any number of pairwise vertex-disjoint four-or-larger sets, with all their
internal arcs untouched by the initial packing, each contribute one TT3. -/
theorem packing_extend_blocks (hc : Complete G) (P : Finset (Triple V))
    (blocks : List (Finset V)) (hP : IsPacking G P)
    (hdisj : blocks.Pairwise Disjoint) (hcard : ∀ S ∈ blocks, 4 ≤ S.card)
    (havoid : ∀ S ∈ blocks, ∀ u ∈ P, ∀ a ∈ S, ∀ b ∈ S, (a,b) ∉ arcs u) :
    ∃ Q : Finset (Triple V), IsPacking G Q ∧ P ⊆ Q ∧ Q.card = P.card+blocks.length := by
  induction blocks generalizing P with
  | nil => exact ⟨P,hP,Subset.rfl,by simp⟩
  | cons S ss ih =>
    obtain ⟨t,ht,htS⟩ := tt3_four hc S (hcard S (by simp))
    obtain ⟨hpack,hsize⟩ := packing_add_triangle hP S t ht htS (havoid S (by simp))
    have havo : ∀ B ∈ ss, ∀ u ∈ insert t P, ∀ a ∈ B, ∀ b ∈ B, (a,b) ∉ arcs u := by
      intro B hB u hu a ha b hb harc
      rcases mem_insert.mp hu with h|h
      · subst u
        obtain ⟨haT,_,_⟩ := arc_mem_verts ht harc
        exact disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 B hB) (htS haT) ha
      · exact havoid B (by simp [hB]) u h a ha b hb harc
    obtain ⟨Q,hQ,hsub,hcQ⟩ := ih (insert t P) hpack
      (List.pairwise_cons.mp hdisj).2 (fun B hB => hcard B (by simp [hB])) havo
    exact ⟨Q,hQ,(subset_insert _ _).trans hsub,by rw [hcQ,hsize,List.length_cons]; omega⟩

/-- Translate a finite sequence certificate to a packing of known cardinality. -/
theorem packing_of_fin {k : ℕ} (t : Fin k → Triple V)
    (ht : ∀ i, IsTT3 G (t i)) (hd : ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))) :
    IsPacking G (univ.image t) ∧ (univ.image t).card = k := by
  have hi : Function.Injective t := by
    intro i j e
    by_contra hne
    have h := hd i j hne
    rw [← e] at h
    have hm : ((t i).1,(t i).2.1) ∈ arcs (t i) := by simp [arcs]
    exact disjoint_left.mp h hm hm
  refine ⟨⟨?_,?_⟩,by rw [card_image_of_injective _ hi]; simp⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact ht i
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact hd i j (fun e => hne (congrArg t e))

/-- Enumerate a packing in the `Fin k` form used by the upstream statement. -/
theorem packing_to_fin {P : Finset (Triple V)} (hP : IsPacking G P) {k : ℕ} (hk : P.card=k) :
    ∃ t : Fin k → Triple V, (∀ i, IsTT3 G (t i)) ∧
      ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  classical
  let e := (Finset.equivFinOfCardEq hk).symm
  refine ⟨fun i => (e i).val,fun i => hP.1 _ (e i).property,?_⟩
  intro i j hn
  exact hP.2 _ (e i).property _ (e j).property (fun he => hn (e.injective (Subtype.ext he)))

#print axioms packing_extend_blocks
#print axioms packing_of_fin
#print axioms packing_to_fin
#print axioms tt3_pack_six
#print axioms tt3_four
#print axioms tt3_pack_five
#print axioms tt4_eight
end SmallPacking

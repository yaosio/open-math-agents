import DraftStatement347952

/- A genuine three-way reduction of the lower-bound formulation, tested
against the draft's Tree definitions. Not a submission: the current
draft main is the opposite polarity, and LTS validates reductions only
toward main, not its negation. -/
namespace OMA.R_select_8th_of_16_R1
open OMA.S_select_8th_of_16

def H1 : Prop :=
  ∀ i j k : Fin 16, i≠j → i≠k → j≠k → ∀ t : Tree, t.depth≤26 →
    ¬ ∀ v : Fin 16 → ℕ, Function.Injective v → v i<v j → v i<v k →
      (Finset.univ.filter fun a => v a < v (t.run v)).card=7

def H2 : Prop :=
  ∀ i j k : Fin 16, i≠j → i≠k → j≠k → ∀ t : Tree, t.depth≤26 →
    ¬ ∀ v : Fin 16 → ℕ, Function.Injective v → v i<v j → v k<v j →
      (Finset.univ.filter fun a => v a < v (t.run v)).card=7

def H3 : Prop :=
  ∀ i j a b : Fin 16, i≠j → a≠b → i≠a → i≠b → j≠a → j≠b →
    ∀ t : Tree, t.depth≤26 →
    ¬ ∀ v : Fin 16 → ℕ, Function.Injective v → v i<v j → v a<v b →
      (Finset.univ.filter fun k => v k < v (t.run v)).card=7

theorem fresh_pair (i j:Fin 16):
    ∃ a b:Fin 16,a≠b ∧ i≠a ∧ i≠b ∧ j≠a ∧ j≠b := by
  by_cases h0:i≠0 ∧ i≠1 ∧ j≠0 ∧ j≠1
  · exact ⟨0,1,by decide,h0⟩
  by_cases h1:i≠2 ∧ i≠3 ∧ j≠2 ∧ j≠3
  · exact ⟨2,3,by decide,h1⟩
  refine ⟨4,5,by decide,?_⟩
  have h0':i=0 ∨ i=1 ∨ j=0 ∨ j=1:=by tauto
  have h1':i=2 ∨ i=3 ∨ j=2 ∨ j=3:=by tauto
  obtain h0|h0|h0|h0:=h0' <;> obtain h1|h1|h1|h1:=h1' <;> simp_all

theorem one_known_hard (h3:H3) (i j:Fin 16) (hij:i≠j) (t:Tree)
    (hd:t.depth≤26):
    ¬ ∀ v:Fin 16→ℕ,Function.Injective v→v i<v j→
      (Finset.univ.filter fun k=>v k<v (t.run v)).card=7 := by
  intro h
  obtain ⟨a,b,hab,hia,hib,hja,hjb⟩:=fresh_pair i j
  exact h3 i j a b hij hab hia hib hja hjb t hd (fun v hv h1 _=>h v hv h1)

theorem after_first_comparison (h1:H1) (h2:H2) (h3:H3)
    (i j:Fin 16) (hij:i≠j) (t:Tree) (hd:t.depth≤27):
    ¬ ∀ v:Fin 16→ℕ,Function.Injective v→v i<v j→
      (Finset.univ.filter fun k=>v k<v (t.run v)).card=7 := by
  intro h
  cases t with
  | leaf k=>
    exact one_known_hard h3 i j hij (.leaf k) (by simp [Tree.depth]) h
  | cmp a b yes no=>
    have hy:yes.depth≤26:=by simp [Tree.depth] at hd;omega
    have hn:no.depth≤26:=by simp [Tree.depth] at hd;omega
    by_cases hab:a=b
    · apply one_known_hard h3 i j hij no hn
      intro v hv hvij
      simpa [Tree.run,hab] using h v hv hvij
    by_cases hai:a=i
    · subst a
      by_cases hbj:b=j
      · subst b
        apply one_known_hard h3 i j hij yes hy
        intro v hv hvij
        simpa [Tree.run,hvij] using h v hv hvij
      · apply h1 i j b hij hab (Ne.symm hbj) yes hy
        intro v hv hvij hvib
        simpa [Tree.run,hvib] using h v hv hvij
    by_cases hbi:b=i
    · subst b
      by_cases haj:a=j
      · subst a
        apply one_known_hard h3 i j hij no hn
        intro v hv hvij
        simpa [Tree.run,Nat.not_lt_of_ge hvij.le] using h v hv hvij
      · apply h1 i j a hij (Ne.symm hab) (Ne.symm haj) no hn
        intro v hv hvij hvia
        simpa [Tree.run,Nat.not_lt_of_ge hvia.le] using h v hv hvij
    by_cases haj:a=j
    · subst a
      apply h2 i j b hij (Ne.symm hbi) hab no hn
      intro v hv hvij hvbj
      simpa [Tree.run,Nat.not_lt_of_ge hvbj.le] using h v hv hvij
    by_cases hbj:b=j
    · subst b
      apply h2 i j a hij (Ne.symm hai) (Ne.symm hab) yes hy
      intro v hv hvij hvaj
      simpa [Tree.run,hvaj] using h v hv hvij
    · apply h3 i j a b hij hab (Ne.symm hai) (Ne.symm hbi)
        (Ne.symm haj) (Ne.symm hbj) yes hy
      intro v hv hvij hvab
      simpa [Tree.run,hvab] using h v hv hvij

theorem main_lower_bound : H1 → H2 → H3 →
    ∀ t:Tree,t.Selects8→29≤t.depth := by
  intro h1 h2 h3 t
  induction t with
  | leaf k=>
    intro hs
    exfalso
    exact one_known_hard h3 0 1 (by decide) (.leaf k) (by simp [Tree.depth])
      (fun v hv _=>hs v hv)
  | cmp i j yes no ihy ihn=>
    intro hs
    by_contra hdepth
    have hd:(Tree.cmp i j yes no).depth≤28:=by omega
    have hy:yes.depth≤27:=by simp [Tree.depth] at hd;omega
    have hn:no.depth≤27:=by simp [Tree.depth] at hd;omega
    by_cases hij:i=j
    · have hno:no.Selects8:=by
        intro v hv
        simpa [Tree.run,hij] using hs v hv
      have hh:=ihn hno
      omega
    · exact after_first_comparison h1 h2 h3 i j hij yes hy
        (fun v hv hvij=>by simpa [Tree.run,hvij] using hs v hv)

#print axioms main_lower_bound
end OMA.R_select_8th_of_16_R1

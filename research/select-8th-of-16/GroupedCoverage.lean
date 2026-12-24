import GroupedCheck
import MaskCoverageFirst
namespace SelectionProjection.Certificate

structure CoveredGroup (n : ℕ) where
  spec : GroupSpec
  reps : List (Fin n × Fin n)

def coveredGroupCheck {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (k b : ℕ) (G : CoveredGroup n) : Bool :=
  groupCheck lookup n P k b G.spec &&
  G.reps.all (fun p => decide (p.1≠p.2) && groupCovers lookup P p.1 p.2 G.spec)

theorem coveredGroupCheck_sound {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {k b : ℕ} {G : CoveredGroup n} (hp : LookupSound lookup)
    (h : coveredGroupCheck lookup P k b G=true) {i j : Fin n} (hm : (i,j)∈G.reps) :
    i≠j ∧ ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel (decode n P)) k b := by
  simp only [coveredGroupCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨hg,hr⟩:=h
  have hh:=hr (i,j) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1,groupCovers_sound hp hh.1 hg hh.2⟩

def groupedCoverageCheck {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (k b : ℕ) (groups : List (CoveredGroup n))
    (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  leafNoCheck (decode n P) k &&
  allFin n (fun i=>twinsB (decode n P) i (cls i)) &&
  groups.all (coveredGroupCheck lookup P k (b+1)) &&
  decide (coverageMask cls (groups.flatMap CoveredGroup.reps)=cover) &&
  allFin n (fun i=>allFin n (fun j=>
    if i==j || decode n P i j || decode n P j i then true
    else cover.testBit (classCode cls i j)))

theorem groupedCoverageCheck_sound {n : ℕ} {lookup : ClaimLookup}
    {P : Array ℕ} {k b : ℕ} {groups : List (CoveredGroup n)} {cls : Fin n→Fin n}
    {cover : ℕ} (hp : LookupSound lookup)
    (h : groupedCoverageCheck lookup P k b groups cls cover=true) :
    Hard (decode n P) k (b+1) := by
  simp only [groupedCoverageCheck,Bool.and_eq_true,List.all_eq_true,
    allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hg⟩,hcover⟩,hm⟩:=h
  apply noSelection_of_forbidden_first (rel (decode n P)) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : decode n P i j=false := by cases hh:decode n P i j <;> simp_all [rel]
  have h1 : decode n P j i=false := by cases hh:decode n P j i <;> simp_all [rel]
  have hh:=hm i j
  simp [hne,h0,h1] at hh
  rw [←hcover] at hh
  obtain ⟨⟨u,v⟩,hmem,he⟩:=coverageMask_has (cls:=cls) (i:=i) (j:=j)
    (xs:=groups.flatMap CoveredGroup.reps) hh
  obtain ⟨G,hG,hrep⟩:=List.mem_flatMap.mp hmem
  obtain ⟨hneq,hf⟩:=coveredGroupCheck_sound hp (hg G hG) hrep
  rcases he with he|he
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (decode n P) i u := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass u)).symm)
    have hj : Twins (decode n P) j v := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass v)).symm)
    exact twinPair_forbidden hne hneq hi hj hf
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (decode n P) i v := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass v)).symm)
    have hj : Twins (decode n P) j u := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass u)).symm)
    exact twinPair_forbidden hne hneq.symm hi hj (cmp_swap_forbidden hneq hf)

#print axioms groupedCoverageCheck_sound
end SelectionProjection.Certificate

import GroupedCoverage
namespace SelectionProjection.Certificate

def groupedCoverOnly {n : ℕ} (P : Array ℕ) (k : ℕ)
    (groups : List (CoveredGroup n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  leafNoCheck (decode n P) k &&
  allFin n (fun i=>twinsB (decode n P) i (cls i)) &&
  decide (coverageMask cls (groups.flatMap CoveredGroup.reps)=cover) &&
  allFin n (fun i=>allFin n (fun j=>
    if i==j || decode n P i j || decode n P j i then true
    else cover.testBit (classCode cls i j)))

theorem groupedSplit_sound {n : ℕ} {lookup : ClaimLookup}
    {P : Array ℕ} {k b : ℕ} {groups : List (CoveredGroup n)} {cls : Fin n→Fin n}
    {cover : ℕ} (hp : LookupSound lookup)
    (hg : groups.all (coveredGroupCheck lookup P k (b+1))=true)
    (hc : groupedCoverOnly P k groups cls cover=true) :
    Hard (decode n P) k (b+1) := by
  apply groupedCoverageCheck_sound hp (groups:=groups) (cls:=cls) (cover:=cover)
  simp only [groupedCoverageCheck,Bool.and_eq_true]
  simp only [groupedCoverOnly,Bool.and_eq_true] at hc
  exact ⟨⟨⟨⟨hc.1.1.1,hc.1.1.2⟩,hg⟩,hc.1.2⟩,hc.2⟩

theorem all_cons_true {α : Type} {p : α→Bool} {a : α} {l : List α}
    (ha : p a=true) (hl : l.all p=true) : (a::l).all p=true := by
  simp [ha,hl]

#print axioms groupedSplit_sound
end SelectionProjection.Certificate

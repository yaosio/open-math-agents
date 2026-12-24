import GroupedSplit
namespace SelectionProjection.Certificate
open Finset

def groupCutCheck (n : ℕ) (P : Array ℕ) (k b : ℕ)
    (C : PackedCut) (c : ℕ) : Bool :=
  if hn : 0<n then linearProjectionCheck (decode n P) (C.unpack hn) k b c else false

def groupRefCheck (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (C : PackedCut) (c : ℕ) (R : GeneralRef) : Bool :=
  if _hn : 0<n then
    let j:=k-(maskSet n C.d).card
    match lookup R.index with
    | none => false
    | some q =>
      decide (0<C.m ∧ q.n=C.m ∧ j<C.m ∧
        q.k=(if R.reverse then C.m-1-j else j) ∧ b-c-1≤q.b) &&
      fusedRenameCheck n C.m P q.rows C.embed R.permutation R.reverse
  else false

theorem groupCheck_factor {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {G : GroupSpec}
    (hc : groupCutCheck n P k b G.cut G.charge=true)
    (hr : groupRefCheck lookup n P k b G.cut G.charge G.ref=true) :
    groupCheck lookup n P k b G=true := by
  by_cases hn:0<n
  · simp only [groupCutCheck,groupRefCheck,groupCheck,dif_pos hn] at hc hr ⊢
    cases hq:lookup G.ref.index
    · simp [hq] at hr
    · simp only [hq,Bool.and_eq_true] at hr ⊢
      exact ⟨⟨hc,hr.1⟩,hr.2⟩
  · simp [groupCutCheck,hn] at hc

theorem coveredGroupCheck_factor {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {k b : ℕ} {G : CoveredGroup n}
    (hc : groupCutCheck n P k b G.spec.cut G.spec.charge=true)
    (hr : groupRefCheck lookup n P k b G.spec.cut G.spec.charge G.spec.ref=true)
    (hq : G.reps.all (fun p=>decide (p.1≠p.2) && groupCovers lookup P p.1 p.2 G.spec)=true) :
    coveredGroupCheck lookup P k b G=true := by
  simp only [coveredGroupCheck,Bool.and_eq_true]
  exact ⟨groupCheck_factor hc hr,hq⟩

#print axioms groupCheck_factor
#print axioms coveredGroupCheck_factor
end SelectionProjection.Certificate

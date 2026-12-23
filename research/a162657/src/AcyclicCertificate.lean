import AcyclicFrontier
namespace AcyclicCertificate
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

/-- Process a prime in a topological order. Every positive target
exponent fixes the required witness exponent; an absent prime must
be fully paid from already processed rows. No edge points backwards. -/
def StepOK (n C:ℕ) (U:Finset ℕ) (p e:ℕ):Prop :=
  p.Prime ∧ 0<e ∧ p∉U ∧
  (if v p n=0 then e≤v p C else e=v p n+v p C) ∧
  ∀q∈U,¬q∣G p (e+1)

instance (n C:ℕ) (U:Finset ℕ) (p e:ℕ) : Decidable (StepOK n C U p e):=by
  unfold StepOK
  infer_instance

inductive Completion (n:ℕ):Finset ℕ→ℕ→Prop where
| done {U C}:n.primeFactors⊆U→Completion n U C
| step {U C p e}:StepOK n C U p e→Completion n (insert p U) (C*G p (e+1))→Completion n U C

def options (n C:ℕ) (U:Finset ℕ):Finset (ℕ×ℕ):=
  (n*C).primeFactors.biUnion (fun p=>
    ((range (v p n+v p C+1)).filter (fun e=>StepOK n C U p e)).image (fun e=>(p,e)))

theorem options_complete {n C:ℕ} (hn:0<n) (hC:0<C) {U:Finset ℕ} {p e:ℕ}
    (h:StepOK n C U p e):(p,e)∈options n C U:=by
  classical
  have hE:=h.2.2.2.1
  have hcap:e≤v p n+v p C:=by
    split at hE <;> omega
  have hpos:0<v p (n*C):=by
    rw [v_mul hn hC]
    have hh:=h.2.1
    omega
  have hmem:p∈(n*C).primeFactors:=Nat.mem_primeFactors.mpr
    ⟨h.1,Nat.dvd_of_factorization_pos hpos.ne',(Nat.mul_pos hn hC).ne'⟩
  exact mem_biUnion.mpr ⟨p,hmem,mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,rfl⟩⟩

/-- A finite rejection tree: at depth zero there must be no admissible
next row, not merely a depth cutoff. Hence a true result certifies
nonexistence of every finite completion, of any size. -/
def blocked (n:ℕ):ℕ→Finset ℕ→ℕ→Bool
| 0,U,C => decide (¬n.primeFactors⊆U) && decide ((options n C U).card=0)
| k+1,U,C => decide (¬n.primeFactors⊆U) &&
  decide (∀pe∈options n C U,blocked n k (insert pe.1 U) (C*G pe.1 (pe.2+1))=true)

theorem blocked_sound {n:ℕ} (hn:0<n) (k:ℕ) {U:Finset ℕ} {C:ℕ} (hC:0<C)
    (h:blocked n k U C=true):¬Completion n U C:=by
  induction k generalizing U C with
  | zero=>
    simp only [blocked,Bool.and_eq_true,decide_eq_true_eq] at h
    intro hc
    cases hc with
    | done hd=>exact h.1 hd
    | step hs _ =>
      have hm:=options_complete hn hC hs
      have hpos:0<(options n C U).card:=card_pos.mpr ⟨_,hm⟩
      omega
  | succ k ih=>
    simp only [blocked,Bool.and_eq_true,decide_eq_true_eq] at h
    intro hc
    cases hc with
    | done hd=>exact h.1 hd
    | @step U C p e hs ht =>
      have hm:=options_complete hn hC hs
      have hh:=h.2 (p,e) hm
      exact ih (Nat.mul_pos hC (Gpos p (e+1) (by omega))) hh ht


theorem ninety_blocked : blocked 90 4 ∅ 1=true := by decide +kernel

theorem two_ten_blocked : blocked 210 4 ∅ 1=true := by decide +kernel

theorem no_acyclic_completion_90 : ¬Completion 90 ∅ 1 :=
  blocked_sound (by decide) 4 (by decide) ninety_blocked

theorem no_acyclic_completion_210 : ¬Completion 210 ∅ 1 :=
  blocked_sound (by decide) 4 (by decide) two_ten_blocked

#print axioms no_acyclic_completion_90
#print axioms no_acyclic_completion_210
end AcyclicCertificate

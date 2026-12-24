import SymmetricOpening
namespace SelectionProjection.Runnerup
-- All finite relation facts are ordinary kernel decide, not native_decide.
abbrev rel {n:ℕ} (masks : List Nat) (i j : Fin n) : Prop :=
  (masks[i.val]?.getD 0).testBit j.val = true
instance {n:ℕ} (masks:List Nat) : DecidableRel (rel (n:=n) masks) :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem close_imp {n:ℕ} (P Q : Fin n→Fin n→Prop) (x y : Fin n)
    (h : ∀i j,Q i j→P i j∨((i=x∨P i x)∧(j=y∨P y j)))
    (v:Fin n→ℕ) (hP:∀i j,P i j→v i<v j) (hxy:v x<v y):
    ∀i j,Q i j→v i<v j := by
  intro i j hij
  rcases h i j hij with h0|⟨hl,hr⟩
  · exact hP _ _ h0
  · have h1:v i≤v x:=by rcases hl with rfl|hl;exact le_rfl;exact le_of_lt (hP _ _ hl)
    have h2:v y≤v j:=by rcases hr with rfl|hr;exact le_rfl;exact le_of_lt (hP _ _ hr)
    omega

abbrev S0 : Fin 14 → Fin 14 → Prop := rel [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
abbrev S1 : Fin 14 → Fin 14 → Prop := rel [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
abbrev B1 : Fin 14 → Fin 14 → Prop := rel [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def F1Fun (i : Fin 14) : Fin 14 := ⟨([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F1 : Equiv.Perm (Fin 14) := Equiv.ofBijective F1Fun (by constructor <;> decide)
theorem step1 (h : ¬∃t:Tree 14,selectsWithin t S0 5 23) :
    ¬∃t:Tree 14,selectsWithin t S1 5 22 := by
  apply symmetric_opening_lower S0 S1 B1 0 1 (by decide) F1 5 22 _ _ _ h
  · change ∀a b,S1 a b→B1 (F1Fun a) (F1Fun b)
    decide
  · exact close_imp S0 S1 0 1 (by decide)
  · exact close_imp S0 B1 1 0 (by decide)

abbrev S2 : Fin 14 → Fin 14 → Prop := rel [2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
abbrev B2 : Fin 14 → Fin 14 → Prop := rel [2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def F2Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F2 : Equiv.Perm (Fin 14) := Equiv.ofBijective F2Fun (by constructor <;> decide)
theorem step2 (h : ¬∃t:Tree 14,selectsWithin t S1 5 22) :
    ¬∃t:Tree 14,selectsWithin t S2 5 21 := by
  apply symmetric_opening_lower S1 S2 B2 2 3 (by decide) F2 5 21 _ _ _ h
  · change ∀a b,S2 a b→B2 (F2Fun a) (F2Fun b)
    decide
  · exact close_imp S1 S2 2 3 (by decide)
  · exact close_imp S1 B2 3 2 (by decide)

abbrev S3 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
abbrev B3 : Fin 14 → Fin 14 → Prop := rel [2, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def F3Fun (i : Fin 14) : Fin 14 := ⟨([2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F3 : Equiv.Perm (Fin 14) := Equiv.ofBijective F3Fun (by constructor <;> decide)
theorem step3 (h : ¬∃t:Tree 14,selectsWithin t S2 5 21) :
    ¬∃t:Tree 14,selectsWithin t S3 5 20 := by
  apply symmetric_opening_lower S2 S3 B3 0 2 (by decide) F3 5 20 _ _ _ h
  · change ∀a b,S3 a b→B3 (F3Fun a) (F3Fun b)
    decide
  · exact close_imp S2 S3 0 2 (by decide)
  · exact close_imp S2 B3 2 0 (by decide)

abbrev S4 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]
abbrev B4 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]
def F4Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F4 : Equiv.Perm (Fin 14) := Equiv.ofBijective F4Fun (by constructor <;> decide)
theorem step4 (h : ¬∃t:Tree 14,selectsWithin t S3 5 20) :
    ¬∃t:Tree 14,selectsWithin t S4 5 19 := by
  apply symmetric_opening_lower S3 S4 B4 4 5 (by decide) F4 5 19 _ _ _ h
  · change ∀a b,S4 a b→B4 (F4Fun a) (F4Fun b)
    decide
  · exact close_imp S3 S4 4 5 (by decide)
  · exact close_imp S3 B4 5 4 (by decide)

abbrev S5 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 32, 0, 128, 0, 0, 0, 0, 0, 0, 0]
abbrev B5 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 32, 0, 0, 64, 0, 0, 0, 0, 0, 0]
def F5Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F5 : Equiv.Perm (Fin 14) := Equiv.ofBijective F5Fun (by constructor <;> decide)
theorem step5 (h : ¬∃t:Tree 14,selectsWithin t S4 5 19) :
    ¬∃t:Tree 14,selectsWithin t S5 5 18 := by
  apply symmetric_opening_lower S4 S5 B5 6 7 (by decide) F5 5 18 _ _ _ h
  · change ∀a b,S5 a b→B5 (F5Fun a) (F5Fun b)
    decide
  · exact close_imp S4 S5 6 7 (by decide)
  · exact close_imp S4 B5 7 6 (by decide)

abbrev S6 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 224, 0, 128, 0, 0, 0, 0, 0, 0, 0]
abbrev B6 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 32, 0, 176, 0, 0, 0, 0, 0, 0, 0]
def F6Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F6 : Equiv.Perm (Fin 14) := Equiv.ofBijective F6Fun (by constructor <;> decide)
theorem step6 (h : ¬∃t:Tree 14,selectsWithin t S5 5 18) :
    ¬∃t:Tree 14,selectsWithin t S6 5 17 := by
  apply symmetric_opening_lower S5 S6 B6 4 6 (by decide) F6 5 17 _ _ _ h
  · change ∀a b,S6 a b→B6 (F6Fun a) (F6Fun b)
    decide
  · exact close_imp S5 S6 4 6 (by decide)
  · exact close_imp S5 B6 6 4 (by decide)

abbrev S7 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 0, 0, 0, 0, 0, 0]
abbrev B7 : Fin 14 → Fin 14 → Prop := rel [14, 0, 8, 0, 236, 0, 140, 0, 0, 0, 0, 0, 0, 0]
def F7Fun (i : Fin 14) : Fin 14 := ⟨([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F7 : Equiv.Perm (Fin 14) := Equiv.ofBijective F7Fun (by constructor <;> decide)
theorem step7 (h : ¬∃t:Tree 14,selectsWithin t S6 5 17) :
    ¬∃t:Tree 14,selectsWithin t S7 5 16 := by
  apply symmetric_opening_lower S6 S7 B7 2 6 (by decide) F7 5 16 _ _ _ h
  · change ∀a b,S7 a b→B7 (F7Fun a) (F7Fun b)
    decide
  · exact close_imp S6 S7 2 6 (by decide)
  · exact close_imp S6 B7 6 2 (by decide)

abbrev S8 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 512, 0, 0, 0, 0, 0]
abbrev B8 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 0, 256, 0, 0, 0, 0]
def F8Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F8 : Equiv.Perm (Fin 14) := Equiv.ofBijective F8Fun (by constructor <;> decide)
theorem step8 (h : ¬∃t:Tree 14,selectsWithin t S7 5 16) :
    ¬∃t:Tree 14,selectsWithin t S8 5 15 := by
  apply symmetric_opening_lower S7 S8 B8 8 9 (by decide) F8 5 15 _ _ _ h
  · change ∀a b,S8 a b→B8 (F8Fun a) (F8Fun b)
    decide
  · exact close_imp S7 S8 8 9 (by decide)
  · exact close_imp S7 B8 9 8 (by decide)

abbrev S9 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 512, 0, 2048, 0, 0, 0]
abbrev B9 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 512, 0, 0, 1024, 0, 0]
def F9Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F9 : Equiv.Perm (Fin 14) := Equiv.ofBijective F9Fun (by constructor <;> decide)
theorem step9 (h : ¬∃t:Tree 14,selectsWithin t S8 5 15) :
    ¬∃t:Tree 14,selectsWithin t S9 5 14 := by
  apply symmetric_opening_lower S8 S9 B9 10 11 (by decide) F9 5 14 _ _ _ h
  · change ∀a b,S9 a b→B9 (F9Fun a) (F9Fun b)
    decide
  · exact close_imp S8 S9 10 11 (by decide)
  · exact close_imp S8 B9 11 10 (by decide)

abbrev S10 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 3584, 0, 2048, 0, 0, 0]
abbrev B10 : Fin 14 → Fin 14 → Prop := rel [206, 0, 200, 0, 224, 0, 128, 0, 512, 0, 2816, 0, 0, 0]
def F10Fun (i : Fin 14) : Fin 14 := ⟨([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def F10 : Equiv.Perm (Fin 14) := Equiv.ofBijective F10Fun (by constructor <;> decide)
theorem step10 (h : ¬∃t:Tree 14,selectsWithin t S9 5 14) :
    ¬∃t:Tree 14,selectsWithin t S10 5 13 := by
  apply symmetric_opening_lower S9 S10 B10 8 10 (by decide) F10 5 13 _ _ _ h
  · change ∀a b,S10 a b→B10 (F10Fun a) (F10Fun b)
    decide
  · exact close_imp S9 S10 8 10 (by decide)
  · exact close_imp S9 B10 10 8 (by decide)

abbrev Projected : Fin 14 → Fin 14 → Prop := rel [0, 0, 56, 0, 32, 0, 13184, 0, 12800, 0, 14336, 0, 8192, 0]
def FProjectedFun (i : Fin 14) : Fin 14 := ⟨([12, 13, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7] : List Nat)[i.val]?.getD 0, by
    have h : ∀j : Fin 14, ([12, 13, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7] : List Nat)[j.val]?.getD 0 < 14 := by decide
    exact h i⟩
noncomputable def FProjected : Equiv.Perm (Fin 14) := Equiv.ofBijective FProjectedFun (by constructor <;> decide)
theorem projectedHard (h:¬∃t:Tree 14,selectsWithin t S0 5 23):
    ¬∃t:Tree 14,selectsWithin t Projected 5 13 := by
  have h10:=step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 h)))))))))
  rintro ⟨t,ht⟩
  apply h10
  refine ⟨t.rename FProjected,selectsWithin_rename t FProjected Projected S10 5 13 ?_ ht⟩
  change ∀i j,Projected i j→S10 (FProjectedFun i) (FProjectedFun j)
  decide

abbrev Parent : Fin 15 → Fin 15 → Prop := rel [0, 26212, 0, 112, 0, 64, 0, 26368, 0, 25600, 0, 28672, 0, 16384, 0]
def z (i:Fin 15) : Nat := ([0, 1, 5, 2, 6, 9, 11, 3, 7, 10, 12, 4, 8, 13, 14] : List Nat)[i.val]?.getD 0

def keep (i:Fin 15) : Option (Fin 14) :=
  if h:i.val=1 then none else some ⟨if i.val=0 then 0 else i.val-1,by have hi := i.isLt; split <;> omega⟩
def embed (j:Fin 14) : Fin 15 :=
  ⟨if j.val=0 then 0 else j.val+1,by have hj := j.isLt; split <;> omega⟩
def cut : Cut 15 14 where
  D := {1}
  U := ∅
  keep := keep
  embed := embed
  disjoint := by decide
  retained := by decide
  ret := by decide
  back := by decide
  card := by decide

/-- Conditional only on the published lower bound for V6(14).
The constrained 15-key state remaining after the 15-comparison
runner-up opening cannot have a height-13 decision tree. -/
theorem runnerupHard (h:¬∃t:Tree 14,selectsWithin t S0 5 23):
    ¬∃t:Tree 15,selectsWithin t Parent 6 13 := by
  rintro ⟨t,ht⟩
  apply projectedHard h
  refine ⟨t.project cut.keep 0 (cut.fixed z),?_⟩
  have hp:=Cut.adversarial_projection cut Parent Projected t z (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 13 (by decide) (by decide)
    ∅ ∅ (by decide) (by decide) (by decide) (by decide) 0 ht
  exact hp
#print axioms runnerupHard
end SelectionProjection.Runnerup

import WordReference
namespace SelectionProjection.Certificate

def imageMaskList {n : ℕ} (f : Fin n → Fin n) : List (Fin n) → ℕ
  | [] => 0
  | j::js => imageMaskList f js ||| 2^(f j).val

theorem imageMaskList_preimage {n : ℕ} {f : Fin n → Fin n}
    {js : List (Fin n)} {i : Fin n}
    (h : (imageMaskList f js).testBit i.val = true) :
    ∃ j ∈ js, f j = i := by
  induction js with
  | nil => simp [imageMaskList] at h
  | cons x xs ih =>
    simp only [imageMaskList,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with h|h
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,he⟩
    · exact ⟨x,List.mem_cons_self,Fin.ext h⟩

def permutationMaskCheck {n : ℕ} (f : Fin n → Fin n) : Bool :=
  let M := imageMaskList f (List.finRange n)
  allFin n (fun i => M.testBit i.val)

theorem permutationMaskCheck_injective {n : ℕ} {f : Fin n → Fin n}
    (h : permutationMaskCheck f = true) : Function.Injective f := by
  have hs : Function.Surjective f := by
    intro i
    have hi := allFin_iff.mp h i
    obtain ⟨j,_,he⟩ := imageMaskList_preimage hi
    exact ⟨j,he⟩
  exact (Finite.injective_iff_surjective).mpr hs

def maskRenameCheck {n : ℕ} (P : Matrix n) (rows : Array ℕ)
    (f : Fin n → Fin n) : Bool :=
  permutationMaskCheck f &&
  allFin n (fun i =>
    let a := rowImage P i f
    decide (a &&& rows[(f i).val]! = a))

theorem maskRenameCheck_valid {n : ℕ} {P : Matrix n} {rows : Array ℕ}
    {f : Fin n → Fin n} (h : maskRenameCheck P rows f = true) :
    fastRenameCheck P (decode n rows) f = true := by
  simp only [maskRenameCheck,Bool.and_eq_true,allFin_iff] at h
  apply wordRenameCheck_valid
  simp only [wordRenameCheck,Bool.and_eq_true,allFin_iff]
  have hp := h.1
  refine ⟨?_,h.2⟩
  intro i j
  by_cases h : f i=f j
  · have hij := permutationMaskCheck_injective hp h
    simp [hij]
  · simp [h]
#print axioms maskRenameCheck_valid
end SelectionProjection.Certificate

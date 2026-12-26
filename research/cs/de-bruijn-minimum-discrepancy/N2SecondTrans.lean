import N2Latins

namespace N2SecondTrans
open CyclicLatin LatinProlong N2Latins

def swapVal {A : Type} [DecidableEq A] (a b x : A) : A :=
  if x = a then b else if x = b then a else x

theorem swap_involutive {A : Type} [DecidableEq A] (a b : A) :
    ∀ x, swapVal a b (swapVal a b x) = x := by
  intro x
  by_cases h : a=b
  · subst b
    by_cases hx : x=a <;> simp [swapVal,hx]
  · by_cases hx : x=a
    · subst x
      simp [swapVal,h,Ne.symm h]
    · by_cases hy : x=b
      · subst x
        simp [swapVal,h,Ne.symm h]
      · simp [swapVal,hx,hy]

theorem swap_bij {A : Type} [DecidableEq A] (a b : A) : LatinProlong.Bij (swapVal a b) := by
  have h := swap_involutive a b
  refine ⟨?_,?_⟩
  · intro x y he
    have H := congrArg (swapVal a b) he
    simpa [h] using H
  · intro x
    exact ⟨swapVal a b x,h x⟩

def small (m : Nat) (hm : 4 < m) (i : Nat) (hi : i ≤ 4) : Fin m := ⟨i,by omega⟩
def old {m : Nat} (a : Fin m) : Option (Option (Fin m)) := some (some a)
def e {m : Nat} : Option (Option (Fin m)) := some none
def f {m : Nat} : Option (Option (Fin m)) := none

def s0 (m : Nat) (hm : 4<m) := small m hm 0 (by decide)
def s1 (m : Nat) (hm : 4<m) := small m hm 1 (by decide)
def s2 (m : Nat) (hm : 4<m) := small m hm 2 (by decide)
def s3 (m : Nat) (hm : 4<m) := small m hm 3 (by decide)
def s4 (m : Nat) (hm : 4<m) := small m hm 4 (by decide)

def liftTwice {m : Nat} (p : Fin m → Fin m) : Option (Option (Fin m)) → Option (Option (Fin m)) :=
  lift (lift p)

def colMap {m : Nat} (hm : 4 < m) : Option (Option (Fin m)) → Option (Option (Fin m)) :=
  fun x => swapVal (old (s3 m hm)) e (swapVal (old (s2 m hm)) (old (s4 m hm))
    (liftTwice (fun a => a+s2 m hm) x))

def valueMap {m : Nat} (hm : 4 < m) : Option (Option (Fin m)) → Option (Option (Fin m)) :=
  fun x => swapVal (old (s3 m hm)) e (swapVal (old (s1 m hm)) (old (s2 m hm))
    (liftTwice (fun a => a+s1 m hm) x))

theorem colMap_bij {m : Nat} (hm : 4 < m) : LatinProlong.Bij (colMap hm) := by
  unfold colMap
  exact comp_bij (fun x => swapVal (old (s2 m hm)) (old (s4 m hm)) (liftTwice (fun a => a+s2 m hm) x)) (swapVal (old (s3 m hm)) e)
    (comp_bij (liftTwice (fun a => a+s2 m hm)) (swapVal (old (s2 m hm)) (old (s4 m hm)))
      (lift_bij _ (lift_bij _ (latin_add_col (s2 m hm)))) (swap_bij _ _)) (swap_bij _ _)

theorem valueMap_bij {m : Nat} (hm : 4 < m) : LatinProlong.Bij (valueMap hm) := by
  unfold valueMap
  exact comp_bij (fun x => swapVal (old (s1 m hm)) (old (s2 m hm)) (liftTwice (fun a => a+s1 m hm) x)) (swapVal (old (s3 m hm)) e)
    (comp_bij (liftTwice (fun a => a+s1 m hm)) (swapVal (old (s1 m hm)) (old (s2 m hm)))
      (lift_bij _ (lift_bij _ (latin_add_col (s1 m hm)))) (swap_bij _ _)) (swap_bij _ _)

-- Arithmetic for bounded additions in the five special residues.
theorem small_add {m : Nat} (hm : 4<m) (a b : Nat) (h : a+b≤4) :
    small m hm a (by omega) + small m hm b (by omega) = small m hm (a+b) h := by
  apply Fin.ext
  simp [Fin.val_add,small,Nat.mod_eq_of_lt (show a+b<m by omega)]

theorem half_two {m : Nat} (ho : m%2=1) (hm : 4<m) :
    half ho (s2 m hm) = s1 m hm := by
  apply double_inj ho
  change half ho (s2 m hm) + half ho (s2 m hm) = s1 m hm + s1 m hm
  rw [double_half]
  exact (small_add hm 1 1 (by decide)).symm

theorem first_width {m : Nat} (ho : m%2=1) (a b : Fin m) (h : b≠a) :
    first ho (some a) (some b) = some (base ho a b) := by
  simp [first,prolong,h]

theorem second_old_generic {m : Nat} (ho : m%2=1) (hm : 4<m) (a : Fin m) :
    second ho (by omega : 1<m) (old a) (old (a+s2 m hm)) =
      old (a+s1 m hm) := by
  have neq1 : a+s2 m hm ≠ a+one m (by omega) := by
    intro H
    have E := (latin_add_row a).1 H
    have V := congrArg Fin.val E
    simp [s2,small,one] at V
  have neq2 : a+s2 m hm ≠ a := by
    intro H
    have E := (latin_add_row a).1 (H.trans (add_zero (by omega : 1<m) a).symm)
    have V := congrArg Fin.val E
    simp [s2,small,zero] at V
  simp [second,prolong,shift,lift,old,first,neq1,neq2,base,shifted_transversal_values,half_two ho hm]


theorem s0_add_s2 {m : Nat} (hm : 4<m) : s0 m hm+s2 m hm=s2 m hm :=
  small_add hm 0 2 (by decide)
theorem s1_add_s2 {m : Nat} (hm : 4<m) : s1 m hm+s2 m hm=s3 m hm :=
  small_add hm 1 2 (by decide)
theorem s2_add_s2 {m : Nat} (hm : 4<m) : s2 m hm+s2 m hm=s4 m hm :=
  small_add hm 2 2 (by decide)
theorem s0_add_s1 {m : Nat} (hm : 4<m) : s0 m hm+s1 m hm=s1 m hm :=
  small_add hm 0 1 (by decide)
theorem s1_add_s1 {m : Nat} (hm : 4<m) : s1 m hm+s1 m hm=s2 m hm :=
  small_add hm 1 1 (by decide)
theorem s2_add_s1 {m : Nat} (hm : 4<m) : s2 m hm+s1 m hm=s3 m hm :=
  small_add hm 2 1 (by decide)

@[simp] theorem small_eq_iff {m : Nat} (hm : 4<m) (a b : Nat) (ha : a≤4) (hb : b≤4) :
    small m hm a ha = small m hm b hb ↔ a=b := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h; subst b; rfl

theorem half_four {m : Nat} (ho : m%2=1) (hm : 4<m) :
    half ho (s4 m hm) = s2 m hm := by
  apply double_inj ho
  change half ho (s4 m hm) + half ho (s4 m hm) = s2 m hm + s2 m hm
  rw [double_half,s2_add_s2]

theorem second_transversal_values {m : Nat} (ho : m%2=1) (hm : 4<m) :
    ∀ x, second ho (by omega : 1<m) x (colMap hm x) = valueMap hm x := by
  intro x
  cases x with
  | none => rfl
  | some x =>
    cases x with
    | none =>
      simp [colMap,valueMap,liftTwice,lift,swapVal,old,e,second,prolong,shift,unshift,first,base,s0,s1,s2,s3,s4,small,idempotent_diag]
    | some a =>
      by_cases A0 : a = s0 m hm
      · subst a
        simp only [colMap,valueMap,liftTwice,lift]
        rw [s0_add_s2,s0_add_s1]
        simp [swapVal,old,e,s0,s1,s2,s3,s4]
        have hh : s0 m hm + one m (by omega) = s1 m hm := s0_add_s1 hm
        simp only [second,prolong,shift,lift,Option.some.injEq]
        change (if s4 m hm = s0 m hm + one m (by omega) then none else some (first ho (some (s0 m hm)) (some (s4 m hm)))) = old (s2 m hm)
        rw [hh]
        simp [s0,s1,s2,s4,small_eq_iff,first,prolong,old,base]
        change half ho (s0 m hm+s4 m hm) = s2 m hm
        rw [show s0 m hm+s4 m hm=s4 m hm from small_add hm 0 4 (by decide)]
        exact half_four ho hm
      · by_cases A1 : a = s1 m hm
        · subst a
          simp only [colMap,valueMap,liftTwice,lift]
          rw [s1_add_s2,s1_add_s1]
          simp [swapVal,old,e,s0,s1,s2,s3,s4]
          simp [second,prolong,shift,lift,first,base,idempotent_diag]
        · by_cases A2 : a = s2 m hm
          · subst a
            simp only [colMap,valueMap,liftTwice,lift]
            rw [s2_add_s2,s2_add_s1]
            simp [swapVal,old,e,s0,s1,s2,s3,s4]
            have hh : s2 m hm + one m (by omega) = s3 m hm := s2_add_s1 hm
            simp only [second,prolong,shift,lift,Option.some.injEq]
            change (if s2 m hm = s2 m hm + one m (by omega) then none else some (first ho (some (s2 m hm)) (some (s2 m hm)))) = e
            rw [hh]
            simp [s2,s3,first,prolong,e]
          · have N2 : a+s2 m hm≠s2 m hm := by
              intro h; apply A0; exact (latin_add_col (s2 m hm)).1 (h.trans (s0_add_s2 hm).symm)
            have N3 : a+s2 m hm≠s3 m hm := by
              intro h; apply A1; exact (latin_add_col (s2 m hm)).1 (h.trans (s1_add_s2 hm).symm)
            have N4 : a+s2 m hm≠s4 m hm := by
              intro h; apply A2; exact (latin_add_col (s2 m hm)).1 (h.trans (s2_add_s2 hm).symm)
            have M1 : a+s1 m hm≠s1 m hm := by
              intro h; apply A0; exact (latin_add_col (s1 m hm)).1 (h.trans (s0_add_s1 hm).symm)
            have M2 : a+s1 m hm≠s2 m hm := by
              intro h; apply A1; exact (latin_add_col (s1 m hm)).1 (h.trans (s1_add_s1 hm).symm)
            have M3 : a+s1 m hm≠s3 m hm := by
              intro h; apply A2; exact (latin_add_col (s1 m hm)).1 (h.trans (s2_add_s1 hm).symm)
            simpa [colMap,valueMap,liftTwice,lift,swapVal,old,e,N2,N3,N4,M1,M2,M3]
              using second_old_generic ho hm a

theorem second_transversal {m : Nat} (ho : m%2=1) (hm : 4<m) :
    LatinProlong.Bij (fun x => second ho (by omega : 1<m) x (colMap hm x)) := by
  have he : (fun x => second ho (by omega : 1<m) x (colMap hm x)) = valueMap hm := by
    funext x
    exact second_transversal_values ho hm x
  rw [he]
  exact valueMap_bij hm

end N2SecondTrans

#print axioms N2SecondTrans.colMap_bij
#print axioms N2SecondTrans.second_transversal

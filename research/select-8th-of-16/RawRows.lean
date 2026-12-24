import WordMasks
import GeneralReference
namespace SelectionProjection.Certificate

def allNat (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

theorem allNat_iff {n : ℕ} {f : ℕ → Bool} :
    allNat n f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [allNat,List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

def mkRows (n : ℕ) (f : ℕ → ℕ) : Array ℕ := ((List.range n).map f).toArray

theorem mkRows_get {n : ℕ} (f : ℕ → ℕ) (i : Fin n) :
    (mkRows n f)[i.val]! = f i.val := by
  have hi : i.val < (mkRows n f).size := by simpa [mkRows] using i.isLt
  rw [getElem!_pos (mkRows n f) i.val hi]
  simp [mkRows]

def maskList (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | i::is => if f i then maskList f is ||| 2^i else maskList f is

theorem maskList_bit (f : ℕ → Bool) (js : List ℕ) (j : ℕ) :
    (maskList f js).testBit j = (if j ∈ js then f j else false) := by
  induction js with
  | nil => simp [maskList]
  | cons i is ih =>
    by_cases h : i=j
    · subst i
      cases hf : f j <;> simp [maskList,hf,Nat.testBit_or,Nat.testBit_two_pow,ih]
    · cases hf : f i <;> simp [maskList,hf,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,h,Ne.symm h]

def maskRange (n : ℕ) (f : ℕ → Bool) : ℕ := maskList f (List.range n)

theorem maskRange_bit {n : ℕ} (f : ℕ → Bool) (i : Fin n) :
    (maskRange n f).testBit i.val = f i.val := by
  rw [maskRange,maskList_bit]
  simp [i.isLt]

def rawSingleEdgeRows (n : ℕ) (rows : Array ℕ) (x y : ℕ) : Array ℕ :=
  mkRows n (fun i => if i=x then rows[i]! ||| 2^y else rows[i]!)

theorem rawSingleEdgeRows_eq {n : ℕ} (rows : Array ℕ) (x y : Fin n) :
    decode n (rawSingleEdgeRows n rows x.val y.val) =
      fun i j => decode n rows i j || (i == x && j == y) := by
  funext i j
  unfold decode rawSingleEdgeRows
  rw [mkRows_get]
  by_cases h : i=x
  · subst i
    have hj : (j == y) = decide (y.val=j.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact ⟨fun h => congrArg Fin.val h.symm,fun h => Fin.ext h.symm⟩
    simp [Nat.testBit_or,Nat.testBit_two_pow,hj]
  · have hv : i.val ≠ x.val := fun he => h (Fin.ext he)
    simp [hv,h]

def rawAddEdgeRows (n : ℕ) (rows : Array ℕ) (x y : ℕ) : Array ℕ :=
  mkRows n (fun i => if i == x || (rows[i]!).testBit x then
    rows[i]! ||| (rows[y]! ||| 2^y) else rows[i]!)

theorem rawAddEdgeRows_eq {n : ℕ} (rows : Array ℕ) (x y : Fin n) :
    decode n (rawAddEdgeRows n rows x.val y.val) = addEdge (decode n rows) x y := by
  funext i j
  unfold decode rawAddEdgeRows addEdge
  rw [mkRows_get]
  have hi : (i.val == x.val) = (i == x) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  have hj : decide (y.val=j.val) = (j == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
  rw [hi]
  cases h : (i == x || (rows[i.val]!).testBit x.val)
  · simp [h]
  · simp [h,Nat.testBit_or,Nat.testBit_two_pow,hj,Bool.or_comm,Bool.or_left_comm]

def rawTransposeRows (n : ℕ) (rows : Array ℕ) : Array ℕ :=
  mkRows n (fun i => maskRange n (fun j => (rows[j]!).testBit i))

theorem rawTransposeRows_eq {n : ℕ} (rows : Array ℕ) :
    decode n (rawTransposeRows n rows) = dual (decode n rows) := by
  funext i j
  unfold decode rawTransposeRows dual
  rw [mkRows_get,maskRange_bit]

def rawInducedRows (n m : ℕ) (rows embed : Array ℕ) : Array ℕ :=
  mkRows m (fun i => maskRange m (fun j =>
    (rows[embed[i]!%n]!).testBit (embed[j]!%n)))

theorem rawInducedRows_eq {n : ℕ} (rows : Array ℕ) (C : PackedCut) (hn : 0<n) :
    decode C.m (rawInducedRows n C.m rows C.embed) = (C.unpack hn).induced (decode n rows) := by
  funext i j
  unfold decode rawInducedRows
  rw [mkRows_get,maskRange_bit]
  rfl

#print axioms rawInducedRows_eq
#print axioms rawAddEdgeRows_eq
end SelectionProjection.Certificate

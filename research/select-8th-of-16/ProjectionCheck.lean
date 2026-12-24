import KeyWitness
import RankReduction
namespace SelectionProjection.Certificate
open Finset

structure CutData (n m : ℕ) where
  d : ℕ
  u : ℕ
  keep : Fin n → Option (Fin m)
  embed : Fin m → Fin n
  z : Fin n → Fin n

def CutData.valid {n m : ℕ} (C : CutData n m) : Prop :=
  Disjoint (maskSet n C.d) (maskSet n C.u) ∧
  (∀ i, C.keep i ≠ none ↔ i ∉ maskSet n C.d ∧ i ∉ maskSet n C.u) ∧
  (∀ j, C.keep (C.embed j) = some j) ∧
  (∀ i j, C.keep i = some j → C.embed j = i) ∧
  (maskSet n C.d).card + m + (maskSet n C.u).card = n

instance {n m : ℕ} (C : CutData n m) : Decidable C.valid := by
  unfold CutData.valid
  infer_instance

def CutData.toCut {n m : ℕ} (C : CutData n m) (h : C.valid) : Cut n m where
  D := maskSet n C.d
  U := maskSet n C.u
  keep := C.keep
  embed := C.embed
  disjoint := h.1
  retained := h.2.1
  ret := h.2.2.1
  back := h.2.2.2.1
  card := h.2.2.2.2

def CutData.induced {n m : ℕ} (P : Matrix n) (C : CutData n m) : Matrix m :=
  fun i j => P (C.embed i) (C.embed j)

def CutData.X {n m : ℕ} (C : CutData n m) (P : Matrix n) : Finset (Fin n) :=
  (maskSet n C.d).filter fun x => ∀ y, P x y = true → y ∈ maskSet n C.u

def CutData.Y {n m : ℕ} (C : CutData n m) (P : Matrix n) : Finset (Fin n) :=
  (maskSet n C.u).filter fun x => ∀ y, P y x = true → y ∈ maskSet n C.d

def projectionCheck {n m : ℕ} (P : Matrix n) (C : CutData n m) (k b c : ℕ) : Bool :=
  decide (C.valid ∧ Function.Injective C.z ∧
    (∀ i j, P i j = true → C.z i < C.z j) ∧
    (∀ i j, P i j = true → j ∈ maskSet n C.d → i ∈ maskSet n C.d) ∧
    (∀ i j, P i j = true → i ∈ maskSet n C.u → j ∈ maskSet n C.u) ∧
    (maskSet n C.d).card ≤ k ∧ k < (maskSet n C.d).card + m ∧
    c ≤ (C.X P).card + (C.Y P).card ∧ c ≤ b)

theorem projectionCheck_sound {n m : ℕ} {P : Matrix n}
    {C : CutData n m} {k b c : ℕ}
    (h : projectionCheck P C k b c = true)
    (hc : Hard (C.induced P) (k-(maskSet n C.d).card) (b-c)) :
    Hard P k b := by
  obtain ⟨hV,hz,hzP,hD,hU,hk,hkm,hcxy,hcb⟩ := of_decide_eq_true h
  let K := C.toCut hV
  let z : Fin n → ℕ := fun i => (C.z i).val
  have hzi : Function.Injective z := fun a b h => hz (Fin.ext h)
  have hzp : ∀ i j, rel P i j → z i < z j := hzP
  have hX : C.X P ⊆ K.D := Finset.filter_subset _ _
  have hY : C.Y P ⊆ K.U := Finset.filter_subset _ _
  have hXL : ∀ x ∈ C.X P, ∀ y, rel P x y → y ∈ K.U :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hYU : ∀ x ∈ C.Y P, ∀ y, rel P y x → y ∈ K.D :=
    fun x hx => (Finset.mem_filter.mp hx).2
  let f : Fin m := ⟨0, by omega⟩
  rintro ⟨t,ht⟩
  have hproj := K.adversarial_projection (rel P) (rel (C.induced P)) t z hzi hzp
    hD hU (fun _ _ hp => hp) k b hk hkm (C.X P) (C.Y P) hX hY hXL hYU f ht
  apply hc
  refine ⟨t.project K.keep f (K.fixed z),?_⟩
  intro v hv hp
  obtain ⟨hr,hcost⟩ := hproj v hv hp
  constructor
  · exact hr
  · exact hcost.trans (Nat.sub_le_sub_left hcxy b)

#print axioms projectionCheck_sound
end SelectionProjection.Certificate

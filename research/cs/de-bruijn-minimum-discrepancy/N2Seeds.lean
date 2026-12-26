import Lean

namespace N2Seeds

-- Concrete certificates only. Infinite construction is documented separately.
def pairs (p : List Nat) : List (Nat × Nat) := p.zip p.tail

def labels (k : Nat) : List Nat := List.range k

def rowOK (k : Nat) (p : List Nat) : Bool :=
  p.length == k && (labels k).all (fun i => p.contains i)

def edgeOK (k : Nat) (P : List (List Nat)) : Bool :=
  let E := P.flatMap pairs
  E.length == k*(k-1) &&
  (labels k).all (fun a => (labels k).all (fun b => a == b || E.contains (a,b)))

def endpoint (P : List (List Nat)) (i : Nat) : Nat :=
  match P.find? (fun p => p.head? == some i) with
  | none => 999999
  | some p => p.getLastD 999999

def walk (P : List (List Nat)) (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s :: walk P (endpoint P s) n

def arrayOK (k : Nat) (P : List (List Nat)) : Bool :=
  P.length == k && P.all (rowOK k) && edgeOK k P &&
  (labels k).all (fun s => P.any (fun p => p.head? == some s)) &&
  (labels k).all (fun s => P.any (fun p => p.getLast? == some s))

def cyclicOK (k : Nat) (P : List (List Nat)) : Bool :=
  arrayOK k P && (labels k).all (fun i => (walk P 0 k).contains i) &&
  endpoint P ((walk P 0 k).getLastD 999999) == 0

def parityOK (k : Nat) (P : List (List Nat)) : Bool :=
  arrayOK k P &&
  let f := List.range k |>.map (endpoint P)
  let inversions := (List.range k).foldl (fun z i =>
    z + (List.range k).foldl (fun z j =>
      z + (if i < j && f[i]! > f[j]! then 1 else 0)) 0) 0
  inversions % 2 == 0

def wordOK (k : Nat) (w : List Nat) : Bool :=
  let E := w.zip (w.tail ++ w.take 1)
  w.length == k*k &&
  (labels k).all (fun a => (labels k).all (fun b => E.contains (a,b))) &&
  (labels k).all (fun a => (labels k).all (fun b =>
    let ds := (List.range (w.length+1)).map (fun i =>
      (Int.ofNat ((w.take i).count a)) - Int.ofNat ((w.take i).count b))
    ds.all (fun x => ds.all (fun y => decide (x-y ≤ 2)))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
def seed6 : List (List Nat) := [[0, 2, 3, 5, 4, 1], [1, 0, 4, 5, 3, 2], [2, 5, 0, 1, 4, 3], [3, 0, 5, 1, 2, 4], [4, 2, 0, 3, 1, 5], [5, 2, 1, 3, 4, 0]]
theorem seed6_ok : cyclicOK 6 seed6 = true := by decide
def seed7 : List (List Nat) := [[0, 2, 3, 5, 4, 6, 1], [1, 0, 4, 5, 3, 6, 2], [2, 5, 6, 0, 1, 4, 3], [3, 0, 5, 1, 2, 6, 4], [4, 2, 0, 3, 1, 6, 5], [5, 2, 1, 3, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0]]
theorem seed7_ok : cyclicOK 7 seed7 = true := by decide
def seed8 : List (List Nat) := [[0, 2, 3, 5, 4, 6, 7, 1], [1, 0, 4, 7, 5, 3, 6, 2], [2, 5, 7, 6, 0, 1, 4, 3], [3, 0, 5, 1, 7, 2, 6, 4], [4, 2, 7, 0, 3, 1, 6, 5], [5, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0]]
theorem seed8_ok : cyclicOK 8 seed8 = true := by decide
def seed9 : List (List Nat) := [[0, 2, 3, 5, 4, 8, 6, 7, 1], [1, 0, 4, 7, 8, 5, 3, 6, 2], [2, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 4], [4, 2, 7, 0, 3, 8, 1, 6, 5], [5, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0, 8], [8, 3, 1, 7, 5, 2, 4, 6, 0]]
theorem seed9_ok : cyclicOK 9 seed9 = true := by decide
def seed10 : List (List Nat) := [[0, 2, 3, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8], [8, 3, 9, 1, 7, 5, 2, 4, 6, 0], [9, 0, 3, 1, 2, 5, 8, 6, 4, 7]]
theorem seed10_ok : cyclicOK 10 seed10 = true := by decide
def seed11 : List (List Nat) := [[0, 2, 3, 10, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 10, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 10, 3], [3, 0, 5, 10, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 10, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 10, 4, 0, 6], [6, 3, 2, 10, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8, 10], [8, 3, 9, 1, 7, 5, 2, 4, 6, 10, 0], [9, 0, 3, 1, 10, 2, 5, 8, 6, 4, 7], [10, 6, 0, 9, 7, 4, 3, 5, 1, 2, 8]]
theorem seed11_ok : cyclicOK 11 seed11 = true := by decide
def even6 : List (List Nat) := [[5, 0, 1, 2, 4, 3], [0, 3, 4, 2, 1, 5], [3, 2, 5, 1, 4, 0], [1, 3, 5, 2, 0, 4], [4, 5, 3, 1, 0, 2], [2, 3, 0, 5, 4, 1]]
theorem even6_ok : parityOK 6 even6 = true := by decide
def even10 : List (List Nat) := [[1, 2, 4, 3, 7, 8, 5, 6, 0, 9], [3, 8, 6, 7, 4, 2, 5, 1, 9, 0], [0, 3, 2, 9, 1, 8, 4, 6, 5, 7], [4, 0, 7, 6, 1, 5, 8, 3, 9, 2], [8, 2, 7, 0, 5, 4, 9, 3, 1, 6], [5, 9, 4, 8, 7, 1, 0, 2, 6, 3], [6, 8, 9, 5, 2, 1, 7, 3, 0, 4], [7, 9, 6, 2, 3, 4, 5, 0, 8, 1], [9, 7, 2, 8, 0, 6, 4, 1, 3, 5], [2, 0, 1, 4, 7, 5, 3, 6, 9, 8]]
theorem even10_ok : parityOK 10 even10 = true := by decide
def w5 : List Nat := [0, 4, 4, 2, 3, 1, 1, 0, 2, 4, 3, 3, 2, 0, 1, 4, 0, 3, 4, 1, 2, 2, 1, 3, 0]
theorem w5_ok : wordOK 5 w5 = true := by decide
end N2Seeds
#print axioms N2Seeds.seed6_ok
#print axioms N2Seeds.seed7_ok
#print axioms N2Seeds.seed8_ok
#print axioms N2Seeds.seed9_ok
#print axioms N2Seeds.seed10_ok
#print axioms N2Seeds.seed11_ok
#print axioms N2Seeds.even6_ok
#print axioms N2Seeds.even10_ok
#print axioms N2Seeds.w5_ok

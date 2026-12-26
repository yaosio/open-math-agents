import SystemBridge
namespace SeedsSystem
open PathDouble CycleSplice LatinProlong IsoCore SystemBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows6 : List (List (Fin 6)) := [[0, 2, 3, 5, 4, 1], [1, 0, 4, 5, 3, 2], [2, 5, 0, 1, 4, 3], [3, 0, 5, 1, 2, 4], [4, 2, 0, 3, 1, 5], [5, 2, 1, 3, 4, 0]]
def row6 (a:Fin 6):List (Fin 6) := rows6.getD a.val []
def end6 (a:Fin 6):Fin 6 := (row6 a).getLastD 0

def sys6 : System (Fin 6) where
  row:=row6
  finish:=end6
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def cfun6 (a:Fin 6):Fin 6 := cyc6.getD a.val 0
theorem cb6: Bij cfun6 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed6_cyclic : Cyclic 6 (by decide) sys6.finish := by
  refine ⟨ofBij cfun6 cb6,?_⟩
  change ∀ i, end6 (cfun6 i) = cfun6 (CyclicOrder.next (by decide : 1<6) i)
  decide


def rows7 : List (List (Fin 7)) := [[0, 2, 3, 5, 4, 6, 1], [1, 0, 4, 5, 3, 6, 2], [2, 5, 6, 0, 1, 4, 3], [3, 0, 5, 1, 2, 6, 4], [4, 2, 0, 3, 1, 6, 5], [5, 2, 1, 3, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0]]
def row7 (a:Fin 7):List (Fin 7) := rows7.getD a.val []
def end7 (a:Fin 7):Fin 7 := (row7 a).getLastD 0

def sys7 : System (Fin 7) where
  row:=row7
  finish:=end7
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
def cfun7 (a:Fin 7):Fin 7 := cyc7.getD a.val 0
theorem cb7: Bij cfun7 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed7_cyclic : Cyclic 7 (by decide) sys7.finish := by
  refine ⟨ofBij cfun7 cb7,?_⟩
  change ∀ i, end7 (cfun7 i) = cfun7 (CyclicOrder.next (by decide : 1<7) i)
  decide


def rows8 : List (List (Fin 8)) := [[0, 2, 3, 5, 4, 6, 7, 1], [1, 0, 4, 7, 5, 3, 6, 2], [2, 5, 7, 6, 0, 1, 4, 3], [3, 0, 5, 1, 7, 2, 6, 4], [4, 2, 7, 0, 3, 1, 6, 5], [5, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0]]
def row8 (a:Fin 8):List (Fin 8) := rows8.getD a.val []
def end8 (a:Fin 8):Fin 8 := (row8 a).getLastD 0

def sys8 : System (Fin 8) where
  row:=row8
  finish:=end8
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
def cfun8 (a:Fin 8):Fin 8 := cyc8.getD a.val 0
theorem cb8: Bij cfun8 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed8_cyclic : Cyclic 8 (by decide) sys8.finish := by
  refine ⟨ofBij cfun8 cb8,?_⟩
  change ∀ i, end8 (cfun8 i) = cfun8 (CyclicOrder.next (by decide : 1<8) i)
  decide


def rows9 : List (List (Fin 9)) := [[0, 2, 3, 5, 4, 8, 6, 7, 1], [1, 0, 4, 7, 8, 5, 3, 6, 2], [2, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 4], [4, 2, 7, 0, 3, 8, 1, 6, 5], [5, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0, 8], [8, 3, 1, 7, 5, 2, 4, 6, 0]]
def row9 (a:Fin 9):List (Fin 9) := rows9.getD a.val []
def end9 (a:Fin 9):Fin 9 := (row9 a).getLastD 0

def sys9 : System (Fin 9) where
  row:=row9
  finish:=end9
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc9 : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def cfun9 (a:Fin 9):Fin 9 := cyc9.getD a.val 0
theorem cb9: Bij cfun9 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed9_cyclic : Cyclic 9 (by decide) sys9.finish := by
  refine ⟨ofBij cfun9 cb9,?_⟩
  change ∀ i, end9 (cfun9 i) = cfun9 (CyclicOrder.next (by decide : 1<9) i)
  decide


def rows10 : List (List (Fin 10)) := [[0, 2, 3, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8], [8, 3, 9, 1, 7, 5, 2, 4, 6, 0], [9, 0, 3, 1, 2, 5, 8, 6, 4, 7]]
def row10 (a:Fin 10):List (Fin 10) := rows10.getD a.val []
def end10 (a:Fin 10):Fin 10 := (row10 a).getLastD 0

def sys10 : System (Fin 10) where
  row:=row10
  finish:=end10
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 9, 7, 8]
def cfun10 (a:Fin 10):Fin 10 := cyc10.getD a.val 0
theorem cb10: Bij cfun10 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed10_cyclic : Cyclic 10 (by decide) sys10.finish := by
  refine ⟨ofBij cfun10 cb10,?_⟩
  change ∀ i, end10 (cfun10 i) = cfun10 (CyclicOrder.next (by decide : 1<10) i)
  decide


def rows11 : List (List (Fin 11)) := [[0, 2, 3, 10, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 10, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 10, 3], [3, 0, 5, 10, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 10, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 10, 4, 0, 6], [6, 3, 2, 10, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8, 10], [8, 3, 9, 1, 7, 5, 2, 4, 6, 10, 0], [9, 0, 3, 1, 10, 2, 5, 8, 6, 4, 7], [10, 6, 0, 9, 7, 4, 3, 5, 1, 2, 8]]
def row11 (a:Fin 11):List (Fin 11) := rows11.getD a.val []
def end11 (a:Fin 11):Fin 11 := (row11 a).getLastD 0

def sys11 : System (Fin 11) where
  row:=row11
  finish:=end11
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

def cyc11 : List (Fin 11) := [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]
def cfun11 (a:Fin 11):Fin 11 := cyc11.getD a.val 0
theorem cb11: Bij cfun11 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed11_cyclic : Cyclic 11 (by decide) sys11.finish := by
  refine ⟨ofBij cfun11 cb11,?_⟩
  change ∀ i, end11 (cfun11 i) = cfun11 (CyclicOrder.next (by decide : 1<11) i)
  decide


def erows6 : List (List (Fin 6)) := [[0, 3, 4, 2, 1, 5], [1, 3, 5, 2, 0, 4], [2, 3, 0, 5, 4, 1], [3, 2, 5, 1, 4, 0], [4, 5, 3, 1, 0, 2], [5, 0, 1, 2, 4, 3]]
def erow6 (a:Fin 6):List (Fin 6) := erows6.getD a.val []
def eend6 (a:Fin 6):Fin 6 := (erow6 a).getLastD 0
def esys6 : System (Fin 6) where
  row:=erow6
  finish:=eend6
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide


def erows10 : List (List (Fin 10)) := [[0, 3, 2, 9, 1, 8, 4, 6, 5, 7], [1, 2, 4, 3, 7, 8, 5, 6, 0, 9], [2, 0, 1, 4, 7, 5, 3, 6, 9, 8], [3, 8, 6, 7, 4, 2, 5, 1, 9, 0], [4, 0, 7, 6, 1, 5, 8, 3, 9, 2], [5, 9, 4, 8, 7, 1, 0, 2, 6, 3], [6, 8, 9, 5, 2, 1, 7, 3, 0, 4], [7, 9, 6, 2, 3, 4, 5, 0, 8, 1], [8, 2, 7, 0, 5, 4, 9, 3, 1, 6], [9, 7, 2, 8, 0, 6, 4, 1, 3, 5]]
def erow10 (a:Fin 10):List (Fin 10) := erows10.getD a.val []
def eend10 (a:Fin 10):Fin 10 := (erow10 a).getLastD 0
def esys10 : System (Fin 10) where
  row:=erow10
  finish:=eend10
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold Unique; decide

end SeedsSystem
#print axioms SeedsSystem.seed6_cyclic
#print axioms SeedsSystem.seed7_cyclic
#print axioms SeedsSystem.seed8_cyclic
#print axioms SeedsSystem.seed9_cyclic
#print axioms SeedsSystem.seed10_cyclic
#print axioms SeedsSystem.seed11_cyclic
#print axioms SeedsSystem.esys6
#print axioms SeedsSystem.esys10

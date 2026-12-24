import FastBool
open SelectionProjection.Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def empty8 : Matrix 8 := fun _ _ => false
example : fastKeyCheck empty8 3 6 7 3 = true := by decide
def empty16 : Matrix 16 := fun _ _ => false
example : fastKeyCheck empty16 7 14 127 7 = true := by decide

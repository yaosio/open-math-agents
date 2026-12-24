import StaticBoundBridge
open SelectionProjection.Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def empty8 : Matrix 8 := fun _ _ => false
example : staticCheck empty8 3 9 = true := by decide
#print axioms staticCheck_sound

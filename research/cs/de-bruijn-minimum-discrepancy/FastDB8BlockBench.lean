import FastDB8Data
import FastBalance
open FastDB8 FastBalance ChunkedRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
theorem bench : checkRange (checkBlock 1024 8 5 w pd ld) 384 16=true := by decide
#print axioms bench

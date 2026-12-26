import FastWindowCheck
import ChunkedDB8Bench
open ChunkedDB8Bench FastWindowCheck ChunkedRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
theorem bench : checkRange (invCheck 8 1024 w inv) 32768 1024=true := by decide
#print axioms bench

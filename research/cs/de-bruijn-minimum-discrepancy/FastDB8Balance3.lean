import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_384_16 : checkRange balance 384 16=true := by decide
theorem balance_400_16 : checkRange balance 400 16=true := by decide
theorem balance_384_32 : checkRange balance 384 32=true := checkRange_split balance 384 16 16 balance_384_16 balance_400_16
theorem balance_416_16 : checkRange balance 416 16=true := by decide
theorem balance_432_16 : checkRange balance 432 16=true := by decide
theorem balance_416_32 : checkRange balance 416 32=true := checkRange_split balance 416 16 16 balance_416_16 balance_432_16
theorem balance_384_64 : checkRange balance 384 64=true := checkRange_split balance 384 32 32 balance_384_32 balance_416_32
theorem balance_448_16 : checkRange balance 448 16=true := by decide
theorem balance_464_16 : checkRange balance 464 16=true := by decide
theorem balance_448_32 : checkRange balance 448 32=true := checkRange_split balance 448 16 16 balance_448_16 balance_464_16
theorem balance_480_16 : checkRange balance 480 16=true := by decide
theorem balance_496_16 : checkRange balance 496 16=true := by decide
theorem balance_480_32 : checkRange balance 480 32=true := checkRange_split balance 480 16 16 balance_480_16 balance_496_16
theorem balance_448_64 : checkRange balance 448 64=true := checkRange_split balance 448 32 32 balance_448_32 balance_480_32
theorem balance_384_128 : checkRange balance 384 128=true := checkRange_split balance 384 64 64 balance_384_64 balance_448_64
#print axioms balance_384_128
end FastDB8

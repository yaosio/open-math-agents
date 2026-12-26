import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_16384_1024 : checkRange inverse 16384 1024=true := by decide
theorem inverse_17408_1024 : checkRange inverse 17408 1024=true := by decide
theorem inverse_16384_2048 : checkRange inverse 16384 2048=true := checkRange_split inverse 16384 1024 1024 inverse_16384_1024 inverse_17408_1024
theorem inverse_18432_1024 : checkRange inverse 18432 1024=true := by decide
theorem inverse_19456_1024 : checkRange inverse 19456 1024=true := by decide
theorem inverse_18432_2048 : checkRange inverse 18432 2048=true := checkRange_split inverse 18432 1024 1024 inverse_18432_1024 inverse_19456_1024
theorem inverse_16384_4096 : checkRange inverse 16384 4096=true := checkRange_split inverse 16384 2048 2048 inverse_16384_2048 inverse_18432_2048
theorem inverse_20480_1024 : checkRange inverse 20480 1024=true := by decide
theorem inverse_21504_1024 : checkRange inverse 21504 1024=true := by decide
theorem inverse_20480_2048 : checkRange inverse 20480 2048=true := checkRange_split inverse 20480 1024 1024 inverse_20480_1024 inverse_21504_1024
theorem inverse_22528_1024 : checkRange inverse 22528 1024=true := by decide
theorem inverse_23552_1024 : checkRange inverse 23552 1024=true := by decide
theorem inverse_22528_2048 : checkRange inverse 22528 2048=true := checkRange_split inverse 22528 1024 1024 inverse_22528_1024 inverse_23552_1024
theorem inverse_20480_4096 : checkRange inverse 20480 4096=true := checkRange_split inverse 20480 2048 2048 inverse_20480_2048 inverse_22528_2048
theorem inverse_16384_8192 : checkRange inverse 16384 8192=true := checkRange_split inverse 16384 4096 4096 inverse_16384_4096 inverse_20480_4096
#print axioms inverse_16384_8192
end FastDB8

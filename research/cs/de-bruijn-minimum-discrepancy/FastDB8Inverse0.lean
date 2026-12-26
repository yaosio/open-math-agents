import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_0_1024 : checkRange inverse 0 1024=true := by decide
theorem inverse_1024_1024 : checkRange inverse 1024 1024=true := by decide
theorem inverse_0_2048 : checkRange inverse 0 2048=true := checkRange_split inverse 0 1024 1024 inverse_0_1024 inverse_1024_1024
theorem inverse_2048_1024 : checkRange inverse 2048 1024=true := by decide
theorem inverse_3072_1024 : checkRange inverse 3072 1024=true := by decide
theorem inverse_2048_2048 : checkRange inverse 2048 2048=true := checkRange_split inverse 2048 1024 1024 inverse_2048_1024 inverse_3072_1024
theorem inverse_0_4096 : checkRange inverse 0 4096=true := checkRange_split inverse 0 2048 2048 inverse_0_2048 inverse_2048_2048
theorem inverse_4096_1024 : checkRange inverse 4096 1024=true := by decide
theorem inverse_5120_1024 : checkRange inverse 5120 1024=true := by decide
theorem inverse_4096_2048 : checkRange inverse 4096 2048=true := checkRange_split inverse 4096 1024 1024 inverse_4096_1024 inverse_5120_1024
theorem inverse_6144_1024 : checkRange inverse 6144 1024=true := by decide
theorem inverse_7168_1024 : checkRange inverse 7168 1024=true := by decide
theorem inverse_6144_2048 : checkRange inverse 6144 2048=true := checkRange_split inverse 6144 1024 1024 inverse_6144_1024 inverse_7168_1024
theorem inverse_4096_4096 : checkRange inverse 4096 4096=true := checkRange_split inverse 4096 2048 2048 inverse_4096_2048 inverse_6144_2048
theorem inverse_0_8192 : checkRange inverse 0 8192=true := checkRange_split inverse 0 4096 4096 inverse_0_4096 inverse_4096_4096
#print axioms inverse_0_8192
end FastDB8

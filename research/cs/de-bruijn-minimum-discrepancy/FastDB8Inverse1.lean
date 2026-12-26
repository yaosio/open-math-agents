import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_8192_1024 : checkRange inverse 8192 1024=true := by decide
theorem inverse_9216_1024 : checkRange inverse 9216 1024=true := by decide
theorem inverse_8192_2048 : checkRange inverse 8192 2048=true := checkRange_split inverse 8192 1024 1024 inverse_8192_1024 inverse_9216_1024
theorem inverse_10240_1024 : checkRange inverse 10240 1024=true := by decide
theorem inverse_11264_1024 : checkRange inverse 11264 1024=true := by decide
theorem inverse_10240_2048 : checkRange inverse 10240 2048=true := checkRange_split inverse 10240 1024 1024 inverse_10240_1024 inverse_11264_1024
theorem inverse_8192_4096 : checkRange inverse 8192 4096=true := checkRange_split inverse 8192 2048 2048 inverse_8192_2048 inverse_10240_2048
theorem inverse_12288_1024 : checkRange inverse 12288 1024=true := by decide
theorem inverse_13312_1024 : checkRange inverse 13312 1024=true := by decide
theorem inverse_12288_2048 : checkRange inverse 12288 2048=true := checkRange_split inverse 12288 1024 1024 inverse_12288_1024 inverse_13312_1024
theorem inverse_14336_1024 : checkRange inverse 14336 1024=true := by decide
theorem inverse_15360_1024 : checkRange inverse 15360 1024=true := by decide
theorem inverse_14336_2048 : checkRange inverse 14336 2048=true := checkRange_split inverse 14336 1024 1024 inverse_14336_1024 inverse_15360_1024
theorem inverse_12288_4096 : checkRange inverse 12288 4096=true := checkRange_split inverse 12288 2048 2048 inverse_12288_2048 inverse_14336_2048
theorem inverse_8192_8192 : checkRange inverse 8192 8192=true := checkRange_split inverse 8192 4096 4096 inverse_8192_4096 inverse_12288_4096
#print axioms inverse_8192_8192
end FastDB8

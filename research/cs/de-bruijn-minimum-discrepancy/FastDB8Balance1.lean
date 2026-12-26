import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_128_16 : checkRange balance 128 16=true := by decide
theorem balance_144_16 : checkRange balance 144 16=true := by decide
theorem balance_128_32 : checkRange balance 128 32=true := checkRange_split balance 128 16 16 balance_128_16 balance_144_16
theorem balance_160_16 : checkRange balance 160 16=true := by decide
theorem balance_176_16 : checkRange balance 176 16=true := by decide
theorem balance_160_32 : checkRange balance 160 32=true := checkRange_split balance 160 16 16 balance_160_16 balance_176_16
theorem balance_128_64 : checkRange balance 128 64=true := checkRange_split balance 128 32 32 balance_128_32 balance_160_32
theorem balance_192_16 : checkRange balance 192 16=true := by decide
theorem balance_208_16 : checkRange balance 208 16=true := by decide
theorem balance_192_32 : checkRange balance 192 32=true := checkRange_split balance 192 16 16 balance_192_16 balance_208_16
theorem balance_224_16 : checkRange balance 224 16=true := by decide
theorem balance_240_16 : checkRange balance 240 16=true := by decide
theorem balance_224_32 : checkRange balance 224 32=true := checkRange_split balance 224 16 16 balance_224_16 balance_240_16
theorem balance_192_64 : checkRange balance 192 64=true := checkRange_split balance 192 32 32 balance_192_32 balance_224_32
theorem balance_128_128 : checkRange balance 128 128=true := checkRange_split balance 128 64 64 balance_128_64 balance_192_64
#print axioms balance_128_128
end FastDB8

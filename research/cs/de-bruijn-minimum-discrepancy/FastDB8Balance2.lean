import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_256_16 : checkRange balance 256 16=true := by decide
theorem balance_272_16 : checkRange balance 272 16=true := by decide
theorem balance_256_32 : checkRange balance 256 32=true := checkRange_split balance 256 16 16 balance_256_16 balance_272_16
theorem balance_288_16 : checkRange balance 288 16=true := by decide
theorem balance_304_16 : checkRange balance 304 16=true := by decide
theorem balance_288_32 : checkRange balance 288 32=true := checkRange_split balance 288 16 16 balance_288_16 balance_304_16
theorem balance_256_64 : checkRange balance 256 64=true := checkRange_split balance 256 32 32 balance_256_32 balance_288_32
theorem balance_320_16 : checkRange balance 320 16=true := by decide
theorem balance_336_16 : checkRange balance 336 16=true := by decide
theorem balance_320_32 : checkRange balance 320 32=true := checkRange_split balance 320 16 16 balance_320_16 balance_336_16
theorem balance_352_16 : checkRange balance 352 16=true := by decide
theorem balance_368_16 : checkRange balance 368 16=true := by decide
theorem balance_352_32 : checkRange balance 352 32=true := checkRange_split balance 352 16 16 balance_352_16 balance_368_16
theorem balance_320_64 : checkRange balance 320 64=true := checkRange_split balance 320 32 32 balance_320_32 balance_352_32
theorem balance_256_128 : checkRange balance 256 128=true := checkRange_split balance 256 64 64 balance_256_64 balance_320_64
#print axioms balance_256_128
end FastDB8

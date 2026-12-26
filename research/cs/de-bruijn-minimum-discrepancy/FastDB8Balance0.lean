import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_0_16 : checkRange balance 0 16=true := by decide
theorem balance_16_16 : checkRange balance 16 16=true := by decide
theorem balance_0_32 : checkRange balance 0 32=true := checkRange_split balance 0 16 16 balance_0_16 balance_16_16
theorem balance_32_16 : checkRange balance 32 16=true := by decide
theorem balance_48_16 : checkRange balance 48 16=true := by decide
theorem balance_32_32 : checkRange balance 32 32=true := checkRange_split balance 32 16 16 balance_32_16 balance_48_16
theorem balance_0_64 : checkRange balance 0 64=true := checkRange_split balance 0 32 32 balance_0_32 balance_32_32
theorem balance_64_16 : checkRange balance 64 16=true := by decide
theorem balance_80_16 : checkRange balance 80 16=true := by decide
theorem balance_64_32 : checkRange balance 64 32=true := checkRange_split balance 64 16 16 balance_64_16 balance_80_16
theorem balance_96_16 : checkRange balance 96 16=true := by decide
theorem balance_112_16 : checkRange balance 112 16=true := by decide
theorem balance_96_32 : checkRange balance 96 32=true := checkRange_split balance 96 16 16 balance_96_16 balance_112_16
theorem balance_64_64 : checkRange balance 64 64=true := checkRange_split balance 64 32 32 balance_64_32 balance_96_32
theorem balance_0_128 : checkRange balance 0 128=true := checkRange_split balance 0 64 64 balance_0_64 balance_64_64
#print axioms balance_0_128
end FastDB8

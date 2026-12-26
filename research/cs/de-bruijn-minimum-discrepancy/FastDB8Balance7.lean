import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_896_16 : checkRange balance 896 16=true := by decide
theorem balance_912_16 : checkRange balance 912 16=true := by decide
theorem balance_896_32 : checkRange balance 896 32=true := checkRange_split balance 896 16 16 balance_896_16 balance_912_16
theorem balance_928_16 : checkRange balance 928 16=true := by decide
theorem balance_944_16 : checkRange balance 944 16=true := by decide
theorem balance_928_32 : checkRange balance 928 32=true := checkRange_split balance 928 16 16 balance_928_16 balance_944_16
theorem balance_896_64 : checkRange balance 896 64=true := checkRange_split balance 896 32 32 balance_896_32 balance_928_32
theorem balance_960_16 : checkRange balance 960 16=true := by decide
theorem balance_976_16 : checkRange balance 976 16=true := by decide
theorem balance_960_32 : checkRange balance 960 32=true := checkRange_split balance 960 16 16 balance_960_16 balance_976_16
theorem balance_992_16 : checkRange balance 992 16=true := by decide
theorem balance_1008_16 : checkRange balance 1008 16=true := by decide
theorem balance_992_32 : checkRange balance 992 32=true := checkRange_split balance 992 16 16 balance_992_16 balance_1008_16
theorem balance_960_64 : checkRange balance 960 64=true := checkRange_split balance 960 32 32 balance_960_32 balance_992_32
theorem balance_896_128 : checkRange balance 896 128=true := checkRange_split balance 896 64 64 balance_896_64 balance_960_64
#print axioms balance_896_128
end FastDB8

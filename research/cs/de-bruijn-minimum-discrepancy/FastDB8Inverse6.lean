import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_49152_1024 : checkRange inverse 49152 1024=true := by decide
theorem inverse_50176_1024 : checkRange inverse 50176 1024=true := by decide
theorem inverse_49152_2048 : checkRange inverse 49152 2048=true := checkRange_split inverse 49152 1024 1024 inverse_49152_1024 inverse_50176_1024
theorem inverse_51200_1024 : checkRange inverse 51200 1024=true := by decide
theorem inverse_52224_1024 : checkRange inverse 52224 1024=true := by decide
theorem inverse_51200_2048 : checkRange inverse 51200 2048=true := checkRange_split inverse 51200 1024 1024 inverse_51200_1024 inverse_52224_1024
theorem inverse_49152_4096 : checkRange inverse 49152 4096=true := checkRange_split inverse 49152 2048 2048 inverse_49152_2048 inverse_51200_2048
theorem inverse_53248_1024 : checkRange inverse 53248 1024=true := by decide
theorem inverse_54272_1024 : checkRange inverse 54272 1024=true := by decide
theorem inverse_53248_2048 : checkRange inverse 53248 2048=true := checkRange_split inverse 53248 1024 1024 inverse_53248_1024 inverse_54272_1024
theorem inverse_55296_1024 : checkRange inverse 55296 1024=true := by decide
theorem inverse_56320_1024 : checkRange inverse 56320 1024=true := by decide
theorem inverse_55296_2048 : checkRange inverse 55296 2048=true := checkRange_split inverse 55296 1024 1024 inverse_55296_1024 inverse_56320_1024
theorem inverse_53248_4096 : checkRange inverse 53248 4096=true := checkRange_split inverse 53248 2048 2048 inverse_53248_2048 inverse_55296_2048
theorem inverse_49152_8192 : checkRange inverse 49152 8192=true := checkRange_split inverse 49152 4096 4096 inverse_49152_4096 inverse_53248_4096
#print axioms inverse_49152_8192
end FastDB8

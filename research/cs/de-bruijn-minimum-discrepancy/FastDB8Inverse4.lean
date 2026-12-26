import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_32768_1024 : checkRange inverse 32768 1024=true := by decide
theorem inverse_33792_1024 : checkRange inverse 33792 1024=true := by decide
theorem inverse_32768_2048 : checkRange inverse 32768 2048=true := checkRange_split inverse 32768 1024 1024 inverse_32768_1024 inverse_33792_1024
theorem inverse_34816_1024 : checkRange inverse 34816 1024=true := by decide
theorem inverse_35840_1024 : checkRange inverse 35840 1024=true := by decide
theorem inverse_34816_2048 : checkRange inverse 34816 2048=true := checkRange_split inverse 34816 1024 1024 inverse_34816_1024 inverse_35840_1024
theorem inverse_32768_4096 : checkRange inverse 32768 4096=true := checkRange_split inverse 32768 2048 2048 inverse_32768_2048 inverse_34816_2048
theorem inverse_36864_1024 : checkRange inverse 36864 1024=true := by decide
theorem inverse_37888_1024 : checkRange inverse 37888 1024=true := by decide
theorem inverse_36864_2048 : checkRange inverse 36864 2048=true := checkRange_split inverse 36864 1024 1024 inverse_36864_1024 inverse_37888_1024
theorem inverse_38912_1024 : checkRange inverse 38912 1024=true := by decide
theorem inverse_39936_1024 : checkRange inverse 39936 1024=true := by decide
theorem inverse_38912_2048 : checkRange inverse 38912 2048=true := checkRange_split inverse 38912 1024 1024 inverse_38912_1024 inverse_39936_1024
theorem inverse_36864_4096 : checkRange inverse 36864 4096=true := checkRange_split inverse 36864 2048 2048 inverse_36864_2048 inverse_38912_2048
theorem inverse_32768_8192 : checkRange inverse 32768 8192=true := checkRange_split inverse 32768 4096 4096 inverse_32768_4096 inverse_36864_4096
#print axioms inverse_32768_8192
end FastDB8

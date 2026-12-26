import FastDB8Data
import FastBalance
namespace FastDB8
open ChunkedRange FastBalance FastWindowCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
def inverse (i:Nat):Bool:=invCheck 8 1024 w inv i
def balance (i:Nat):Bool:=checkBlock 1024 8 5 w pd ld i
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
theorem inverse_0_16384 : checkRange inverse 0 16384=true := checkRange_split inverse 0 8192 8192 inverse_0_8192 inverse_8192_8192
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
theorem inverse_24576_1024 : checkRange inverse 24576 1024=true := by decide
theorem inverse_25600_1024 : checkRange inverse 25600 1024=true := by decide
theorem inverse_24576_2048 : checkRange inverse 24576 2048=true := checkRange_split inverse 24576 1024 1024 inverse_24576_1024 inverse_25600_1024
theorem inverse_26624_1024 : checkRange inverse 26624 1024=true := by decide
theorem inverse_27648_1024 : checkRange inverse 27648 1024=true := by decide
theorem inverse_26624_2048 : checkRange inverse 26624 2048=true := checkRange_split inverse 26624 1024 1024 inverse_26624_1024 inverse_27648_1024
theorem inverse_24576_4096 : checkRange inverse 24576 4096=true := checkRange_split inverse 24576 2048 2048 inverse_24576_2048 inverse_26624_2048
theorem inverse_28672_1024 : checkRange inverse 28672 1024=true := by decide
theorem inverse_29696_1024 : checkRange inverse 29696 1024=true := by decide
theorem inverse_28672_2048 : checkRange inverse 28672 2048=true := checkRange_split inverse 28672 1024 1024 inverse_28672_1024 inverse_29696_1024
theorem inverse_30720_1024 : checkRange inverse 30720 1024=true := by decide
theorem inverse_31744_1024 : checkRange inverse 31744 1024=true := by decide
theorem inverse_30720_2048 : checkRange inverse 30720 2048=true := checkRange_split inverse 30720 1024 1024 inverse_30720_1024 inverse_31744_1024
theorem inverse_28672_4096 : checkRange inverse 28672 4096=true := checkRange_split inverse 28672 2048 2048 inverse_28672_2048 inverse_30720_2048
theorem inverse_24576_8192 : checkRange inverse 24576 8192=true := checkRange_split inverse 24576 4096 4096 inverse_24576_4096 inverse_28672_4096
theorem inverse_16384_16384 : checkRange inverse 16384 16384=true := checkRange_split inverse 16384 8192 8192 inverse_16384_8192 inverse_24576_8192
theorem inverse_0_32768 : checkRange inverse 0 32768=true := checkRange_split inverse 0 16384 16384 inverse_0_16384 inverse_16384_16384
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
theorem inverse_40960_1024 : checkRange inverse 40960 1024=true := by decide
theorem inverse_41984_1024 : checkRange inverse 41984 1024=true := by decide
theorem inverse_40960_2048 : checkRange inverse 40960 2048=true := checkRange_split inverse 40960 1024 1024 inverse_40960_1024 inverse_41984_1024
theorem inverse_43008_1024 : checkRange inverse 43008 1024=true := by decide
theorem inverse_44032_1024 : checkRange inverse 44032 1024=true := by decide
theorem inverse_43008_2048 : checkRange inverse 43008 2048=true := checkRange_split inverse 43008 1024 1024 inverse_43008_1024 inverse_44032_1024
theorem inverse_40960_4096 : checkRange inverse 40960 4096=true := checkRange_split inverse 40960 2048 2048 inverse_40960_2048 inverse_43008_2048
theorem inverse_45056_1024 : checkRange inverse 45056 1024=true := by decide
theorem inverse_46080_1024 : checkRange inverse 46080 1024=true := by decide
theorem inverse_45056_2048 : checkRange inverse 45056 2048=true := checkRange_split inverse 45056 1024 1024 inverse_45056_1024 inverse_46080_1024
theorem inverse_47104_1024 : checkRange inverse 47104 1024=true := by decide
theorem inverse_48128_1024 : checkRange inverse 48128 1024=true := by decide
theorem inverse_47104_2048 : checkRange inverse 47104 2048=true := checkRange_split inverse 47104 1024 1024 inverse_47104_1024 inverse_48128_1024
theorem inverse_45056_4096 : checkRange inverse 45056 4096=true := checkRange_split inverse 45056 2048 2048 inverse_45056_2048 inverse_47104_2048
theorem inverse_40960_8192 : checkRange inverse 40960 8192=true := checkRange_split inverse 40960 4096 4096 inverse_40960_4096 inverse_45056_4096
theorem inverse_32768_16384 : checkRange inverse 32768 16384=true := checkRange_split inverse 32768 8192 8192 inverse_32768_8192 inverse_40960_8192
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
theorem inverse_57344_1024 : checkRange inverse 57344 1024=true := by decide
theorem inverse_58368_1024 : checkRange inverse 58368 1024=true := by decide
theorem inverse_57344_2048 : checkRange inverse 57344 2048=true := checkRange_split inverse 57344 1024 1024 inverse_57344_1024 inverse_58368_1024
theorem inverse_59392_1024 : checkRange inverse 59392 1024=true := by decide
theorem inverse_60416_1024 : checkRange inverse 60416 1024=true := by decide
theorem inverse_59392_2048 : checkRange inverse 59392 2048=true := checkRange_split inverse 59392 1024 1024 inverse_59392_1024 inverse_60416_1024
theorem inverse_57344_4096 : checkRange inverse 57344 4096=true := checkRange_split inverse 57344 2048 2048 inverse_57344_2048 inverse_59392_2048
theorem inverse_61440_1024 : checkRange inverse 61440 1024=true := by decide
theorem inverse_62464_1024 : checkRange inverse 62464 1024=true := by decide
theorem inverse_61440_2048 : checkRange inverse 61440 2048=true := checkRange_split inverse 61440 1024 1024 inverse_61440_1024 inverse_62464_1024
theorem inverse_63488_1024 : checkRange inverse 63488 1024=true := by decide
theorem inverse_64512_1024 : checkRange inverse 64512 1024=true := by decide
theorem inverse_63488_2048 : checkRange inverse 63488 2048=true := checkRange_split inverse 63488 1024 1024 inverse_63488_1024 inverse_64512_1024
theorem inverse_61440_4096 : checkRange inverse 61440 4096=true := checkRange_split inverse 61440 2048 2048 inverse_61440_2048 inverse_63488_2048
theorem inverse_57344_8192 : checkRange inverse 57344 8192=true := checkRange_split inverse 57344 4096 4096 inverse_57344_4096 inverse_61440_4096
theorem inverse_49152_16384 : checkRange inverse 49152 16384=true := checkRange_split inverse 49152 8192 8192 inverse_49152_8192 inverse_57344_8192
theorem inverse_32768_32768 : checkRange inverse 32768 32768=true := checkRange_split inverse 32768 16384 16384 inverse_32768_16384 inverse_49152_16384
theorem inverse_0_65536 : checkRange inverse 0 65536=true := checkRange_split inverse 0 32768 32768 inverse_0_32768 inverse_32768_32768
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
theorem balance_0_256 : checkRange balance 0 256=true := checkRange_split balance 0 128 128 balance_0_128 balance_128_128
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
theorem balance_256_256 : checkRange balance 256 256=true := checkRange_split balance 256 128 128 balance_256_128 balance_384_128
theorem balance_0_512 : checkRange balance 0 512=true := checkRange_split balance 0 256 256 balance_0_256 balance_256_256
theorem balance_512_16 : checkRange balance 512 16=true := by decide
theorem balance_528_16 : checkRange balance 528 16=true := by decide
theorem balance_512_32 : checkRange balance 512 32=true := checkRange_split balance 512 16 16 balance_512_16 balance_528_16
theorem balance_544_16 : checkRange balance 544 16=true := by decide
theorem balance_560_16 : checkRange balance 560 16=true := by decide
theorem balance_544_32 : checkRange balance 544 32=true := checkRange_split balance 544 16 16 balance_544_16 balance_560_16
theorem balance_512_64 : checkRange balance 512 64=true := checkRange_split balance 512 32 32 balance_512_32 balance_544_32
theorem balance_576_16 : checkRange balance 576 16=true := by decide
theorem balance_592_16 : checkRange balance 592 16=true := by decide
theorem balance_576_32 : checkRange balance 576 32=true := checkRange_split balance 576 16 16 balance_576_16 balance_592_16
theorem balance_608_16 : checkRange balance 608 16=true := by decide
theorem balance_624_16 : checkRange balance 624 16=true := by decide
theorem balance_608_32 : checkRange balance 608 32=true := checkRange_split balance 608 16 16 balance_608_16 balance_624_16
theorem balance_576_64 : checkRange balance 576 64=true := checkRange_split balance 576 32 32 balance_576_32 balance_608_32
theorem balance_512_128 : checkRange balance 512 128=true := checkRange_split balance 512 64 64 balance_512_64 balance_576_64
theorem balance_640_16 : checkRange balance 640 16=true := by decide
theorem balance_656_16 : checkRange balance 656 16=true := by decide
theorem balance_640_32 : checkRange balance 640 32=true := checkRange_split balance 640 16 16 balance_640_16 balance_656_16
theorem balance_672_16 : checkRange balance 672 16=true := by decide
theorem balance_688_16 : checkRange balance 688 16=true := by decide
theorem balance_672_32 : checkRange balance 672 32=true := checkRange_split balance 672 16 16 balance_672_16 balance_688_16
theorem balance_640_64 : checkRange balance 640 64=true := checkRange_split balance 640 32 32 balance_640_32 balance_672_32
theorem balance_704_16 : checkRange balance 704 16=true := by decide
theorem balance_720_16 : checkRange balance 720 16=true := by decide
theorem balance_704_32 : checkRange balance 704 32=true := checkRange_split balance 704 16 16 balance_704_16 balance_720_16
theorem balance_736_16 : checkRange balance 736 16=true := by decide
theorem balance_752_16 : checkRange balance 752 16=true := by decide
theorem balance_736_32 : checkRange balance 736 32=true := checkRange_split balance 736 16 16 balance_736_16 balance_752_16
theorem balance_704_64 : checkRange balance 704 64=true := checkRange_split balance 704 32 32 balance_704_32 balance_736_32
theorem balance_640_128 : checkRange balance 640 128=true := checkRange_split balance 640 64 64 balance_640_64 balance_704_64
theorem balance_512_256 : checkRange balance 512 256=true := checkRange_split balance 512 128 128 balance_512_128 balance_640_128
theorem balance_768_16 : checkRange balance 768 16=true := by decide
theorem balance_784_16 : checkRange balance 784 16=true := by decide
theorem balance_768_32 : checkRange balance 768 32=true := checkRange_split balance 768 16 16 balance_768_16 balance_784_16
theorem balance_800_16 : checkRange balance 800 16=true := by decide
theorem balance_816_16 : checkRange balance 816 16=true := by decide
theorem balance_800_32 : checkRange balance 800 32=true := checkRange_split balance 800 16 16 balance_800_16 balance_816_16
theorem balance_768_64 : checkRange balance 768 64=true := checkRange_split balance 768 32 32 balance_768_32 balance_800_32
theorem balance_832_16 : checkRange balance 832 16=true := by decide
theorem balance_848_16 : checkRange balance 848 16=true := by decide
theorem balance_832_32 : checkRange balance 832 32=true := checkRange_split balance 832 16 16 balance_832_16 balance_848_16
theorem balance_864_16 : checkRange balance 864 16=true := by decide
theorem balance_880_16 : checkRange balance 880 16=true := by decide
theorem balance_864_32 : checkRange balance 864 32=true := checkRange_split balance 864 16 16 balance_864_16 balance_880_16
theorem balance_832_64 : checkRange balance 832 64=true := checkRange_split balance 832 32 32 balance_832_32 balance_864_32
theorem balance_768_128 : checkRange balance 768 128=true := checkRange_split balance 768 64 64 balance_768_64 balance_832_64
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
theorem balance_768_256 : checkRange balance 768 256=true := checkRange_split balance 768 128 128 balance_768_128 balance_896_128
theorem balance_512_512 : checkRange balance 512 512=true := checkRange_split balance 512 256 256 balance_512_256 balance_768_256
theorem balance_0_1024 : checkRange balance 0 1024=true := checkRange_split balance 0 512 512 balance_0_512 balance_512_512
theorem db : N2Block.IsDeBruijn 8 4 (ChunkedFinite.letter w 65536) := db_of_inverse (by decide : 8≤64) (by decide : 64*1024=4^8) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 65536 inverse_0_65536 i)
theorem bal : ∀ s L (a b:Fin 4), N2Block.occ (ChunkedFinite.letter w 65536) a s L≤N2Block.occ (ChunkedFinite.letter w 65536) b s L+8 := balance_of_blocks (by decide : 0<1024) (fun i=>by simpa [balance] using checkRange_sound balance 0 1024 balance_0_1024 i)
theorem certified : ∃ w:Nat→Fin 4,N2Block.IsDeBruijn 8 4 w ∧ ∀ s L (a b:Fin 4),L≤4^8 → N2Block.occ w a s L≤N2Block.occ w b s L+8 := ⟨ChunkedFinite.letter w 65536,db,fun s L a b _=>bal s L a b⟩
#print axioms FastDB8.certified
end FastDB8

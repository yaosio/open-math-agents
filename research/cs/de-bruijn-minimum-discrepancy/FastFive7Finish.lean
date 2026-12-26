import FastFive7Inverse0
import FastFive7Inverse1
import FastFive7Inverse2
import FastFive7Inverse3
import FastFive7Inverse4
import FastFive7Inverse5
import FastFive7Inverse6
import FastFive7Inverse7
import FastFive7Inverse8
import FastFive7Inverse9
import FastFive7Inverse10
import FastFive7Inverse11
import FastFive7Inverse12
import FastFive7Inverse13
import FastFive7Inverse14
import FastFive7Inverse15
import FastFive7Balance0
import FastFive7Balance1
import FastFive7Balance2
import FastFive7Balance3
import FastFive7Balance4
import FastFive7Balance5
import FastFive7Balance6
import FastFive7Balance7
namespace FastFive7
open ChunkedRange FastWindowFive FastWindowCheckFive FastBalanceFive
set_option maxHeartbeats 0
theorem inverse_0_9765:checkRange inverse 0 9765=true:=checkRange_split inverse 0 4882 4883 inverse_0_4882 inverse_4882_4883
theorem inverse_9765_9766:checkRange inverse 9765 9766=true:=checkRange_split inverse 9765 4883 4883 inverse_9765_4883 inverse_14648_4883
theorem inverse_0_19531:checkRange inverse 0 19531=true:=checkRange_split inverse 0 9765 9766 inverse_0_9765 inverse_9765_9766
theorem inverse_19531_9765:checkRange inverse 19531 9765=true:=checkRange_split inverse 19531 4883 4882 inverse_19531_4883 inverse_24414_4882
theorem inverse_29296_9766:checkRange inverse 29296 9766=true:=checkRange_split inverse 29296 4883 4883 inverse_29296_4883 inverse_34179_4883
theorem inverse_19531_19531:checkRange inverse 19531 19531=true:=checkRange_split inverse 19531 9765 9766 inverse_19531_9765 inverse_29296_9766
theorem inverse_0_39062:checkRange inverse 0 39062=true:=checkRange_split inverse 0 19531 19531 inverse_0_19531 inverse_19531_19531
theorem inverse_39062_9766:checkRange inverse 39062 9766=true:=checkRange_split inverse 39062 4883 4883 inverse_39062_4883 inverse_43945_4883
theorem inverse_48828_9765:checkRange inverse 48828 9765=true:=checkRange_split inverse 48828 4882 4883 inverse_48828_4882 inverse_53710_4883
theorem inverse_39062_19531:checkRange inverse 39062 19531=true:=checkRange_split inverse 39062 9766 9765 inverse_39062_9766 inverse_48828_9765
theorem inverse_58593_9766:checkRange inverse 58593 9766=true:=checkRange_split inverse 58593 4883 4883 inverse_58593_4883 inverse_63476_4883
theorem inverse_68359_9766:checkRange inverse 68359 9766=true:=checkRange_split inverse 68359 4883 4883 inverse_68359_4883 inverse_73242_4883
theorem inverse_58593_19532:checkRange inverse 58593 19532=true:=checkRange_split inverse 58593 9766 9766 inverse_58593_9766 inverse_68359_9766
theorem inverse_39062_39063:checkRange inverse 39062 39063=true:=checkRange_split inverse 39062 19531 19532 inverse_39062_19531 inverse_58593_19532
theorem inverse_0_78125:checkRange inverse 0 78125=true:=checkRange_split inverse 0 39062 39063 inverse_0_39062 inverse_39062_39063
theorem balance_0_156:checkRange balance 0 156=true:=checkRange_split balance 0 78 78 balance_0_78 balance_78_78
theorem balance_156_156:checkRange balance 156 156=true:=checkRange_split balance 156 78 78 balance_156_78 balance_234_78
theorem balance_0_312:checkRange balance 0 312=true:=checkRange_split balance 0 156 156 balance_0_156 balance_156_156
theorem balance_312_156:checkRange balance 312 156=true:=checkRange_split balance 312 78 78 balance_312_78 balance_390_78
theorem balance_468_157:checkRange balance 468 157=true:=checkRange_split balance 468 78 79 balance_468_78 balance_546_79
theorem balance_312_313:checkRange balance 312 313=true:=checkRange_split balance 312 156 157 balance_312_156 balance_468_157
theorem balance_0_625:checkRange balance 0 625=true:=checkRange_split balance 0 312 313 balance_0_312 balance_312_313
theorem db : N2Block.IsDeBruijn 7 5 (letter5 w 625) := db_of_inverse (by decide : 7≤125) (by decide : 125*625=5^7) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 78125 inverse_0_78125 i)
theorem bal : ∀ s L (a b:Fin 5), N2Block.occ (letter5 w 625) a s L≤N2Block.occ (letter5 w 625) b s L+7 := balance_of_blocks (by decide : 0<625) (fun i=>by simpa [balance] using checkRange_sound balance 0 625 balance_0_625 i)
theorem certified : ∃ w:Nat→Fin 5,N2Block.IsDeBruijn 7 5 w ∧ ∀ s L (a b:Fin 5),L≤5^7 → N2Block.occ w a s L≤N2Block.occ w b s L+7 := ⟨letter5 w 625,db,fun s L a b _=>bal s L a b⟩
#print axioms FastFive7.certified
end FastFive7

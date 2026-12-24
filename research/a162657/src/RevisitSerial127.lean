import SmallSmoothCatalogue
namespace RevisitSerial127
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

private theorem prime189967:(189967:ℕ).Prime:=by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,?_⟩
  intro m hm hM
  have hs:Nat.sqrt 189967<436:=Nat.sqrt_lt.mpr (by decide)
  have hBound:m<436:=hM.trans_lt hs
  interval_cases m <;> decide

private theorem prime211093:(211093:ℕ).Prime:=by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,?_⟩
  intro m hm hM
  have hs:Nat.sqrt 211093<460:=Nat.sqrt_lt.mpr (by decide)
  have hBound:m<460:=hM.trans_lt hs
  interval_cases m <;> decide

def witness:ℕ:=127^130*131^6*2^6*3*5*7*13*23*31*59*353*383*189967*211093
theorem sig_witness:sig witness=1374386559352858537138247565010640477729111667533585702671049012654787334122106428786348884490496106478951872094500116480989150939266229475914961349281120753327959527546477125474413159898312701671219049621859256634771211323186508040432732730757022005607511931937590411258424990627775124841028953905684960184893440:=by
  unfold witness
  rw [sigmul (show (127^130*131^6*2^6*3*5*7*13*23*31*59*353*383*189967:ℕ).Coprime (211093) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13*23*31*59*353*383:ℕ).Coprime (189967) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13*23*31*59*353:ℕ).Coprime (383) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13*23*31*59:ℕ).Coprime (353) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13*23*31:ℕ).Coprime (59) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13*23:ℕ).Coprime (31) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7*13:ℕ).Coprime (23) by decide),
    sigmul (show (127^130*131^6*2^6*3*5*7:ℕ).Coprime (13) by decide),
    sigmul (show (127^130*131^6*2^6*3*5:ℕ).Coprime (7) by decide),
    sigmul (show (127^130*131^6*2^6*3:ℕ).Coprime (5) by decide),
    sigmul (show (127^130*131^6*2^6:ℕ).Coprime (3) by decide),
    sigmul (show (127^130*131^6:ℕ).Coprime (2^6) by decide),
    sigmul (show (127^130:ℕ).Coprime (131^6) by decide),
    gpow (by decide : (127:ℕ).Prime),
    gpow (by decide : (131:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (23:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (59:ℕ).Prime),
    sigprime (by decide : (353:ℕ).Prime),
    sigprime (by decide : (383:ℕ).Prime),
    sigprime prime189967,
    sigprime prime211093]
  norm_num [G,Finset.sum_range_succ]
theorem den_witness:Den witness=127^128*131^6:=by
  exact SmallSmoothCatalogue.den_of_exact (by norm_num [witness]) (by norm_num :0<321356496852362985277202877120) (by norm_num [witness]:witness=321356496852362985277202877120*(127^128*131^6)) (by rw [sig_witness] :sig witness=321356496852362985277202877120*4276828297590873662892045822872274607390573263455614700016658532842182126233539964052355914793958344582377583695931747193216855011652403705455239925090215803109034536832225949490340443346529546368658337450939140995210797654131084121083990900275707867272872929485064492065476849958912) (by decide)
theorem source_quiet:¬131∣sig (witness/131^6):=by
  have hM:witness/131^6=127^130*2^6*3*5*7*13*23*31*59*353*383*189967*211093:=by norm_num [witness]
  rw [hM]
  rw [sigmul (show (127^130*2^6*3*5*7*13*23*31*59*353*383*189967:ℕ).Coprime (211093) by decide),
    sigmul (show (127^130*2^6*3*5*7*13*23*31*59*353*383:ℕ).Coprime (189967) by decide),
    sigmul (show (127^130*2^6*3*5*7*13*23*31*59*353:ℕ).Coprime (383) by decide),
    sigmul (show (127^130*2^6*3*5*7*13*23*31*59:ℕ).Coprime (353) by decide),
    sigmul (show (127^130*2^6*3*5*7*13*23*31:ℕ).Coprime (59) by decide),
    sigmul (show (127^130*2^6*3*5*7*13*23:ℕ).Coprime (31) by decide),
    sigmul (show (127^130*2^6*3*5*7*13:ℕ).Coprime (23) by decide),
    sigmul (show (127^130*2^6*3*5*7:ℕ).Coprime (13) by decide),
    sigmul (show (127^130*2^6*3*5:ℕ).Coprime (7) by decide),
    sigmul (show (127^130*2^6*3:ℕ).Coprime (5) by decide),
    sigmul (show (127^130*2^6:ℕ).Coprime (3) by decide),
    sigmul (show (127^130:ℕ).Coprime (2^6) by decide),
    gpow (by decide : (127:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (23:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (59:ℕ).Prime),
    sigprime (by decide : (353:ℕ).Prime),
    sigprime (by decide : (383:ℕ).Prime),
    sigprime prime189967,
    sigprime prime211093]
  norm_num [G,Finset.sum_range_succ]
#print axioms den_witness
#print axioms source_quiet
end RevisitSerial127

import GeneralCouponRoughness
namespace ThirteenAmpData
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000
-- Rechecked existing arithmetic/return certificates from ThirteenAmplifier,
-- QuickGate, ThirteenGates, ThirteenAvoid, ThirteenNewSources.
theorem sig_0 : sig 34359738368=68719476735 := by
  have hEq : (1:ℕ)*2^35=34359738368 := by norm_num
  have hg : G 2 (35+1)=68719476735 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2-1)
    exact (G_sub_one 2 (35+1) (by decide)).trans (by norm_num)
  have h1 : sig 1=1 := by simp [sig]
  have h2 : sig (2^35)=68719476735 := (gpow (by decide : (2:ℕ).Prime) 35).trans hg
  have h3 : sig (1*2^35)=sig 1*sig (2^35) := sigmul (by norm_num)
  calc
    _ = sig (1*2^35) := congrArg sig hEq.symm
    _ = sig 1*sig (2^35) := h3
    _ = 1*68719476735 := congrArg₂ (·*·) h1 h2
    _ = 68719476735 := by norm_num

theorem sig_1 : sig 54780521154084864=164341529100124740 := by
  have hEq : (34359738368:ℕ)*3^13=54780521154084864 := by norm_num
  have hg : G 3 (13+1)=2391484 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3-1)
    exact (G_sub_one 3 (13+1) (by decide)).trans (by norm_num)
  have h1 : sig 34359738368=68719476735 := sig_0
  have h2 : sig (3^13)=2391484 := (gpow (by decide : (3:ℕ).Prime) 13).trans hg
  have h3 : sig (34359738368*3^13)=sig 34359738368*sig (3^13) := sigmul (by norm_num)
  calc
    _ = sig (34359738368*3^13) := congrArg sig hEq.symm
    _ = sig 34359738368*sig (3^13) := h3
    _ = 68719476735*2391484 := congrArg₂ (·*·) h1 h2
    _ = 164341529100124740 := by norm_num

theorem sig_2 : sig 1369513028852121600=5094587402103866940 := by
  have hEq : (54780521154084864:ℕ)*5^2=1369513028852121600 := by norm_num
  have hg : G 5 (2+1)=31 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5-1)
    exact (G_sub_one 5 (2+1) (by decide)).trans (by norm_num)
  have h1 : sig 54780521154084864=164341529100124740 := sig_1
  have h2 : sig (5^2)=31 := (gpow (by decide : (5:ℕ).Prime) 2).trans hg
  have h3 : sig (54780521154084864*5^2)=sig 54780521154084864*sig (5^2) := sigmul (by norm_num)
  calc
    _ = sig (54780521154084864*5^2) := congrArg sig hEq.symm
    _ = sig 54780521154084864*sig (5^2) := h3
    _ = 164341529100124740*31 := congrArg₂ (·*·) h1 h2
    _ = 5094587402103866940 := by norm_num

theorem sig_3 : sig 23017405475917607731200=99894669780452622959520 := by
  have hEq : (1369513028852121600:ℕ)*7^5=23017405475917607731200 := by norm_num
  have hg : G 7 (5+1)=19608 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<7-1)
    exact (G_sub_one 7 (5+1) (by decide)).trans (by norm_num)
  have h1 : sig 1369513028852121600=5094587402103866940 := sig_2
  have h2 : sig (7^5)=19608 := (gpow (by decide : (7:ℕ).Prime) 5).trans hg
  have h3 : sig (1369513028852121600*7^5)=sig 1369513028852121600*sig (7^5) := sigmul (by norm_num)
  calc
    _ = sig (1369513028852121600*7^5) := congrArg sig hEq.symm
    _ = sig 1369513028852121600*sig (7^5) := h3
    _ = 5094587402103866940*19608 := congrArg₂ (·*·) h1 h2
    _ = 99894669780452622959520 := by norm_num

theorem sig_4 : sig 30636166688446335890227200=146245796558582640012737280 := by
  have hEq : (23017405475917607731200:ℕ)*11^3=30636166688446335890227200 := by norm_num
  have hg : G 11 (3+1)=1464 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11-1)
    exact (G_sub_one 11 (3+1) (by decide)).trans (by norm_num)
  have h1 : sig 23017405475917607731200=99894669780452622959520 := sig_3
  have h2 : sig (11^3)=1464 := (gpow (by decide : (11:ℕ).Prime) 3).trans hg
  have h3 : sig (23017405475917607731200*11^3)=sig 23017405475917607731200*sig (11^3) := sigmul (by norm_num)
  calc
    _ = sig (23017405475917607731200*11^3) := congrArg sig hEq.symm
    _ = sig 23017405475917607731200*sig (11^3) := h3
    _ = 99894669780452622959520*1464 := congrArg₂ (·*·) h1 h2
    _ = 146245796558582640012737280 := by norm_num

theorem sig_5 : sig 520814833703587710133862400=2632424338054487520229271040 := by
  have hEq : (30636166688446335890227200:ℕ)*17^1=520814833703587710133862400 := by norm_num
  have hg : G 17 (1+1)=18 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<17-1)
    exact (G_sub_one 17 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 30636166688446335890227200=146245796558582640012737280 := sig_4
  have h2 : sig (17^1)=18 := (gpow (by decide : (17:ℕ).Prime) 1).trans hg
  have h3 : sig (30636166688446335890227200*17^1)=sig 30636166688446335890227200*sig (17^1) := sigmul (by norm_num)
  calc
    _ = sig (30636166688446335890227200*17^1) := congrArg sig hEq.symm
    _ = sig 30636166688446335890227200*sig (17^1) := h3
    _ = 146245796558582640012737280*18 := congrArg₂ (·*·) h1 h2
    _ = 2632424338054487520229271040 := by norm_num

theorem sig_6 : sig 188014154966995163358324326400=1002953672798759745207352266240 := by
  have hEq : (520814833703587710133862400:ℕ)*19^2=188014154966995163358324326400 := by norm_num
  have hg : G 19 (2+1)=381 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<19-1)
    exact (G_sub_one 19 (2+1) (by decide)).trans (by norm_num)
  have h1 : sig 520814833703587710133862400=2632424338054487520229271040 := sig_5
  have h2 : sig (19^2)=381 := (gpow (by decide : (19:ℕ).Prime) 2).trans hg
  have h3 : sig (520814833703587710133862400*19^2)=sig 520814833703587710133862400*sig (19^2) := sigmul (by norm_num)
  calc
    _ = sig (520814833703587710133862400*19^2) := congrArg sig hEq.symm
    _ = sig 520814833703587710133862400*sig (19^2) := h3
    _ = 2632424338054487520229271040*381 := congrArg₂ (·*·) h1 h2
    _ = 1002953672798759745207352266240 := by norm_num

theorem sig_7 : sig 180681602923282351987349677670400=995932997089168426990900800376320 := by
  have hEq : (188014154966995163358324326400:ℕ)*31^2=180681602923282351987349677670400 := by norm_num
  have hg : G 31 (2+1)=993 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<31-1)
    exact (G_sub_one 31 (2+1) (by decide)).trans (by norm_num)
  have h1 : sig 188014154966995163358324326400=1002953672798759745207352266240 := sig_6
  have h2 : sig (31^2)=993 := (gpow (by decide : (31:ℕ).Prime) 2).trans hg
  have h3 : sig (188014154966995163358324326400*31^2)=sig 188014154966995163358324326400*sig (31^2) := sigmul (by norm_num)
  calc
    _ = sig (188014154966995163358324326400*31^2) := congrArg sig hEq.symm
    _ = sig 188014154966995163358324326400*sig (31^2) := h3
    _ = 1002953672798759745207352266240*993 := congrArg₂ (·*·) h1 h2
    _ = 995932997089168426990900800376320 := by norm_num

theorem sig_8 : sig 247353114401973539870681708730777600=1401277726904459976776197426129482240 := by
  have hEq : (180681602923282351987349677670400:ℕ)*37^2=247353114401973539870681708730777600 := by norm_num
  have hg : G 37 (2+1)=1407 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<37-1)
    exact (G_sub_one 37 (2+1) (by decide)).trans (by norm_num)
  have h1 : sig 180681602923282351987349677670400=995932997089168426990900800376320 := sig_7
  have h2 : sig (37^2)=1407 := (gpow (by decide : (37:ℕ).Prime) 2).trans hg
  have h3 : sig (180681602923282351987349677670400*37^2)=sig 180681602923282351987349677670400*sig (37^2) := sigmul (by norm_num)
  calc
    _ = sig (180681602923282351987349677670400*37^2) := congrArg sig hEq.symm
    _ = sig 180681602923282351987349677670400*sig (37^2) := h3
    _ = 995932997089168426990900800376320*1407 := congrArg₂ (·*·) h1 h2
    _ = 1401277726904459976776197426129482240 := by norm_num

theorem sig_9 : sig 10141477690480915134697950057961881600=58853664529987319024600291897438254080 := by
  have hEq : (247353114401973539870681708730777600:ℕ)*41^1=10141477690480915134697950057961881600 := by norm_num
  have hg : G 41 (1+1)=42 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<41-1)
    exact (G_sub_one 41 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 247353114401973539870681708730777600=1401277726904459976776197426129482240 := sig_8
  have h2 : sig (41^1)=42 := (gpow (by decide : (41:ℕ).Prime) 1).trans hg
  have h3 : sig (247353114401973539870681708730777600*41^1)=sig 247353114401973539870681708730777600*sig (41^1) := sigmul (by norm_num)
  calc
    _ = sig (247353114401973539870681708730777600*41^1) := congrArg sig hEq.symm
    _ = sig 247353114401973539870681708730777600*sig (41^1) := h3
    _ = 1401277726904459976776197426129482240*42 := congrArg₂ (·*·) h1 h2
    _ = 58853664529987319024600291897438254080 := by norm_num

theorem sig_10 : sig 436083540690679350792011852492360908800=2589561239319442037082412843487283179520 := by
  have hEq : (10141477690480915134697950057961881600:ℕ)*43^1=436083540690679350792011852492360908800 := by norm_num
  have hg : G 43 (1+1)=44 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<43-1)
    exact (G_sub_one 43 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 10141477690480915134697950057961881600=58853664529987319024600291897438254080 := sig_9
  have h2 : sig (43^1)=44 := (gpow (by decide : (43:ℕ).Prime) 1).trans hg
  have h3 : sig (10141477690480915134697950057961881600*43^1)=sig 10141477690480915134697950057961881600*sig (43^1) := sigmul (by norm_num)
  calc
    _ = sig (10141477690480915134697950057961881600*43^1) := congrArg sig hEq.symm
    _ = sig 10141477690480915134697950057961881600*sig (43^1) := h3
    _ = 58853664529987319024600291897438254080*44 := congrArg₂ (·*·) h1 h2
    _ = 2589561239319442037082412843487283179520 := by norm_num

theorem sig_11 : sig 26601095982131440398312723002034015436800=160552796837805406299109596296211557130240 := by
  have hEq : (436083540690679350792011852492360908800:ℕ)*61^1=26601095982131440398312723002034015436800 := by norm_num
  have hg : G 61 (1+1)=62 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<61-1)
    exact (G_sub_one 61 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 436083540690679350792011852492360908800=2589561239319442037082412843487283179520 := sig_10
  have h2 : sig (61^1)=62 := (gpow (by decide : (61:ℕ).Prime) 1).trans hg
  have h3 : sig (436083540690679350792011852492360908800*61^1)=sig 436083540690679350792011852492360908800*sig (61^1) := sigmul (by norm_num)
  calc
    _ = sig (436083540690679350792011852492360908800*61^1) := congrArg sig hEq.symm
    _ = sig 436083540690679350792011852492360908800*sig (61^1) := h3
    _ = 2589561239319442037082412843487283179520*62 := congrArg₂ (·*·) h1 h2
    _ = 160552796837805406299109596296211557130240 := by norm_num

theorem sig_12 : sig 1782273430802806506686952441136279034265600=10917590184970767628339452548142385884856320 := by
  have hEq : (26601095982131440398312723002034015436800:ℕ)*67^1=1782273430802806506686952441136279034265600 := by norm_num
  have hg : G 67 (1+1)=68 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<67-1)
    exact (G_sub_one 67 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 26601095982131440398312723002034015436800=160552796837805406299109596296211557130240 := sig_11
  have h2 : sig (67^1)=68 := (gpow (by decide : (67:ℕ).Prime) 1).trans hg
  have h3 : sig (26601095982131440398312723002034015436800*67^1)=sig 26601095982131440398312723002034015436800*sig (67^1) := sigmul (by norm_num)
  calc
    _ = sig (26601095982131440398312723002034015436800*67^1) := congrArg sig hEq.symm
    _ = sig 26601095982131440398312723002034015436800*sig (67^1) := h3
    _ = 160552796837805406299109596296211557130240*68 := congrArg₂ (·*·) h1 h2
    _ = 10917590184970767628339452548142385884856320 := by norm_num

theorem sig_13 : sig 130105960448604874988147528202948369501388800=807901673687836804497119488562536555479367680 := by
  have hEq : (1782273430802806506686952441136279034265600:ℕ)*73^1=130105960448604874988147528202948369501388800 := by norm_num
  have hg : G 73 (1+1)=74 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<73-1)
    exact (G_sub_one 73 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 1782273430802806506686952441136279034265600=10917590184970767628339452548142385884856320 := sig_12
  have h2 : sig (73^1)=74 := (gpow (by decide : (73:ℕ).Prime) 1).trans hg
  have h3 : sig (1782273430802806506686952441136279034265600*73^1)=sig 1782273430802806506686952441136279034265600*sig (73^1) := sigmul (by norm_num)
  calc
    _ = sig (1782273430802806506686952441136279034265600*73^1) := congrArg sig hEq.symm
    _ = sig 1782273430802806506686952441136279034265600*sig (73^1) := h3
    _ = 10917590184970767628339452548142385884856320*74 := congrArg₂ (·*·) h1 h2
    _ = 807901673687836804497119488562536555479367680 := by norm_num

theorem sig_14 : sig 10798794717234204624016244840844714668615270400=67863740589778291577758037039253070660266885120 := by
  have hEq : (130105960448604874988147528202948369501388800:ℕ)*83^1=10798794717234204624016244840844714668615270400 := by norm_num
  have hg : G 83 (1+1)=84 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<83-1)
    exact (G_sub_one 83 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 130105960448604874988147528202948369501388800=807901673687836804497119488562536555479367680 := sig_13
  have h2 : sig (83^1)=84 := (gpow (by decide : (83:ℕ).Prime) 1).trans hg
  have h3 : sig (130105960448604874988147528202948369501388800*83^1)=sig 130105960448604874988147528202948369501388800*sig (83^1) := sigmul (by norm_num)
  calc
    _ = sig (130105960448604874988147528202948369501388800*83^1) := congrArg sig hEq.symm
    _ = sig 130105960448604874988147528202948369501388800*sig (83^1) := h3
    _ = 807901673687836804497119488562536555479367680*84 := congrArg₂ (·*·) h1 h2
    _ = 67863740589778291577758037039253070660266885120 := by norm_num

theorem sig_15 : sig 1177068624178528304017770687652073898879064473600=7465011464875612073553384074317837772629357363200 := by
  have hEq : (10798794717234204624016244840844714668615270400:ℕ)*109^1=1177068624178528304017770687652073898879064473600 := by norm_num
  have hg : G 109 (1+1)=110 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<109-1)
    exact (G_sub_one 109 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 10798794717234204624016244840844714668615270400=67863740589778291577758037039253070660266885120 := sig_14
  have h2 : sig (109^1)=110 := (gpow (by decide : (109:ℕ).Prime) 1).trans hg
  have h3 : sig (10798794717234204624016244840844714668615270400*109^1)=sig 10798794717234204624016244840844714668615270400*sig (109^1) := sigmul (by norm_num)
  calc
    _ = sig (10798794717234204624016244840844714668615270400*109^1) := congrArg sig hEq.symm
    _ = sig 10798794717234204624016244840844714668615270400*sig (109^1) := h3
    _ = 67863740589778291577758037039253070660266885120*110 := congrArg₂ (·*·) h1 h2
    _ = 7465011464875612073553384074317837772629357363200 := by norm_num

theorem sig_16 : sig 149487715270673094610256877331813385157641188147200=955521467504078345414833161512683234896557742489600 := by
  have hEq : (1177068624178528304017770687652073898879064473600:ℕ)*127^1=149487715270673094610256877331813385157641188147200 := by norm_num
  have hg : G 127 (1+1)=128 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<127-1)
    exact (G_sub_one 127 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 1177068624178528304017770687652073898879064473600=7465011464875612073553384074317837772629357363200 := sig_15
  have h2 : sig (127^1)=128 := (gpow (by decide : (127:ℕ).Prime) 1).trans hg
  have h3 : sig (1177068624178528304017770687652073898879064473600*127^1)=sig 1177068624178528304017770687652073898879064473600*sig (127^1) := sigmul (by norm_num)
  calc
    _ = sig (1177068624178528304017770687652073898879064473600*127^1) := congrArg sig hEq.symm
    _ = sig 1177068624178528304017770687652073898879064473600*sig (127^1) := h3
    _ = 7465011464875612073553384074317837772629357363200*128 := congrArg₂ (·*·) h1 h2
    _ = 955521467504078345414833161512683234896557742489600 := by norm_num

theorem sig_17 : sig 24366497589119714421471871005085581780695513667993600=156705520670668848648032638488080050523035469768294400 := by
  have hEq : (149487715270673094610256877331813385157641188147200:ℕ)*163^1=24366497589119714421471871005085581780695513667993600 := by norm_num
  have hg : G 163 (1+1)=164 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<163-1)
    exact (G_sub_one 163 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 149487715270673094610256877331813385157641188147200=955521467504078345414833161512683234896557742489600 := sig_16
  have h2 : sig (163^1)=164 := (gpow (by decide : (163:ℕ).Prime) 1).trans hg
  have h3 : sig (149487715270673094610256877331813385157641188147200*163^1)=sig 149487715270673094610256877331813385157641188147200*sig (163^1) := sigmul (by norm_num)
  calc
    _ = sig (149487715270673094610256877331813385157641188147200*163^1) := congrArg sig hEq.symm
    _ = sig 149487715270673094610256877331813385157641188147200*sig (163^1) := h3
    _ = 955521467504078345414833161512683234896557742489600*164 := congrArg₂ (·*·) h1 h2
    _ = 156705520670668848648032638488080050523035469768294400 := by norm_num

theorem sig_18 : sig 7480514759859752327391864398561273606673522696074035200=48265300366566005383594052654328655561094924688634675200 := by
  have hEq : (24366497589119714421471871005085581780695513667993600:ℕ)*307^1=7480514759859752327391864398561273606673522696074035200 := by norm_num
  have hg : G 307 (1+1)=308 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<307-1)
    exact (G_sub_one 307 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 24366497589119714421471871005085581780695513667993600=156705520670668848648032638488080050523035469768294400 := sig_17
  have h2 : sig (307^1)=308 := (gpow (by decide : (307:ℕ).Prime) 1).trans hg
  have h3 : sig (24366497589119714421471871005085581780695513667993600*307^1)=sig 24366497589119714421471871005085581780695513667993600*sig (307^1) := sigmul (by norm_num)
  calc
    _ = sig (24366497589119714421471871005085581780695513667993600*307^1) := congrArg sig hEq.symm
    _ = sig 24366497589119714421471871005085581780695513667993600*sig (307^1) := h3
    _ = 156705520670668848648032638488080050523035469768294400*308 := congrArg₂ (·*·) h1 h2
    _ = 48265300366566005383594052654328655561094924688634675200 := by norm_num

theorem sig_19 : sig 2476050385513578020366707115923781563808936012400505651200=16024079721699913787353225481237113646283514996626712166400 := by
  have hEq : (7480514759859752327391864398561273606673522696074035200:ℕ)*331^1=2476050385513578020366707115923781563808936012400505651200 := by norm_num
  have hg : G 331 (1+1)=332 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<331-1)
    exact (G_sub_one 331 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 7480514759859752327391864398561273606673522696074035200=48265300366566005383594052654328655561094924688634675200 := sig_18
  have h2 : sig (331^1)=332 := (gpow (by decide : (331:ℕ).Prime) 1).trans hg
  have h3 : sig (7480514759859752327391864398561273606673522696074035200*331^1)=sig 7480514759859752327391864398561273606673522696074035200*sig (331^1) := sigmul (by norm_num)
  calc
    _ = sig (7480514759859752327391864398561273606673522696074035200*331^1) := congrArg sig hEq.symm
    _ = sig 7480514759859752327391864398561273606673522696074035200*sig (331^1) := h3
    _ = 48265300366566005383594052654328655561094924688634675200*332 := congrArg₂ (·*·) h1 h2
    _ = 16024079721699913787353225481237113646283514996626712166400 := by norm_num

theorem sig_20 : sig 740856559799132165895902069448438757925707935334342895389900800=4803330065137601057155640810579193475269007604843833358863564800 := by
  have hEq : (2476050385513578020366707115923781563808936012400505651200:ℕ)*547^2=740856559799132165895902069448438757925707935334342895389900800 := by norm_num
  have hg : G 547 (2+1)=299757 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<547-1)
    exact (G_sub_one 547 (2+1) (by decide)).trans (by norm_num)
  have h1 : sig 2476050385513578020366707115923781563808936012400505651200=16024079721699913787353225481237113646283514996626712166400 := sig_19
  have h2 : sig (547^2)=299757 := (gpow (by decide : (547:ℕ).Prime) 2).trans hg
  have h3 : sig (2476050385513578020366707115923781563808936012400505651200*547^2)=sig 2476050385513578020366707115923781563808936012400505651200*sig (547^2) := sigmul (by norm_num)
  calc
    _ = sig (2476050385513578020366707115923781563808936012400505651200*547^2) := congrArg sig hEq.symm
    _ = sig 2476050385513578020366707115923781563808936012400505651200*sig (547^2) := h3
    _ = 16024079721699913787353225481237113646283514996626712166400*299757 := congrArg₂ (·*·) h1 h2
    _ = 4803330065137601057155640810579193475269007604843833358863564800 := by norm_num

theorem sig_21 : sig 454145071156868017694187968571892958608458964359952194874009190400=2949244659994487049093563457695624793815170669374113682342228787200 := by
  have hEq : (740856559799132165895902069448438757925707935334342895389900800:ℕ)*613^1=454145071156868017694187968571892958608458964359952194874009190400 := by norm_num
  have hg : G 613 (1+1)=614 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<613-1)
    exact (G_sub_one 613 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 740856559799132165895902069448438757925707935334342895389900800=4803330065137601057155640810579193475269007604843833358863564800 := sig_20
  have h2 : sig (613^1)=614 := (gpow (by decide : (613:ℕ).Prime) 1).trans hg
  have h3 : sig (740856559799132165895902069448438757925707935334342895389900800*613^1)=sig 740856559799132165895902069448438757925707935334342895389900800*sig (613^1) := sigmul (by norm_num)
  calc
    _ = sig (740856559799132165895902069448438757925707935334342895389900800*613^1) := congrArg sig hEq.symm
    _ = sig 740856559799132165895902069448438757925707935334342895389900800*sig (613^1) := h3
    _ = 4803330065137601057155640810579193475269007604843833358863564800*614 := congrArg₂ (·*·) h1 h2
    _ = 2949244659994487049093563457695624793815170669374113682342228787200 := by norm_num

theorem sig_22 : sig 496380562774456743339747449649079003759045648045427748997292045107200=3226473658033968831708358422719013524433796712295280368482398293196800 := by
  have hEq : (454145071156868017694187968571892958608458964359952194874009190400:ℕ)*1093^1=496380562774456743339747449649079003759045648045427748997292045107200 := by norm_num
  have hg : G 1093 (1+1)=1094 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<1093-1)
    exact (G_sub_one 1093 (1+1) (by decide)).trans (by norm_num)
  have h1 : sig 454145071156868017694187968571892958608458964359952194874009190400=2949244659994487049093563457695624793815170669374113682342228787200 := sig_21
  have h2 : sig (1093^1)=1094 := (gpow (by decide : (1093:ℕ).Prime) 1).trans hg
  have h3 : sig (454145071156868017694187968571892958608458964359952194874009190400*1093^1)=sig 454145071156868017694187968571892958608458964359952194874009190400*sig (1093^1) := sigmul (by norm_num)
  calc
    _ = sig (454145071156868017694187968571892958608458964359952194874009190400*1093^1) := congrArg sig hEq.symm
    _ = sig 454145071156868017694187968571892958608458964359952194874009190400*sig (1093^1) := h3
    _ = 2949244659994487049093563457695624793815170669374113682342228787200*1094 := congrArg₂ (·*·) h1 h2
    _ = 3226473658033968831708358422719013524433796712295280368482398293196800 := by norm_num

def T : ℕ := 496380562774456743339747449649079003759045648045427748997292045107200
theorem Tpos : 0<T := by norm_num [T]
theorem Tcop : T.Coprime 13 := by norm_num [T]
theorem T_ratio : sig T*2=13*T := by
  have h1 : sig T=3226473658033968831708358422719013524433796712295280368482398293196800 := sig_22
  have h2 : 3226473658033968831708358422719013524433796712295280368482398293196800*2=13*T := by norm_num [T]
  exact (congrArg (fun x : ℕ=>x*2) h1).trans h2
theorem T_product : T=(2^35)*(3^13)*(5^2)*(7^5)*(11^3)*(17^1)*(19^2)*(31^2)*(37^2)*(41^1)*(43^1)*(61^1)*(67^1)*(73^1)*(83^1)*(109^1)*(127^1)*(163^1)*(307^1)*(331^1)*(547^2)*(613^1)*(1093^1) := by norm_num [T]
/-- Certify just the required prime factor of a return gate, using a
single modular exponent test rather than enumerating all residues. -/
theorem gate_factor {p r k e M L : ℕ} (hr : r.Prime) (hk : k.Prime)
    (hp : 0<p) (hpr : ¬r∣p) (hM : r-1=k^e*M) (hTest : p^M%r≠1)
    (h : r∣G p L) : k∣L := by
  let _ : Fact r.Prime := ⟨hr⟩
  let g := orderOf (p:ZMod r)
  have hpR : (p:ZMod r)≠0 := fun h=>hpr ((ZMod.natCast_eq_zero_iff p r).mp h)
  have hOrd : g∣r-1 := ZMod.orderOf_dvd_card_sub_one hpR
  have hPow : (p:ZMod r)^L=1 := by
    have hEq := congrArg (fun n : ℕ=>(n:ZMod r)) (G_sub_one p L (by omega))
    have hG := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hEq
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos hp _)),Nat.cast_pow,Nat.cast_one] at hEq
    rw [hG,mul_zero] at hEq
    exact sub_eq_zero.mp hEq.symm
  have hGL : g∣L := orderOf_dvd_iff_pow_eq_one.mpr hPow
  by_contra hN
  have hNG : ¬k∣g := fun hd=>hN (hd.trans hGL)
  have hC := ((hk.coprime_iff_not_dvd.mpr hNG).pow_left e).symm
  rw [hM] at hOrd
  have hGM := hC.dvd_of_dvd_mul_left hOrd
  have hOne : (p:ZMod r)^M=1 := orderOf_dvd_iff_pow_eq_one.mp hGM
  apply hTest
  have hCast : ((p^M:ℕ):ZMod r)=((1:ℕ):ZMod r) := by simpa using hOne
  have hm := (ZMod.natCast_eq_natCast_iff _ _ r).mp hCast
  change p^M%r=1%r at hm
  simpa [Nat.mod_eq_of_lt hr.one_lt] using hm

theorem gate_2 {L : ℕ} : 2∣G 13 L → 2∣L :=
  by
  intro h
  apply Nat.dvd_of_mod_eq_zero
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [G_mod_one (by decide : 1<2) (by decide : 13%2=1)] at hm
  exact hm
theorem gate_3 {L : ℕ} : 3∣G 13 L → 3∣L :=
  by
  intro h
  apply Nat.dvd_of_mod_eq_zero
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [G_mod_one (by decide : 1<3) (by decide : 13%3=1)] at hm
  exact hm
theorem gate_5 {L : ℕ} : 5∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=2) (M:=1) (by decide) (by decide)
theorem gate_7 {L : ℕ} : 7∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=3) (by decide) (by decide)
theorem gate_11 {L : ℕ} : 11∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=5) (by decide) (by decide)
theorem gate_17 {L : ℕ} : 17∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=4) (M:=1) (by decide) (by decide)
theorem gate_19 {L : ℕ} : 19∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=9) (by decide) (by decide)
theorem gate_31 {L : ℕ} : 31∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=15) (by decide) (by decide)
theorem gate_37 {L : ℕ} : 37∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=2) (M:=9) (by decide) (by decide)
theorem gate_41 {L : ℕ} : 41∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=3) (M:=5) (by decide) (by decide)
theorem gate_43 {L : ℕ} : 43∣G 13 L → 3∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=14) (by decide) (by decide)
theorem gate_61 {L : ℕ} : 61∣G 13 L → 3∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=20) (by decide) (by decide)
theorem gate_67 {L : ℕ} : 67∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=33) (by decide) (by decide)
theorem gate_73 {L : ℕ} : 73∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=3) (M:=9) (by decide) (by decide)
theorem gate_83 {L : ℕ} : 83∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=41) (by decide) (by decide)
theorem gate_109 {L : ℕ} : 109∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=2) (M:=27) (by decide) (by decide)
theorem gate_127 {L : ℕ} : 127∣G 13 L → 3∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=2) (M:=14) (by decide) (by decide)
theorem gate_163 {L : ℕ} : 163∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=81) (by decide) (by decide)
theorem gate_307 {L : ℕ} : 307∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=153) (by decide) (by decide)
theorem gate_331 {L : ℕ} : 331∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=165) (by decide) (by decide)
theorem gate_547 {L : ℕ} : 547∣G 13 L → 3∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=182) (by decide) (by decide)
theorem gate_613 {L : ℕ} : 613∣G 13 L → 2∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=2) (M:=153) (by decide) (by decide)
theorem gate_1093 {L : ℕ} : 1093∣G 13 L → 3∣L :=
  gate_factor (by decide) (by decide) (by decide) (by decide) (e:=1) (M:=364) (by decide) (by decide)


/-- All odd return gates of the amplifier support are multiples of 3.
Therefore it avoids every odd source length not divisible by 3. -/
theorem avoid {L : ℕ} (hO : Odd L) (h3 : ¬3∣L) : (G 13 L).Coprime T := by
  have h2 : ¬2∣L := by have := Nat.odd_iff.mp hO;intro h;have := Nat.mod_eq_zero_of_dvd h;omega
  have h2c : (G 13 L).Coprime (2^35) := (((by decide : (2:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_2 hd))).symm).pow_right _
  have h3c : (G 13 L).Coprime (3^13) := (((by decide : (3:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_3 hd))).symm).pow_right _
  have h5c : (G 13 L).Coprime (5^2) := (((by decide : (5:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_5 hd))).symm).pow_right _
  have h7c : (G 13 L).Coprime (7^5) := (((by decide : (7:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_7 hd))).symm).pow_right _
  have h11c : (G 13 L).Coprime (11^3) := (((by decide : (11:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_11 hd))).symm).pow_right _
  have h17c : (G 13 L).Coprime (17^1) := (((by decide : (17:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_17 hd))).symm).pow_right _
  have h19c : (G 13 L).Coprime (19^2) := (((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_19 hd))).symm).pow_right _
  have h31c : (G 13 L).Coprime (31^2) := (((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_31 hd))).symm).pow_right _
  have h37c : (G 13 L).Coprime (37^2) := (((by decide : (37:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_37 hd))).symm).pow_right _
  have h41c : (G 13 L).Coprime (41^1) := (((by decide : (41:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_41 hd))).symm).pow_right _
  have h43c : (G 13 L).Coprime (43^1) := (((by decide : (43:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_43 hd))).symm).pow_right _
  have h61c : (G 13 L).Coprime (61^1) := (((by decide : (61:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_61 hd))).symm).pow_right _
  have h67c : (G 13 L).Coprime (67^1) := (((by decide : (67:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_67 hd))).symm).pow_right _
  have h73c : (G 13 L).Coprime (73^1) := (((by decide : (73:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_73 hd))).symm).pow_right _
  have h83c : (G 13 L).Coprime (83^1) := (((by decide : (83:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_83 hd))).symm).pow_right _
  have h109c : (G 13 L).Coprime (109^1) := (((by decide : (109:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_109 hd))).symm).pow_right _
  have h127c : (G 13 L).Coprime (127^1) := (((by decide : (127:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_127 hd))).symm).pow_right _
  have h163c : (G 13 L).Coprime (163^1) := (((by decide : (163:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_163 hd))).symm).pow_right _
  have h307c : (G 13 L).Coprime (307^1) := (((by decide : (307:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_307 hd))).symm).pow_right _
  have h331c : (G 13 L).Coprime (331^1) := (((by decide : (331:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_331 hd))).symm).pow_right _
  have h547c : (G 13 L).Coprime (547^2) := (((by decide : (547:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_547 hd))).symm).pow_right _
  have h613c : (G 13 L).Coprime (613^1) := (((by decide : (613:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h2 (gate_613 hd))).symm).pow_right _
  have h1093c : (G 13 L).Coprime (1093^1) := (((by decide : (1093:ℕ).Prime).coprime_iff_not_dvd.mpr (fun hd=>h3 (gate_1093 hd))).symm).pow_right _
  exact Eq.mpr (congrArg (fun n : ℕ => (G 13 L).Coprime n) T_product) (((((((((((((((((((((((h2c).mul_right h3c).mul_right h5c).mul_right h7c).mul_right h11c).mul_right h17c).mul_right h19c).mul_right h31c).mul_right h37c).mul_right h41c).mul_right h43c).mul_right h61c).mul_right h67c).mul_right h73c).mul_right h83c).mul_right h109c).mul_right h127c).mul_right h163c).mul_right h307c).mul_right h331c).mul_right h547c).mul_right h613c).mul_right h1093c)


/-- The known 13/2 block has no prime support above 1093. -/
theorem T_coprime_large {r : ℕ} (hr : r.Prime) (h : 1093<r) : r.Coprime T := by
  have h2 : r.Coprime (2^35) := ((Nat.coprime_primes hr (by decide : (2:ℕ).Prime)).mpr (by omega)).pow_right _
  have h3 : r.Coprime (3^13) := ((Nat.coprime_primes hr (by decide : (3:ℕ).Prime)).mpr (by omega)).pow_right _
  have h5 : r.Coprime (5^2) := ((Nat.coprime_primes hr (by decide : (5:ℕ).Prime)).mpr (by omega)).pow_right _
  have h7 : r.Coprime (7^5) := ((Nat.coprime_primes hr (by decide : (7:ℕ).Prime)).mpr (by omega)).pow_right _
  have h11 : r.Coprime (11^3) := ((Nat.coprime_primes hr (by decide : (11:ℕ).Prime)).mpr (by omega)).pow_right _
  have h17 : r.Coprime (17^1) := ((Nat.coprime_primes hr (by decide : (17:ℕ).Prime)).mpr (by omega)).pow_right _
  have h19 : r.Coprime (19^2) := ((Nat.coprime_primes hr (by decide : (19:ℕ).Prime)).mpr (by omega)).pow_right _
  have h31 : r.Coprime (31^2) := ((Nat.coprime_primes hr (by decide : (31:ℕ).Prime)).mpr (by omega)).pow_right _
  have h37 : r.Coprime (37^2) := ((Nat.coprime_primes hr (by decide : (37:ℕ).Prime)).mpr (by omega)).pow_right _
  have h41 : r.Coprime (41^1) := ((Nat.coprime_primes hr (by decide : (41:ℕ).Prime)).mpr (by omega)).pow_right _
  have h43 : r.Coprime (43^1) := ((Nat.coprime_primes hr (by decide : (43:ℕ).Prime)).mpr (by omega)).pow_right _
  have h61 : r.Coprime (61^1) := ((Nat.coprime_primes hr (by decide : (61:ℕ).Prime)).mpr (by omega)).pow_right _
  have h67 : r.Coprime (67^1) := ((Nat.coprime_primes hr (by decide : (67:ℕ).Prime)).mpr (by omega)).pow_right _
  have h73 : r.Coprime (73^1) := ((Nat.coprime_primes hr (by decide : (73:ℕ).Prime)).mpr (by omega)).pow_right _
  have h83 : r.Coprime (83^1) := ((Nat.coprime_primes hr (by decide : (83:ℕ).Prime)).mpr (by omega)).pow_right _
  have h109 : r.Coprime (109^1) := ((Nat.coprime_primes hr (by decide : (109:ℕ).Prime)).mpr (by omega)).pow_right _
  have h127 : r.Coprime (127^1) := ((Nat.coprime_primes hr (by decide : (127:ℕ).Prime)).mpr (by omega)).pow_right _
  have h163 : r.Coprime (163^1) := ((Nat.coprime_primes hr (by decide : (163:ℕ).Prime)).mpr (by omega)).pow_right _
  have h307 : r.Coprime (307^1) := ((Nat.coprime_primes hr (by decide : (307:ℕ).Prime)).mpr (by omega)).pow_right _
  have h331 : r.Coprime (331^1) := ((Nat.coprime_primes hr (by decide : (331:ℕ).Prime)).mpr (by omega)).pow_right _
  have h547 : r.Coprime (547^2) := ((Nat.coprime_primes hr (by decide : (547:ℕ).Prime)).mpr (by omega)).pow_right _
  have h613 : r.Coprime (613^1) := ((Nat.coprime_primes hr (by decide : (613:ℕ).Prime)).mpr (by omega)).pow_right _
  have h1093 : r.Coprime (1093^1) := ((Nat.coprime_primes hr (by decide : (1093:ℕ).Prime)).mpr (by omega)).pow_right _
  exact Eq.mpr (congrArg (fun n : ℕ=>r.Coprime n) T_product) (((((((((((((((((((((((h2).mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h17).mul_right h19).mul_right h31).mul_right h37).mul_right h41).mul_right h43).mul_right h61).mul_right h67).mul_right h73).mul_right h83).mul_right h109).mul_right h127).mul_right h163).mul_right h307).mul_right h331).mul_right h547).mul_right h613).mul_right h1093)

#print axioms T_ratio
#print axioms avoid
#print axioms T_coprime_large
end ThirteenAmpData

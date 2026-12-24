import RevisitForestRepair
import RevisitDecision
namespace RevisitFundedAmplifier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitForestRepair
set_option maxHeartbeats 9000000

/-- A fully funded helper bank may increase an already-used
prime row using credits from its own descendants. A multiple
of the old length preserves every previous numerator factor.
It is not necessary to exclude the powered base from the
original helper forest. -/
theorem divisibility_amplifier {H F s d:ℕ} (hH:0<H) (hs:s.Prime)
    (hLength:v s H+1∣d)
    (hPay:H*s^d∣F*sig H):
    sig H∣sig (H*s^d)∧H*s^d∣F*sig (H*s^d):=by
  obtain ⟨R,hR,hC,hForm⟩:=RevisitDecision.factor_split hH hs
  let e:=v s H
  have hNew:H*s^d=s^(e+d)*R:=by rw [hForm,pow_add];unfold e;ring
  have hDiv:e+1∣e+d+1:=by
    have hh:=Nat.dvd_add (dvd_refl (e+1)) hLength
    simpa [add_assoc,add_comm d 1] using hh
  have hG:G s (e+1)∣G s (e+d+1):=by
    obtain ⟨k,hk⟩:=hDiv
    rw [hk,G_times]
    exact dvd_mul_right _ _
  have hSig:sig H=G s (e+1)*sig R:=by rw [hForm,sigmul (hC.pow_left _),gpow hs]
  have hSig':sig (H*s^d)=G s (e+d+1)*sig R:=by rw [hNew,sigmul (hC.pow_left _),gpow hs]
  have hD:sig H∣sig (H*s^d):=by rw [hSig,hSig'];exact Nat.mul_dvd_mul hG (dvd_refl _)
  exact ⟨hD,hPay.trans (Nat.mul_dvd_mul_left F hD)⟩

/-- A paid odd bank upgraded at an odd helper can be reused
as a binary amplifier. The post-upgrade source-neutrality and
binary budget are the only new resource checks; all original
funding conditions were inherited. -/
theorem amplifier_repair {p q a b L H s d:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2)
    (hs:s.Prime) (hs2:s≠2) (hsp:s≠p) (hsq:s≠q)
    (hLength:v s H+1∣d) (hPay:H*s^d∣G q (b+1)*sig H)
    (hBin:2^(L-1)∣G q (b+1)*sig (H*s^d))
    (hQuiet:v q (sig (H*s^d))=0) (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig (H*s^d))+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hC:s.Coprime (p*q):=((Nat.coprime_primes hs hp).mpr hsp).mul_right
    ((Nat.coprime_primes hs hq).mpr hsq)
  have hC2:s.Coprime 2:=(Nat.coprime_primes hs Nat.prime_two).mpr hs2
  have hPaid:=(divisibility_amplifier hH hs hLength hPay).2
  exact source_bank_repair hp hq hne hp3 hq3 ha hb hL (Nat.mul_pos hH (pow_pos hs.pos _))
    (hHC.mul_left (hC.pow_left _)) (hH2.mul_left (hC2.pow_left _))
    hPaid hBin hQuiet hBinaryQuiet hTargetQuiet

#print axioms divisibility_amplifier
#print axioms amplifier_repair
end RevisitFundedAmplifier

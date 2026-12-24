import RevisitCompositeBankCatalyst
namespace RevisitCompositeCoupling
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- A canonical row increment followed by purchase of any disjoint
part Y of its produced geometric factor, not necessarily prime.
A temporary prime whose successor pays C makes the reduced
coupled stock exchange D→E reversible. -/
theorem coupled_bank_equiv {n x Y r R D E C c k e d A:ℕ}
    (hx:x.Prime) (hr:r.Prime) (hxr:x≠r)
    (hR:0<R) (hY0:0<Y)
    (hxR:x.Coprime R) (hYr:Y.Coprime r) (hYR:Y.Coprime R)
    (hxY:x.Coprime Y) (hrR:r.Coprime R)
    (hd:0<d) (hDiv:d∣e+1)
    (hPay:x^d∣D*C) (hY:A*Y*G x d=G x (e+d+1))
    (hD:D*C*G x d=x^d*G x (e+1)) (hE:E*C=A*sig Y) (hc:r+1=C*c):
    Reach n (x^(e+d)*Y*R) (E*r*k) ↔
      Reach n (x^e*R) (D*r*k):=by
  obtain ⟨j,hBank⟩:=RevisitSelfStock.self_stock r hr.pos
  have hS:sig r=r+1:=sigprime hr
  exact RevisitCompositeBankCatalyst.coupled_bank_catalyst hx hr.pos hBank hR hY0 hxR hYr hYR hxY ((Nat.coprime_primes hx hr).mpr hxr) hrR hd hDiv hPay hY hD hE (hS.trans hc)

#print axioms coupled_bank_equiv
end RevisitCompositeCoupling

import FastRectFan
import WideBenes
namespace SelectionProjection.Certificate

def fastBenesStage (w S d : ℕ) : ℕ :=
  swapMasked (swapMasked w (fastRect 65535 S) d) (fastRect S 65535) (16*d)

def fastRouteWord (w : ℕ) : Route→ℕ
  | []=>w
  | (d,S)::xs=>fastBenesStage (fastRouteWord w xs) S d

theorem fastBenesStage_eq (w S d : ℕ) :
    fastBenesStage w S d=benesStage w S d := by
  simp [fastBenesStage,benesStage,fastRect_eq]

theorem fastRouteWord_eq (w : ℕ) (xs : Route) :
    fastRouteWord w xs=routeWord w xs := by
  induction xs with
  | nil=>rfl
  | cons p xs ih =>
    rcases p with ⟨d,S⟩
    simp [fastRouteWord,routeWord,fastBenesStage_eq,ih]

def fastBenesRefCheck (n m P Q S : ℕ) (embed : Array ℕ) (xs : Route) : Bool :=
  let e:=fun i=>embed[i]!%n
  xs.all (fun p=>decide (stageValid p.2 p.1)) &&
  allNat m (fun i=> S.testBit (e i) && decide (routeMap xs (e i)<m)) &&
  let A:=P &&& fastRect S S
  decide (A &&& fastRouteWord Q xs=A)

theorem fastBenesRefCheck_eq (n m P Q S : ℕ) (embed : Array ℕ) (xs : Route) :
    fastBenesRefCheck n m P Q S embed xs=benesRefCheck n m P Q S embed xs := by
  simp [fastBenesRefCheck,benesRefCheck,fastRect_eq,fastRouteWord_eq]

#print axioms fastBenesRefCheck_eq
end SelectionProjection.Certificate

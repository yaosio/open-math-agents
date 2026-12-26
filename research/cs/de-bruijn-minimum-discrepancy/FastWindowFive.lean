import ChunkedFinite
import Mathlib.Data.Nat.ModEq
namespace FastWindowFive
open ChunkedFinite
set_option maxHeartbeats 0

def field (x i n:Nat):Nat := (x/5^i)%5^n

theorem field_one (x i:Nat):field x i 1=(x/5^i)%5:=rfl

theorem field_succ (x i n:Nat):field x i (n+1)=field x i 1+5*field x (i+1) n := by
  unfold field
  rw [show 5^(n+1)=5*5^n by rw [Nat.pow_succ,Nat.mul_comm],
    show 5^(i+1)=5^i*5 by rw [Nat.pow_succ], ←Nat.div_div_eq_div_mul]
  change (x/5^i)%(5*5^n) = (x/5^i)%5+5*((x/5^i/5)%5^n)
  conv_lhs => rw [←Nat.mod_add_div ((x/5^i)%(5*5^n)) 5]
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]

theorem field_congr {x y i j n:Nat} (h:∀ t<n,field x (i+t) 1=field y (j+t) 1):
    field x i n=field y j n:=by
  induction n generalizing i j with
  | zero => simp [field,Nat.mod_one]
  | succ n ih =>
    rw [field_succ x i n,field_succ y j n,show field x i 1=field y j 1 from by simpa using h 0 (by omega)]
    have J:=ih (i:=i+1) (j:=j+1) (fun t ht=>by simpa [Nat.add_assoc] using h (1+t) (by omega))
    rw [J]

def pair (x y:Nat):Nat := x%(5^125)+(5^125)*y

theorem pair_low_mod (x y:Nat):(pair x y)%(5^125)=x%(5^125):=by
  simp [pair,Nat.add_mul_mod_self_left]

theorem pair_high_div (x y:Nat):(pair x y)/(5^125)=y:=by
  unfold pair
  rw [Nat.add_mul_div_left _ _ (by decide)]
  simp [Nat.div_eq_of_lt (Nat.mod_lt x (by decide:0<5^125))]

theorem field_mod {x i b:Nat} (h:i+1≤b):
    field (x%5^b) i 1=field x i 1:=by
  have hd:5^(i+1)∣5^b:=by
    exact Nat.pow_dvd_pow 5 h
  have E:5^(i+1)=5^i*5:=by rw [Nat.pow_succ]
  unfold field
  change (x%5^b)/5^i%5=x/5^i%5
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,←E]
  rw [Nat.mod_mod_of_dvd _ hd]

theorem pair_low (x y i:Nat) (h:i<125):
    field (pair x y) i 1=field x i 1:=by
  rw [←field_mod (x:=pair x y) (b:=125) (by omega),pair_low_mod,field_mod (by omega)]

theorem pair_high (x y i:Nat):
    field (pair x y) (125+i) 1=field y i 1:=by
  unfold field
  rw [Nat.pow_add,←Nat.div_div_eq_div_mul,pair_high_div]

def localLetter (d:Data) (B i:Nat):Nat :=field (chunk d ((i/125)%B)) (i%125) 1

def window (d:Data) (B i n:Nat):Nat :=
  field (pair (chunk d ((i/125)%B)) (chunk d ((i/125+1)%B))) (i%125) n

theorem div_mod_block (i B:Nat) : (i%(125*B))/125=(i/125)%B := by
  exact Nat.mod_mul_right_div_self i 125 B

theorem mod_mod_block (i B:Nat) : (i%(125*B))%125=i%125 := by
  exact Nat.mod_mul_right_mod i 125 B

def letter5 (d:Data) (B i:Nat):Fin 5 :=
  ⟨localLetter d B i, Nat.mod_lt _ (by decide)⟩

theorem local_eq (d:Data) (B i:Nat):
    (letter5 d B i).val=localLetter d B i := rfl

theorem letter5_periodic (d:Data) (B i:Nat) :
    letter5 d B (i+125*B)=letter5 d B i := by
  apply Fin.ext
  change localLetter d B (i+125*B)=localLetter d B i
  unfold localLetter
  rw [Nat.add_mul_div_left i B (by decide : 0<125),Nat.add_mod_right,
    show (i+125*B)%125=i%125 by omega]

theorem field_window_letter (d:Data) (B i t:Nat) (ht:t<125):
    field (pair (chunk d ((i/125)%B)) (chunk d ((i/125+1)%B))) (i%125+t) 1 =
    localLetter d B (i+t) := by
  have hi:i%125<125:=Nat.mod_lt _ (by decide)
  unfold localLetter
  by_cases H:i%125+t<125
  · rw [pair_low _ _ _ H]
    have H1:(i+t)/125=i/125:=by omega
    have H2:(i+t)%125=i%125+t:=by omega
    rw [H1,H2]
  · have E:i%125+t=125+(i%125+t-125):=by omega
    rw [E,pair_high]
    have H1:(i+t)/125=i/125+1:=by omega
    have H2:(i+t)%125=i%125+t-125:=by omega
    rw [H1,H2]

theorem window_congr {d:Data} {B i j n:Nat} (hn:n≤125)
    (h:∀ t<n,letter5 d B (i+t)=letter5 d B (j+t)):
    window d B i n=window d B j n:=by
  unfold window
  apply field_congr
  intro t ht
  rw [field_window_letter _ _ _ _ (by omega),field_window_letter _ _ _ _ (by omega),
    ←local_eq,←local_eq,h t ht]

end FastWindowFive
#print axioms FastWindowFive.window_congr

import ChunkedFast
import Mathlib.Data.Nat.ModEq
namespace FastWindow
open ChunkedFinite
set_option maxHeartbeats 0

def field (x i n:Nat):Nat := (x/4^i)%4^n

theorem field_one (x i:Nat):field x i 1=(x/4^i)%4:=rfl

theorem field_succ (x i n:Nat):field x i (n+1)=field x i 1+4*field x (i+1) n := by
  unfold field
  rw [show 4^(n+1)=4*4^n by rw [Nat.pow_succ,Nat.mul_comm],
    show 4^(i+1)=4^i*4 by rw [Nat.pow_succ], ←Nat.div_div_eq_div_mul]
  change (x/4^i)%(4*4^n) = (x/4^i)%4+4*((x/4^i/4)%4^n)
  conv_lhs => rw [←Nat.mod_add_div ((x/4^i)%(4*4^n)) 4]
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]

theorem field_congr {x y i j n:Nat} (h:∀ t<n,field x (i+t) 1=field y (j+t) 1):
    field x i n=field y j n:=by
  induction n generalizing i j with
  | zero => simp [field,Nat.mod_one]
  | succ n ih =>
    rw [field_succ x i n,field_succ y j n,show field x i 1=field y j 1 from by simpa using h 0 (by omega)]
    have J:=ih (i:=i+1) (j:=j+1) (fun t ht=>by simpa [Nat.add_assoc] using h (1+t) (by omega))
    rw [J]

def pair (x y:Nat):Nat := x%(4^64)+(4^64)*y

theorem pair_low_mod (x y:Nat):(pair x y)%(4^64)=x%(4^64):=by
  simp [pair,Nat.add_mul_mod_self_left]

theorem pair_high_div (x y:Nat):(pair x y)/(4^64)=y:=by
  unfold pair
  rw [Nat.add_mul_div_left _ _ (by decide)]
  simp [Nat.div_eq_of_lt (Nat.mod_lt x (by decide:0<4^64))]

theorem field_mod {x i b:Nat} (h:i+1≤b):
    field (x%4^b) i 1=field x i 1:=by
  have hd:4^(i+1)∣4^b:=by
    exact Nat.pow_dvd_pow 4 h
  have E:4^(i+1)=4^i*4:=by rw [Nat.pow_succ]
  unfold field
  change (x%4^b)/4^i%4=x/4^i%4
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,←E]
  rw [Nat.mod_mod_of_dvd _ hd]

theorem pair_low (x y i:Nat) (h:i<64):
    field (pair x y) i 1=field x i 1:=by
  rw [←field_mod (x:=pair x y) (b:=64) (by omega),pair_low_mod,field_mod (by omega)]

theorem pair_high (x y i:Nat):
    field (pair x y) (64+i) 1=field y i 1:=by
  unfold field
  rw [Nat.pow_add,←Nat.div_div_eq_div_mul,pair_high_div]

def localLetter (d:Data) (B i:Nat):Nat :=field (chunk d ((i/64)%B)) (i%64) 1

def window (d:Data) (B i n:Nat):Nat :=
  field (pair (chunk d ((i/64)%B)) (chunk d ((i/64+1)%B))) (i%64) n

theorem div_mod_block (i B:Nat) : (i%(64*B))/64=(i/64)%B := by
  exact Nat.mod_mul_right_div_self i 64 B

theorem mod_mod_block (i B:Nat) : (i%(64*B))%64=i%64 := by
  exact Nat.mod_mul_right_mod i 64 B

theorem local_eq (d:Data) (B i:Nat):
    (letter d (64*B) i).val=localLetter d B i := by
  change digit d 2 (i%(64*B))=localLetter d B i
  unfold digit localLetter field
  rw [div_mod_block,mod_mod_block,Nat.pow_mul]
  rfl

theorem field_window_letter (d:Data) (B i t:Nat) (ht:t<64):
    field (pair (chunk d ((i/64)%B)) (chunk d ((i/64+1)%B))) (i%64+t) 1 =
    localLetter d B (i+t) := by
  have hi:i%64<64:=Nat.mod_lt _ (by decide)
  unfold localLetter
  by_cases H:i%64+t<64
  · rw [pair_low _ _ _ H]
    have H1:(i+t)/64=i/64:=by omega
    have H2:(i+t)%64=i%64+t:=by omega
    rw [H1,H2]
  · have E:i%64+t=64+(i%64+t-64):=by omega
    rw [E,pair_high]
    have H1:(i+t)/64=i/64+1:=by omega
    have H2:(i+t)%64=i%64+t-64:=by omega
    rw [H1,H2]

theorem window_congr {d:Data} {B i j n:Nat} (hn:n≤64)
    (h:∀ t<n,letter d (64*B) (i+t)=letter d (64*B) (j+t)):
    window d B i n=window d B j n:=by
  unfold window
  apply field_congr
  intro t ht
  rw [field_window_letter _ _ _ _ (by omega),field_window_letter _ _ _ _ (by omega),
    ←local_eq,←local_eq,h t ht]

end FastWindow
#print axioms FastWindow.window_congr

import SystemBridge
import CyclicLatin
import CycleEndpoint
namespace ZigzagSystem
open PathDouble CycleSplice LatinProlong IsoCore CyclicLatin

def v (m i:Nat) : Nat := if i%2=0 then if i=0 then 0 else m-i/2 else i/2+1
def d (m i:Nat) : Nat := if i%2=0 then i+1 else m-(i+1)

theorem v_bound {m i:Nat} (hm:1<m) (hi:i<m) : v m i<m := by
  unfold v
  split
  · split <;> omega
  · omega

def zig {m:Nat} (hm:1<m) (i:Fin m) : Fin m := ⟨v m i.val,v_bound hm i.isLt⟩

theorem zig_inj {m:Nat} (hm:1<m) (he:m%2=0) : Function.Injective (zig hm) := by
  intro a b H
  have h : v m a.val=v m b.val := congrArg Fin.val H
  have ha:=a.isLt; have hb:=b.isLt
  apply Fin.ext
  unfold v at h
  by_cases A:a.val%2=0 <;> by_cases B:b.val%2=0 <;> by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;>
    simp [A,B,A0,B0] at h <;> omega

theorem zig_surj {m:Nat} (hm:1<m) (he:m%2=0) : Function.Surjective (zig hm) := by
  intro a;have ha:=a.isLt
  by_cases h0:a.val=0
  · exact ⟨⟨0,by omega⟩,Fin.ext (by simp [zig,v,h0])⟩
  · by_cases h:a.val≤m/2
    · let i:Fin m:=⟨2*a.val-1,by omega⟩
      refine ⟨i,Fin.ext ?_⟩
      have H:i.val%2≠0:=by simp [i]; omega
      change v m i.val=a.val
      simp [v,H,i]
      omega
    · let i:Fin m:=⟨2*(m-a.val),by omega⟩
      refine ⟨i,Fin.ext ?_⟩
      have H:i.val%2=0:=by simp [i]
      have H0:i.val≠0:=by simp [i]; omega
      change v m i.val=a.val
      simp [v,H,H0,i]
      omega

theorem d_nonzero {m i:Nat} (hi:i+1<m) : 0<d m i ∧ d m i<m := by
  unfold d;split <;> omega

theorem d_inj {m i j:Nat} (he:m%2=0) (hi:i+1<m) (hj:j+1<m)
    (h:d m i=d m j) : i=j := by
  unfold d at h
  by_cases A:i%2=0 <;> by_cases B:j%2=0 <;> simp [A,B] at h <;> omega

theorem d_surj {m a:Nat} (he:m%2=0) (ha:0<a) (hb:a<m) :
    ∃ i,i+1<m ∧ d m i=a := by
  by_cases H:a%2=0
  · refine ⟨m-a-1,by omega,?_⟩
    have H1:(m-a-1)%2≠0:=by omega
    simp [d,H1]
    omega
  · refine ⟨a-1,by omega,?_⟩
    have H1:(a-1)%2=0:=by omega
    simp [d,H1]
    omega

theorem v_step {m i:Nat} (hm:1<m) (hi:i+1<m) :
    v m (i+1)=(v m i+d m i)%m := by
  by_cases H:i%2=0
  · have H1:(i+1)%2≠0:=by omega
    by_cases H0:i=0
    · subst i
      simp [v,d,Nat.mod_eq_of_lt (by omega : 1<m)]
    · simp only [v,d,H,H1,H0,if_true,if_false]
      have E:m-i/2+(i+1)=m+((i+1)/2+1):=by omega
      rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : (i+1)/2+1<m)]
  · have H1:(i+1)%2=0:=by omega
    have H0:i+1≠0:=by omega
    simp only [v,d,H,H1,H0,if_true,if_false]
    have Hlt:i/2+1+(m-(i+1))<m:=by omega
    rw [Nat.mod_eq_of_lt Hlt]
    omega

theorem zig_step {m i:Nat} (hm:1<m) (hi:i+1<m) :
    zig hm ⟨i+1,hi⟩ = zig hm ⟨i,by omega⟩ + (⟨d m i,(d_nonzero hi).2⟩:Fin m) := by
  apply Fin.ext
  exact v_step hm hi

def row {m:Nat} (hm:1<m) (a:Fin m) : List (Fin m) :=
  List.ofFn (fun i=>a+zig hm i)

def mid (m:Nat) (hm:1<m) : Fin m := ⟨m/2,by omega⟩

theorem row_get {m:Nat} (hm:1<m) (a:Fin m) (i:Nat) (hi:i<m) :
    (row hm a)[i]'(by simpa [row] using hi)=a+zig hm ⟨i,hi⟩ := by
  unfold row
  rw [List.getElem_ofFn]

theorem zig_start {m:Nat} (hm:1<m) : zig hm ⟨0,by omega⟩ = CyclicOrder.zero m hm := by rfl

theorem zig_last {m:Nat} (hm:1<m) (he:m%2=0) :
    zig hm ⟨m-1,by omega⟩=mid m hm := by
  apply Fin.ext
  change v m (m-1)=m/2
  have H:(m-1)%2≠0:=by omega
  simp [v,H]
  omega

theorem row_start {m:Nat} (hm:1<m) (a:Fin m) : (row hm a).head?=some a := by
  rw [List.head?_eq_getElem?,row,List.getElem?_ofFn,dif_pos (by omega : 0<m),zig_start,CyclicOrder.add_zero]

theorem row_end {m:Nat} (hm:1<m) (he:m%2=0) (a:Fin m) : (row hm a).getLast?=some (a+mid m hm) := by
  rw [List.getLast?_eq_getElem?,row,List.length_ofFn,List.getElem?_ofFn,dif_pos (by omega : m-1<m),zig_last hm he]

theorem row_nodup {m:Nat} (hm:1<m) (he:m%2=0) (a:Fin m) : (row hm a).Nodup :=
  CyclicOrder.nodup_ofFn _ (fun _ _ h=>zig_inj hm he ((latin_add_row a).1 h))

theorem row_full {m:Nat} (hm:1<m) (he:m%2=0) (a b:Fin m) : b∈row hm a := by
  obtain ⟨c,hc⟩:=(latin_add_row a).2 b
  obtain ⟨i,hi⟩:=zig_surj hm he c
  exact List.mem_ofFn.mpr ⟨i,by simp [hi,hc]⟩

theorem row_cover {m:Nat} (hm:1<m) (he:m%2=0) (a b:Fin m) (hne:a≠b) :
    Unique (fun s=>(a,b)∈chain (row hm s)) := by
  let delta:=b-a
  have Hdelta : a+delta=b := by rw [add_comm]; exact sub_add_right b a
  have hpos : 0<delta.val := by
    by_cases h:delta.val=0
    · have H : delta=CyclicOrder.zero m hm := Fin.ext h
      rw [H,CyclicOrder.add_zero] at Hdelta
      exact False.elim (hne Hdelta)
    · omega
  obtain ⟨i,hi,hd⟩:=d_surj he hpos delta.isLt
  have Hd : (⟨d m i,(d_nonzero hi).2⟩:Fin m)=delta := Fin.ext hd
  let z0:=zig hm (⟨i,by omega⟩:Fin m)
  let s:=a-z0
  have Hs:s+z0=a:=sub_add_right a z0
  have Hs1 : s+zig hm ⟨i+1,hi⟩=b := by
    rw [zig_step hm hi,Hd,←add_assoc]
    exact Hs ▸ Hdelta
  refine ⟨s,?_ ,?_⟩
  · apply (CyclicOrder.chain_get _ _ _).2
    refine ⟨i,by simpa [row] using hi,?_,?_⟩
    · rw [row_get hm s i (by omega)]
      exact Hs
    · rw [row_get hm s (i+1) hi]
      exact Hs1
  · intro t ht
    obtain ⟨j,hj,hja,hjb⟩:=(CyclicOrder.chain_get _ _ _).1 ht
    have hj':j+1<m:=by simpa [row] using hj
    rw [row_get hm t j (by omega)] at hja
    rw [row_get hm t (j+1) hj',zig_step hm hj',←add_assoc,hja] at hjb
    have H : (⟨d m j,(d_nonzero hj').2⟩:Fin m)=delta :=
      (latin_add_row a).1 (hjb.trans Hdelta.symm)
    have Hj : j=i := d_inj he hj' hi ((congrArg Fin.val H).trans hd.symm)
    subst j
    exact (latin_add_col z0).1 (hja.trans Hs.symm)

def build (m:Nat) (hm:1<m) (he:m%2=0) : System (Fin m) where
  row:=row hm
  finish:=fun a=>a+mid m hm
  start_eq:=row_start hm
  finish_eq:=row_end hm he
  nodup:=row_nodup hm he
  full:=row_full hm he
  finish_bij:=latin_add_col _
  cover:=row_cover hm he

end ZigzagSystem

#print axioms ZigzagSystem.build

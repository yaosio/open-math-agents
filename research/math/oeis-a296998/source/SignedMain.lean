import Count4
namespace GridResult

private theorem shift_eq (n k : ℕ) (hn:21<n) (hk:k≤21) : n-21+(21-k)=n-k := by omega

theorem recurrence_backward (f : ℕ → ℤ) (n : ℕ) (hn : 21<n)
    (hr : GridCount.recurrence f (n-21) = 0) :
    f n = 3*f (n-1) - f (n-2) - 3*f (n-3) + f (n-4) - 3*f (n-5) + 8*f (n-6) - 2*f (n-8) - 2*f (n-9) - 10*f (n-10) + 10*f (n-11) + 2*f (n-12) + 2*f (n-13) - 8*f (n-15) + 3*f (n-16) - f (n-17) + 3*f (n-18) + f (n-19) - 3*f (n-20) + f (n-21) := by
  unfold GridCount.recurrence at hr
  have h0 : n-21+21 = n := by simpa using shift_eq n 0 hn (by decide)
  have h1 : n-21+20 = n-1 := by simpa only [Nat.reduceSub] using shift_eq n 1 hn (by decide)
  have h2 : n-21+19 = n-2 := by simpa only [Nat.reduceSub] using shift_eq n 2 hn (by decide)
  have h3 : n-21+18 = n-3 := by simpa only [Nat.reduceSub] using shift_eq n 3 hn (by decide)
  have h4 : n-21+17 = n-4 := by simpa only [Nat.reduceSub] using shift_eq n 4 hn (by decide)
  have h5 : n-21+16 = n-5 := by simpa only [Nat.reduceSub] using shift_eq n 5 hn (by decide)
  have h6 : n-21+15 = n-6 := by simpa only [Nat.reduceSub] using shift_eq n 6 hn (by decide)
  have h8 : n-21+13 = n-8 := by simpa only [Nat.reduceSub] using shift_eq n 8 hn (by decide)
  have h9 : n-21+12 = n-9 := by simpa only [Nat.reduceSub] using shift_eq n 9 hn (by decide)
  have h10 : n-21+11 = n-10 := by simpa only [Nat.reduceSub] using shift_eq n 10 hn (by decide)
  have h11 : n-21+10 = n-11 := by simpa only [Nat.reduceSub] using shift_eq n 11 hn (by decide)
  have h12 : n-21+9 = n-12 := by simpa only [Nat.reduceSub] using shift_eq n 12 hn (by decide)
  have h13 : n-21+8 = n-13 := by simpa only [Nat.reduceSub] using shift_eq n 13 hn (by decide)
  have h15 : n-21+6 = n-15 := by simpa only [Nat.reduceSub] using shift_eq n 15 hn (by decide)
  have h16 : n-21+5 = n-16 := by simpa only [Nat.reduceSub] using shift_eq n 16 hn (by decide)
  have h17 : n-21+4 = n-17 := by simpa only [Nat.reduceSub] using shift_eq n 17 hn (by decide)
  have h18 : n-21+3 = n-18 := by simpa only [Nat.reduceSub] using shift_eq n 18 hn (by decide)
  have h19 : n-21+2 = n-19 := by simpa only [Nat.reduceSub] using shift_eq n 19 hn (by decide)
  have h20 : n-21+1 = n-20 := by simpa only [Nat.reduceSub] using shift_eq n 20 hn (by decide)
  simp only [h0,h1,h2,h3,h4,h5,h6,h8,h9,h10,h11,h12,h13,h15,h16,h17,h18,h19,h20] at hr
  linarith only [hr]

theorem signed_main (n : ℕ) (hn : 21<n) :
    (a n n : ℤ) =
      3*(a (n-1) (n-1) : ℤ) - (a (n-2) (n-2) : ℤ) - 3*(a (n-3) (n-3) : ℤ) + (a (n-4) (n-4) : ℤ) - 3*(a (n-5) (n-5) : ℤ) + 8*(a (n-6) (n-6) : ℤ) - 2*(a (n-8) (n-8) : ℤ) - 2*(a (n-9) (n-9) : ℤ) - 10*(a (n-10) (n-10) : ℤ) + 10*(a (n-11) (n-11) : ℤ) + 2*(a (n-12) (n-12) : ℤ) + 2*(a (n-13) (n-13) : ℤ) - 8*(a (n-15) (n-15) : ℤ) + 3*(a (n-16) (n-16) : ℤ) - (a (n-17) (n-17) : ℤ) + 3*(a (n-18) (n-18) : ℤ) + (a (n-19) (n-19) : ℤ) - 3*(a (n-20) (n-20) : ℤ) + (a (n-21) (n-21) : ℤ) :=
  recurrence_backward (fun n => (a n n : ℤ)) n hn
    (correct_recurrence (n-21) (by omega))

#print axioms signed_main
end GridResult

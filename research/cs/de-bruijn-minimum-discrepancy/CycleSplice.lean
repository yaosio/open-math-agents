import Lean

/-! List-level identities used in the cycle-factorization argument.
They state exactly which directed arcs change on a two- or three-way splice. -/
namespace CycleSplice

def chain {A : Type} : List A → List (A × A)
  | a :: b :: t => (a,b) :: chain (b::t)
  | _ => []

def closed {A : Type} (p : List A) (h : p ≠ []) : List (A × A) :=
  chain p ++ [(p.getLast h,p.head h)]

theorem chain_append {A : Type} (p q : List A) (hp : p ≠ []) (hq : q ≠ []) :
    chain (p++q) = chain p ++ [(p.getLast hp,q.head hq)] ++ chain q := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => simp at hq
      | cons b q => rfl
    | cons b p =>
      have h : b::p ≠ [] := by simp
      simp only [List.cons_append,chain,List.cons_append,List.getLast_cons h]
      apply congrArg (List.cons (a,b))
      simpa only [List.cons_append] using ih h

theorem two_cycle_join {A : Type} (p q : List A) (hp : p ≠ []) (hq : q ≠ [])
    (h : p++q ≠ []) :
    closed (p++q) h =
      chain p ++ [(p.getLast hp,q.head hq)] ++ chain q ++
      [(q.getLast hq,p.head hp)] := by
  unfold closed
  rw [chain_append p q hp hq]
  simp [List.getLast_append_right hq, List.head_append_left hp]

theorem three_cycle_join {A : Type} (p q r : List A) (hp : p ≠ []) (hq : q ≠ [])
    (hr : r ≠ []) (h : (p++q)++r ≠ []) :
    closed ((p++q)++r) h =
      chain p ++ [(p.getLast hp,q.head hq)] ++ chain q ++
      [(q.getLast hq,r.head hr)] ++ chain r ++ [(r.getLast hr,p.head hp)] := by
  have hpq : p++q ≠ [] := by
    cases p <;> simp_all
  unfold closed
  rw [chain_append (p++q) r hpq hr, chain_append p q hp hq]
  have hl : ((p++q)++r).getLast h = r.getLast hr := List.getLast_append_right hr
  rw [hl]
  simp [List.getLast_append_right hq, List.head_append_left hp]

end CycleSplice

#print axioms CycleSplice.chain_append
#print axioms CycleSplice.two_cycle_join
#print axioms CycleSplice.three_cycle_join

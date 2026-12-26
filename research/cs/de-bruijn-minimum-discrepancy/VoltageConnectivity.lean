import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic
namespace VoltageConnectivity
variable {V G:Type*} [AddCommGroup G]

/-- Walks in a voltage graph, including reversed edges. -/
inductive Path (E:V→V→G→Prop):V→V→G→Prop where
  | nil (v:V):Path E v v 0
  | edge 
      {u v:V} {d:G} : E u v d→Path E u v d
  | rev {u v:V} {d:G}:Path E u v d→Path E v u (-d)
  | join {u v w:V} {a b:G}:Path E u v a→Path E v w b→Path E u w (a+b)

def loops (E:V→V→G→Prop) (r:V):AddSubgroup G where
  carrier:={d|Path E r r d}
  zero_mem':=Path.nil r
  add_mem':=fun a b=>Path.join a b
  neg_mem':=fun a=>Path.rev a

def defects (E:V→V→G→Prop) (t:V→G):Set G :=
  {d | ∃ u v x,E u v x ∧ d=t u+x-t v}

theorem path_in_span (E:V→V→G→Prop) (t:V→G) {u v:V} {d:G}
    (h:Path E u v d):t u+d-t v ∈ AddSubgroup.closure (defects E t):=by
  induction h with
  | nil u=>simpa using (AddSubgroup.closure (defects E t)).zero_mem
  | @edge u v d h=>
    exact AddSubgroup.subset_closure ⟨u,v,d,h,rfl⟩
  | @rev u v d h ih=>
    convert (AddSubgroup.closure (defects E t)).neg_mem ih using 1 <;> abel
  | @join u v w a b h j ih ih' =>
    convert (AddSubgroup.closure (defects E t)).add_mem ih ih' using 1 <;> abel

/-- The subgroup of closed-walk voltages is exactly the subgroup generated
by fundamental edge defects relative to any chosen root-to-vertex paths. -/
theorem loop_span_eq (E:V→V→G→Prop) (r:V) (t:V→G)
    (ht:∀ v,Path E r v (t v)):
    loops E r=AddSubgroup.closure (defects E t):=by
  apply le_antisymm
  · intro d h
    have J:=path_in_span E t (show Path E r r d from h)
    convert J using 1 <;> abel
  · rw [AddSubgroup.closure_le]
    rintro d ⟨u,v,x,hE,rfl⟩
    change Path E r r (t u+x-t v)
    simpa only [sub_eq_add_neg] using (Path.join (Path.join (ht u) (Path.edge hE)) (Path.rev (ht v)))

/-- If the edge-defect voltages generate the group, every lifted offset at
every vertex is reachable from the root. -/
theorem all_reachable (E:V→V→G→Prop) (r:V) (t:V→G)
    (ht:∀ v,Path E r v (t v))
    (hspan:AddSubgroup.closure (defects E t)=⊤):
    ∀ v d,Path E r v d:=by
  intro v d
  have H:loops E r=⊤:=(loop_span_eq E r t ht).trans hspan
  have J:d-t v∈loops E r:=by rw [H];trivial
  have K:=Path.join (show Path E r r (d-t v) from J) (ht v)
  simpa using K

end VoltageConnectivity
#print axioms VoltageConnectivity.loop_span_eq
#print axioms VoltageConnectivity.all_reachable

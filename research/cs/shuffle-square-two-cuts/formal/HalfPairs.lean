import MonotonePath
import Mathlib.Data.List.Zip

namespace MonotonePath

/-- Pair the two ordered halves of a list of slot numbers. The two projections
have exactly the original multiplicities, and one monotone m-vertex path
supports all the pairs. This is the finite initial cone-cover argument. -/
theorem initial_support (l : List ℕ) (m h : ℕ) (hm : 0<m)
    (hlen : l.length = 2*h) (hsort : l.Pairwise (· ≤ ·))
    (hbound : ∀ i ∈ l, i<m) :
    ∃ s < m, ∃ path : List P, Walk (0,s) path (s,m-1) ∧
      ∃ pairs : List P, (∀ p ∈ pairs, p ∈ (0,s)::path) ∧
        ∀ i, (pairs.map Prod.fst).count i + (pairs.map Prod.snd).count i = l.count i := by
  let a := l.take h
  let b := l.drop h
  have ha : a.length=h := by simp [a,hlen]; omega
  have hb : b.length=h := by simp [b,hlen]; omega
  let pairs := a.zip b
  have hfst : pairs.map Prod.fst = a := List.map_fst_zip (by omega)
  have hsnd : pairs.map Prod.snd = b := List.map_snd_zip (by omega)
  have hp : pairs.Pairwise below := by
    have h1 : (pairs.map Prod.fst).Pairwise (· ≤ ·) := by rw [hfst]; exact hsort.take
    have h2 : (pairs.map Prod.snd).Pairwise (· ≤ ·) := by rw [hsnd]; exact hsort.drop
    exact (List.pairwise_map.mp h1).and (List.pairwise_map.mp h2)
  have hcounts (i : ℕ) : (pairs.map Prod.fst).count i+(pairs.map Prod.snd).count i=l.count i := by
    rw [hfst,hsnd,← List.count_append]
    simp [a,b]
  by_cases h0 : h=0
  · have he : pairs=[] := by simp [pairs,a,h0]
    obtain ⟨path,hp⟩ := exists_walk (0,0) (0,m-1) (by constructor <;> simp)
    exact ⟨0,hm,path,hp,pairs,by simp [he],hcounts⟩
  · have hn : b ≠ [] := by
      intro he; rw [he] at hb; simp at hb; omega
    obtain ⟨s,tail,hs⟩ := List.exists_cons_of_ne_nil hn
    have hsmem : s∈l.drop h := by change s∈b; simp [hs]
    have hsl : s∈l := List.mem_of_mem_drop hsmem
    have hsm := hbound s hsl
    have hbpair : b.Pairwise (· ≤ ·) := hsort.drop
    rw [hs,List.pairwise_cons] at hbpair
    have hlow : ∀ p∈pairs, below (0,s) p := by
      intro p hp
      have hbmem : p.2∈b := by rw [← hsnd]; exact List.mem_map_of_mem hp
      rw [hs,List.mem_cons] at hbmem
      exact ⟨Nat.zero_le _, hbmem.elim (fun eq=>by rw [eq]) (hbpair.1 _)⟩
    have hhigh : ∀ p∈pairs, below p (s,m-1) := by
      intro p hp
      have haMem : p.1∈l.take h := by change p.1∈a; rw [← hfst]; exact List.mem_map_of_mem hp
      have hbMem : p.2∈l.drop h := by change p.2∈b; rw [← hsnd]; exact List.mem_map_of_mem hp
      exact ⟨hsort.rel_of_mem_take_of_mem_drop haMem hsmem, by
        have hh := hbound p.2 (List.mem_of_mem_drop hbMem)
        omega⟩
    obtain ⟨path,hw,hmem⟩ := extend_chain pairs (0,s) (s,m-1)
      ⟨Nat.zero_le _,by omega⟩ hp hlow hhigh
    exact ⟨s,hsm,path,hw,pairs,hmem,hcounts⟩

#print axioms initial_support
end MonotonePath

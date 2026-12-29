import IntervalCover
namespace IntervalCoverCertificates
open IntervalCover
set_option maxRecDepth 2000
def k4_0_C : List Clause := [[]]
def k4_0_t : Cert := (.leaf [])
theorem k4_0 : ∀ a : Nat → Bool, ∃ c ∈ k4_0_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_0_C k4_0_t (by decide)
def k4_1_C : List Clause := [[]]
def k4_1_t : Cert := (.leaf [])
theorem k4_1 : ∀ a : Nat → Bool, ∃ c ∈ k4_1_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_1_C k4_1_t (by decide)
def k4_2_C : List Clause := [[]]
def k4_2_t : Cert := (.leaf [])
theorem k4_2 : ∀ a : Nat → Bool, ∃ c ∈ k4_2_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_2_C k4_2_t (by decide)
def k4_3_C : List Clause := [[]]
def k4_3_t : Cert := (.leaf [])
theorem k4_3 : ∀ a : Nat → Bool, ∃ c ∈ k4_3_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_3_C k4_3_t (by decide)
def k4_4_C : List Clause := [[]]
def k4_4_t : Cert := (.leaf [])
theorem k4_4 : ∀ a : Nat → Bool, ∃ c ∈ k4_4_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_4_C k4_4_t (by decide)
def k4_5_C : List Clause := [[]]
def k4_5_t : Cert := (.leaf [])
theorem k4_5 : ∀ a : Nat → Bool, ∃ c ∈ k4_5_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_5_C k4_5_t (by decide)
def k4_6_C : List Clause := [[]]
def k4_6_t : Cert := (.leaf [])
theorem k4_6 : ∀ a : Nat → Bool, ∃ c ∈ k4_6_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_6_C k4_6_t (by decide)
def k4_7_C : List Clause := [[]]
def k4_7_t : Cert := (.leaf [])
theorem k4_7 : ∀ a : Nat → Bool, ∃ c ∈ k4_7_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_7_C k4_7_t (by decide)
def k4_8_C : List Clause := [[]]
def k4_8_t : Cert := (.leaf [])
theorem k4_8 : ∀ a : Nat → Bool, ∃ c ∈ k4_8_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers k4_8_C k4_8_t (by decide)
#print axioms k4_8
def cube_0_C : List Clause := [[], [(3, true), (4, true), (5, true), (6, true)]]
def cube_0_t : Cert := (.leaf [])
theorem cube_0 : ∀ a : Nat → Bool, ∃ c ∈ cube_0_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_0_C cube_0_t (by decide)
def cube_1_C : List Clause := [[(6, false)], [(2, false)], [(2, true), (3, true)], [(2, true), (6, true)]]
def cube_1_t : Cert := (.branch 6 (.branch 2 (.leaf [(2, true), (6, true)]) (.leaf [(2, false)])) (.leaf [(6, false)]))
theorem cube_1 : ∀ a : Nat → Bool, ∃ c ∈ cube_1_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_1_C cube_1_t (by decide)
def cube_2_C : List Clause := [[], [(6, false)], [(5, false)], [(4, false)], [(3, true), (4, true), (5, true), (6, true)]]
def cube_2_t : Cert := (.leaf [])
theorem cube_2 : ∀ a : Nat → Bool, ∃ c ∈ cube_2_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_2_C cube_2_t (by decide)
def cube_3_C : List Clause := [[], [(1, true), (4, true)], [(1, true), (5, true)]]
def cube_3_t : Cert := (.leaf [])
theorem cube_3 : ∀ a : Nat → Bool, ∃ c ∈ cube_3_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_3_C cube_3_t (by decide)
def cube_4_C : List Clause := [[], [(1, true), (4, true)], [(1, true), (5, true)]]
def cube_4_t : Cert := (.leaf [])
theorem cube_4 : ∀ a : Nat → Bool, ∃ c ∈ cube_4_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_4_C cube_4_t (by decide)
def cube_5_C : List Clause := [[(4, false)], [(6, false)], [(1, true), (4, true)], [(4, true), (6, true)], [(1, true), (4, false), (5, true)]]
def cube_5_t : Cert := (.branch 4 (.branch 6 (.leaf [(4, true), (6, true)]) (.leaf [(6, false)])) (.leaf [(4, false)]))
theorem cube_5 : ∀ a : Nat → Bool, ∃ c ∈ cube_5_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_5_C cube_5_t (by decide)
def cube_6_C : List Clause := [[(0, true), (5, true)], [(0, true), (4, true)], [(4, false), (5, false)], [(5, true), (6, true)], [(0, false), (6, false)], [(0, false), (5, false)]]
def cube_6_t : Cert := (.branch 0 (.branch 5 (.leaf [(0, true), (5, true)]) (.branch 4 (.leaf [(0, true), (4, true)]) (.leaf [(4, false), (5, false)]))) (.branch 6 (.branch 5 (.leaf [(5, true), (6, true)]) (.leaf [(0, false), (5, false)])) (.leaf [(0, false), (6, false)])))
theorem cube_6 : ∀ a : Nat → Bool, ∃ c ∈ cube_6_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_6_C cube_6_t (by decide)
def cube_7_C : List Clause := [[(5, false)], [(6, false)], [(0, true), (5, true)], [(5, true), (6, true)], [(0, true), (4, true), (5, false)]]
def cube_7_t : Cert := (.branch 5 (.branch 6 (.leaf [(5, true), (6, true)]) (.leaf [(6, false)])) (.leaf [(5, false)]))
theorem cube_7 : ∀ a : Nat → Bool, ∃ c ∈ cube_7_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_7_C cube_7_t (by decide)
def cube_8_C : List Clause := [[(6, false)], [(5, false)], [(0, true), (5, true)], [(0, true), (4, true)], [(4, false), (5, false)], [(0, false), (5, true), (6, true)]]
def cube_8_t : Cert := (.branch 6 (.branch 5 (.branch 0 (.leaf [(0, true), (5, true)]) (.leaf [(0, false), (5, true), (6, true)])) (.leaf [(5, false)])) (.leaf [(6, false)]))
theorem cube_8 : ∀ a : Nat → Bool, ∃ c ∈ cube_8_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers cube_8_C cube_8_t (by decide)
#print axioms cube_8
def dodecahedron_0_C : List Clause := [[], [(2, true), (4, true)], [(2, true), (9, true)], [(2, true), (17, true)], [(2, true), (4, true), (16, false)], [(6, true), (9, false), (14, true)], [(2, true), (9, true), (11, true), (15, true)], [(2, true), (6, true), (7, true), (11, true), (12, true), (16, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (13, true), (16, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (12, true), (15, true)]]
def dodecahedron_0_t : Cert := (.leaf [])
theorem dodecahedron_0 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_0_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_0_C dodecahedron_0_t (by decide)
def dodecahedron_1_C : List Clause := [[], [(16, false)], [(2, true), (4, true)], [(2, true), (9, true)], [(2, true), (17, true)], [(6, true), (14, true)], [(2, true), (4, true), (16, false)], [(2, true), (9, true), (11, true), (15, true)], [(2, true), (6, true), (7, true), (9, false), (11, true), (12, true), (16, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (13, true), (16, true)], [(2, true), (4, true), (9, true), (10, true), (15, true), (16, true), (17, true), (18, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (12, true), (15, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (12, true), (15, true), (18, false)]]
def dodecahedron_1_t : Cert := (.leaf [])
theorem dodecahedron_1 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_1_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_1_C dodecahedron_1_t (by decide)
def dodecahedron_2_C : List Clause := [[], [(2, true), (4, true)], [(2, true), (9, true)], [(2, true), (17, true)], [(6, true), (14, true)], [(2, true), (4, true), (16, false)], [(2, true), (9, true), (11, true), (15, true)], [(2, true), (6, true), (7, true), (11, true), (12, true), (16, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (13, true), (16, true)], [(2, true), (4, true), (6, true), (7, true), (9, true), (10, true), (12, true), (15, true)]]
def dodecahedron_2_t : Cert := (.leaf [])
theorem dodecahedron_2 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_2_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_2_C dodecahedron_2_t (by decide)
def dodecahedron_3_C : List Clause := [[(12, false)], [(4, false)], [(1, true), (13, true)], [(1, true), (16, true)], [(13, false), (15, false)], [(4, true), (13, true)], [(4, true), (12, true), (13, false)], [(9, true), (11, true), (12, true), (15, true)], [(1, true), (9, true), (13, true), (15, false), (17, true)], [(1, true), (9, true), (10, false), (13, true), (17, true)], [(1, true), (4, true), (5, true), (9, true), (10, true), (15, true)], [(1, true), (4, true), (5, true), (13, true), (17, true), (18, true)]]
def dodecahedron_3_t : Cert := (.branch 12 (.branch 4 (.branch 13 (.leaf [(4, true), (13, true)]) (.leaf [(4, true), (12, true), (13, false)])) (.leaf [(4, false)])) (.leaf [(12, false)]))
theorem dodecahedron_3 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_3_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_3_C dodecahedron_3_t (by decide)
def dodecahedron_4_C : List Clause := [[], [(1, true), (13, true)], [(1, true), (16, true)], [(13, false), (15, false)], [(4, true), (12, true), (13, false)], [(1, true), (9, true), (13, true), (15, false), (17, true)], [(1, true), (9, true), (10, false), (13, true), (17, true)], [(1, true), (4, true), (5, true), (9, true), (10, true), (15, true)], [(1, true), (4, true), (5, true), (13, true), (17, true), (18, true)]]
def dodecahedron_4_t : Cert := (.leaf [])
theorem dodecahedron_4 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_4_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_4_C dodecahedron_4_t (by decide)
def dodecahedron_5_C : List Clause := [[(12, false)], [(4, false)], [(1, true), (16, true)], [(1, true), (13, true)], [(4, true), (12, true)], [(13, false), (15, false)], [(1, true), (9, true), (13, true), (17, true)], [(9, true), (11, true), (12, true), (15, true)], [(1, true), (4, true), (5, true), (13, true), (17, true), (18, true)], [(1, true), (4, true), (5, true), (9, true), (10, true), (13, false), (15, true)]]
def dodecahedron_5_t : Cert := (.branch 12 (.branch 4 (.leaf [(4, true), (12, true)]) (.leaf [(4, false)])) (.leaf [(12, false)]))
theorem dodecahedron_5 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_5_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_5_C dodecahedron_5_t (by decide)
def dodecahedron_6_C : List Clause := [[], [(11, false)], [(18, false)], [(0, true), (6, true)], [(0, true), (11, true)], [(0, true), (15, true)], [(6, true), (18, true)], [(11, true), (13, true)], [(0, true), (6, true), (17, false)], [(8, true), (10, true), (11, false)], [(6, true), (16, false), (18, true)], [(0, true), (11, true), (13, true), (16, true), (17, false)], [(0, true), (11, true), (13, true), (14, false), (16, true)], [(0, true), (3, true), (8, true), (11, true), (16, true), (18, true)], [(0, true), (3, true), (8, true), (13, true), (14, true), (17, true)], [(6, true), (9, true), (10, true), (11, true), (12, true), (16, true)], [(0, true), (3, true), (6, true), (8, true), (11, true), (12, true), (14, true), (16, true)], [(0, true), (3, true), (6, true), (8, true), (9, true), (11, true), (12, true), (17, true)]]
def dodecahedron_6_t : Cert := (.leaf [])
theorem dodecahedron_6 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_6_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_6_C dodecahedron_6_t (by decide)
def dodecahedron_7_C : List Clause := [[(8, false)], [(10, false)], [(13, false)], [(0, true), (6, true)], [(0, true), (15, true)], [(0, true), (11, true)], [(11, false), (17, false)], [(11, false), (13, false)], [(6, true), (18, true)], [(11, true), (13, true)], [(13, false), (18, false)], [(0, true), (6, true), (16, false)], [(0, true), (6, true), (18, false)], [(0, true), (6, true), (17, false)], [(0, true), (6, true), (15, false)], [(0, true), (15, true), (18, false)], [(0, true), (11, true), (13, false)], [(8, true), (10, true), (11, false)], [(6, true), (16, false), (18, true)], [(11, true), (13, true), (16, false)], [(0, true), (11, true), (13, true), (16, true)], [(9, true), (10, true), (13, true), (15, false), (17, true)], [(0, true), (3, true), (8, true), (11, true), (16, true), (18, true)], [(6, true), (9, true), (10, true), (11, true), (12, true), (16, true)], [(0, true), (3, true), (8, true), (11, false), (13, true), (14, true), (17, true)], [(0, true), (3, true), (6, true), (8, true), (11, true), (12, true), (14, true), (16, true)], [(0, true), (6, true), (11, true), (12, true), (15, true), (16, true), (17, true), (18, true)]]
def dodecahedron_7_t : Cert := (.branch 8 (.branch 10 (.branch 13 (.branch 11 (.leaf [(11, true), (13, true)]) (.leaf [(8, true), (10, true), (11, false)])) (.leaf [(13, false)])) (.leaf [(10, false)])) (.leaf [(8, false)]))
theorem dodecahedron_7 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_7_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_7_C dodecahedron_7_t (by decide)
def dodecahedron_8_C : List Clause := [[], [(11, false)], [(10, false)], [(18, false)], [(0, true), (6, true)], [(0, true), (11, true)], [(0, true), (15, true)], [(8, true), (10, true)], [(6, true), (16, true)], [(9, true), (15, true)], [(9, true), (13, true)], [(6, true), (18, true)], [(0, true), (6, true), (17, false)], [(6, true), (16, true), (18, false)], [(6, true), (16, true), (17, false)], [(6, true), (15, false), (16, true)], [(6, true), (12, false), (16, true)], [(6, true), (12, true), (16, false)], [(0, true), (11, true), (13, true), (16, true), (17, false)], [(0, true), (11, true), (13, true), (14, false), (16, true)], [(0, true), (3, true), (8, true), (11, true), (16, true), (18, true)], [(0, true), (3, true), (8, true), (13, true), (14, true), (17, true)], [(6, true), (9, true), (12, true), (15, true), (17, true), (18, true)], [(0, true), (3, true), (6, true), (8, true), (11, true), (12, true), (14, true), (16, true)], [(0, true), (3, true), (6, true), (8, true), (9, true), (11, true), (12, true), (17, true)]]
def dodecahedron_8_t : Cert := (.leaf [])
theorem dodecahedron_8 : ∀ a : Nat → Bool, ∃ c ∈ dodecahedron_8_C, ∀ l ∈ c, a l.1 ≠ l.2 :=
  covers dodecahedron_8_C dodecahedron_8_t (by decide)
#print axioms dodecahedron_8
end IntervalCoverCertificates

-- Copyright (c) 2026 Jarett Dunn (@staccoverflow).
-- License: MIT OR Apache-2.0
-- Standalone zero-Mathlib Lean 4 (v4.37.1) kernel certificate for
-- R_3^*(B | M_2) >= 6: an explicit 3-coloring of B_5 \ {empty, [5]}
-- (elements 1..30 as 5-bit masks) with zero monochromatic induced M_2 = 2C_2.
--
-- Note: combined with the exact C++ B&B bound lambda_6(M_2) = 22/15
-- (m2_exact6_ab.cpp; not yet Lean-formalized), 3 * (22/15) = 22/5 < 5
-- yields R_3^*(B | M_2) = 6.

namespace R3StarLowerCert

/-- Proper subset test on bitmasks: a is a strict subset of b. -/
def isStrictSub (a b : Nat) : Bool :=
  (a &&& b == a) && (a != b)

/-- Comparability test on bitmasks: a <= b or b <= a. -/
def isComp (a b : Nat) : Bool :=
  (a &&& b == a) || (b &&& a == b)

/-- Ordered witness predicate for an induced M_2 = 2C_2:
    two disjoint strict 2-chains (a < b) and (c < d) with no cross comparability. -/
def isInduced2C2 (a b c d : Nat) : Bool :=
  isStrictSub a b &&
  isStrictSub c d &&
  (a != c) && (a != d) && (b != c) && (b != d) &&
  !isComp a c && !isComp a d && !isComp b c && !isComp b d

/-- All strict 2-chains (a, b) with a, b in xs. -/
def chainsOf (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap (fun a => (xs.filter (fun b => isStrictSub a b)).map (fun b => (a, b)))

/-- Kernel-decidable check that no two chains in xs form an induced M_2 = 2C_2. -/
def isClassFree (xs : List Nat) : Bool :=
  let cs := chainsOf xs
  cs.all (fun p => cs.all (fun q => !isInduced2C2 p.1 p.2 q.1 q.2))

/-- Explicit 3-coloring of B_5 \ {empty, [5]} (30 non-extremal subsets as bitmasks 1..30). -/
def c0 : List Nat := [1, 4, 16, 20, 23, 29, 30]
def c1 : List Nat := [7, 8, 9, 11, 13, 19, 21, 22, 25, 26, 27, 28]
def c2 : List Nat := [2, 3, 5, 6, 10, 12, 14, 15, 17, 18, 24]

def domain30 : List Nat := List.range' 1 30

/-- Exact element-wise partition check over 1..30. -/
def isPartition30 : Bool :=
  domain30.all (fun x =>
    let b0 := c0.contains x
    let b1 := c1.contains x
    let b2 := c2.contains x
    (b0 && !b1 && !b2) || (!b0 && b1 && !b2) || (!b0 && !b1 && b2))

/-- Every element in a class lies in [1, 30]. -/
def inDomain (xs : List Nat) : Bool :=
  xs.all (fun x => (1 <= x) && (x <= 30))

theorem class_sizes : c0.length = 7 ∧ c1.length = 12 ∧ c2.length = 11 := by
  decide

theorem classes_in_domain : inDomain c0 = true ∧ inDomain c1 = true ∧ inDomain c2 = true := by
  decide

theorem classes_nodup : c0.Nodup ∧ c1.Nodup ∧ c2.Nodup := by
  decide

theorem partition_ok : isPartition30 = true := by
  decide

theorem c0_free_bool : isClassFree c0 = true := by
  decide

theorem c1_free_bool : isClassFree c1 = true := by
  decide

theorem c2_free_bool : isClassFree c2 = true := by
  decide

/-- Soundness: if `isClassFree xs = true`, then no four elements of `xs` form an induced M_2. -/
theorem induced2C2_false_of_classFree (xs : List Nat) (h : isClassFree xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs, isInduced2C2 a b c d = false := by
  intro a ha b hb c hc d hd
  cases h1 : isStrictSub a b
  · unfold isInduced2C2
    simp [h1]
  · cases h2 : isStrictSub c d
    · unfold isInduced2C2
      simp [h2]
    · have hp : (a, b) ∈ chainsOf xs := by
        unfold chainsOf
        exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, h1⟩, rfl⟩⟩
      have hq : (c, d) ∈ chainsOf xs := by
        unfold chainsOf
        exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, h2⟩, rfl⟩⟩
      have hnot := List.all_eq_true.mp (List.all_eq_true.mp h (a, b) hp) (c, d) hq
      cases hv : isInduced2C2 a b c d
      · rfl
      · simp [hv] at hnot

theorem c0_induced2C2_free :
    ∀ a ∈ c0, ∀ b ∈ c0, ∀ c ∈ c0, ∀ d ∈ c0, isInduced2C2 a b c d = false :=
  induced2C2_false_of_classFree c0 c0_free_bool

theorem c1_induced2C2_free :
    ∀ a ∈ c1, ∀ b ∈ c1, ∀ c ∈ c1, ∀ d ∈ c1, isInduced2C2 a b c d = false :=
  induced2C2_false_of_classFree c1 c1_free_bool

theorem c2_induced2C2_free :
    ∀ a ∈ c2, ∀ b ∈ c2, ∀ c ∈ c2, ∀ d ∈ c2, isInduced2C2 a b c d = false :=
  induced2C2_false_of_classFree c2 c2_free_bool

/-- Full soundness statement for the B_5 \ {empty, [5]} 3-coloring lower bound certificate. -/
theorem b5_three_coloring_avoids_M2 :
    isPartition30 = true ∧
    (inDomain c0 = true ∧ inDomain c1 = true ∧ inDomain c2 = true) ∧
    (c0.Nodup ∧ c1.Nodup ∧ c2.Nodup) ∧
    (∀ a ∈ c0, ∀ b ∈ c0, ∀ c ∈ c0, ∀ d ∈ c0, isInduced2C2 a b c d = false) ∧
    (∀ a ∈ c1, ∀ b ∈ c1, ∀ c ∈ c1, ∀ d ∈ c1, isInduced2C2 a b c d = false) ∧
    (∀ a ∈ c2, ∀ b ∈ c2, ∀ c ∈ c2, ∀ d ∈ c2, isInduced2C2 a b c d = false) :=
  ⟨partition_ok, classes_in_domain, classes_nodup,
   c0_induced2C2_free, c1_induced2C2_free, c2_induced2C2_free⟩

end R3StarLowerCert

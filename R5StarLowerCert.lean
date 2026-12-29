/-
  Standalone zero-Mathlib Lean 4 (v4.37.1) certificate for R_5^*(B | M_2) >= 8.
  Proves an explicit 5-coloring of B_7 = 2^[7] \ {empty, [7]} (126 elements)
  has zero monochromatic induced M_2 = 2C_2.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/

namespace R5StarLowerCert

def isSub (a b : Nat) : Bool := (a &&& b) == a
def isLt (a b : Nat) : Bool := (a != b) && isSub a b
def isIncomp (a b : Nat) : Bool := !isSub a b && !isSub b a

def isInduced2C2 (a b c d : Nat) : Bool :=
  isLt a b && isLt c d &&
  isIncomp a c && isIncomp a d && isIncomp b c && isIncomp b d

def strictUpset (F : List Nat) (x : Nat) : List Nat :=
  F.filter (fun y => isLt x y)

def listSub (u v : List Nat) : Bool :=
  u.all (fun y => v.contains y)

def isFishburn (F : List Nat) : Bool :=
  F.all (fun x =>
    F.all (fun z =>
      let ux := strictUpset F x
      let uz := strictUpset F z
      listSub ux uz || listSub uz ux))

theorem fishburn_no_induced2C2 (F : List Nat) (hF : isFishburn F = true)
    (a b c d : Nat)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
    isInduced2C2 a b c d = false := by
  cases h : isInduced2C2 a b c d
  · rfl
  · exfalso
    simp only [isInduced2C2, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hab, hcd⟩, hac⟩, had⟩, hbc⟩, hbd⟩
    simp only [isFishburn, List.all_eq_true, Bool.or_eq_true] at hF
    have hpair := hF a ha c hc
    have hb_in_ua : b ∈ strictUpset F a := by
      simp only [strictUpset, List.mem_filter]; exact ⟨hb, hab⟩
    have hd_in_uc : d ∈ strictUpset F c := by
      simp only [strictUpset, List.mem_filter]; exact ⟨hd, hcd⟩
    have hb_not_uc : b ∉ strictUpset F c := by
      simp only [strictUpset, List.mem_filter, not_and]
      intro _ hcb
      simp only [isIncomp, Bool.and_eq_true, Bool.not_eq_true'] at hbc
      simp only [isLt, Bool.and_eq_true] at hcb
      have := hcb.2; rw [hbc.2] at this; exact Bool.false_ne_true this
    have hd_not_ua : d ∉ strictUpset F a := by
      simp only [strictUpset, List.mem_filter, not_and]
      intro _ had'
      simp only [isIncomp, Bool.and_eq_true, Bool.not_eq_true'] at had
      simp only [isLt, Bool.and_eq_true] at had'
      have := had'.2; rw [had.1] at this; exact Bool.false_ne_true this
    rcases hpair with hsub | hsub
    · simp only [listSub, List.all_eq_true, List.contains_iff_mem] at hsub
      exact hb_not_uc (hsub b hb_in_ua)
    · simp only [listSub, List.all_eq_true, List.contains_iff_mem] at hsub
      exact hd_not_ua (hsub d hd_in_uc)

def class0 : List Nat := [1, 3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 48, 65, 66, 68, 72, 73, 80, 96, 109, 125]
def class1 : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 64, 67, 69, 70, 74, 75, 76, 81, 82, 84, 88, 97, 98, 100, 104, 111, 112]
def class2 : List Nat := [4, 12, 23, 27, 29, 30, 43, 45, 46, 53, 54, 58, 60, 71, 77, 78, 83, 85, 86, 89, 90, 92, 93, 95, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120]
def class3 : List Nat := [8, 31, 40, 47, 55, 56, 57, 59, 61, 62, 63, 79, 87, 91, 94, 103, 107, 110, 115, 117, 118, 121, 122, 124]
def class4 : List Nat := [2, 15, 16, 32, 39, 51, 119, 123, 126]

def colorOf (x : Nat) : Nat :=
  if class0.contains x then 0
  else if class1.contains x then 1
  else if class2.contains x then 2
  else if class3.contains x then 3
  else 4

theorem class0_fishburn : isFishburn class0 = true := by decide
theorem class1_fishburn : isFishburn class1 = true := by decide
theorem class2_fishburn : isFishburn class2 = true := by decide
theorem class3_fishburn : isFishburn class3 = true := by decide
theorem class4_fishburn : isFishburn class4 = true := by decide

theorem b7_partition_exact :
    (List.range 126).all (fun i =>
      let x := i + 1
      let cnt := (if class0.contains x then 1 else 0) +
                 (if class1.contains x then 1 else 0) +
                 (if class2.contains x then 1 else 0) +
                 (if class3.contains x then 1 else 0) +
                 (if class4.contains x then 1 else 0)
      cnt == 1) = true := by decide

theorem b7_sizes :
    class0.length = 23 ∧ class1.length = 36 ∧
    class2.length = 34 ∧ class3.length = 24 ∧
    class4.length = 9 := by decide

theorem mem_colorOf_class (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 126) :
    (colorOf x = 0 ∧ x ∈ class0) ∨
    (colorOf x = 1 ∧ x ∈ class1) ∨
    (colorOf x = 2 ∧ x ∈ class2) ∨
    (colorOf x = 3 ∧ x ∈ class3) ∨
    (colorOf x = 4 ∧ x ∈ class4) := by
  have hpart : (if class0.contains x = true then 1 else 0) +
               (if class1.contains x = true then 1 else 0) +
               (if class2.contains x = true then 1 else 0) +
               (if class3.contains x = true then 1 else 0) +
               (if class4.contains x = true then 1 else 0) = 1 := by
    have h := b7_partition_exact
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hi := h (x - 1) (by omega)
    have hxeq : x - 1 + 1 = x := by omega
    rwa [hxeq] at hi
  unfold colorOf
  by_cases h0 : class0.contains x = true
  · left; exact ⟨ite_eq_left h0, List.contains_iff_mem.mp h0⟩
  · by_cases h1 : class1.contains x = true
    · right; left; exact ⟨by rw [ite_eq_right h0, ite_eq_left h1], List.contains_iff_mem.mp h1⟩
    · by_cases h2 : class2.contains x = true
      · right; right; left
        exact ⟨by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2], List.contains_iff_mem.mp h2⟩
      · by_cases h3 : class3.contains x = true
        · right; right; right; left
          exact ⟨by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3],
                 List.contains_iff_mem.mp h3⟩
        · right; right; right; right
          have h4 : class4.contains x = true := by
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hpart
            by_cases hc4 : class4.contains x = true
            · exact hc4
            · rw [ite_eq_right hc4] at hpart; omega
          exact ⟨by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3],
                 List.contains_iff_mem.mp h4⟩

private theorem pick_class {x : Nat} {c : Nat}
    (hx : (colorOf x = 0 ∧ x ∈ class0) ∨
          (colorOf x = 1 ∧ x ∈ class1) ∨
          (colorOf x = 2 ∧ x ∈ class2) ∨
          (colorOf x = 3 ∧ x ∈ class3) ∨
          (colorOf x = 4 ∧ x ∈ class4))
    (hc : colorOf x = c) :
    (c = 0 → x ∈ class0) ∧ (c = 1 → x ∈ class1) ∧ (c = 2 → x ∈ class2) ∧
    (c = 3 → x ∈ class3) ∧ (c = 4 → x ∈ class4) := by
  rcases hx with ⟨h, m⟩ | ⟨h, m⟩ | ⟨h, m⟩ | ⟨h, m⟩ | ⟨h, m⟩ <;>
    exact ⟨fun e => by omega, fun e => by omega, fun e => by omega,
           fun e => by omega, fun e => by omega⟩

/-- Main certificate: zero monochromatic induced M_2 = 2C_2 in the 5-coloring of B_7.
    Hence R_5^*(B | M_2) >= 8 unconditionally. -/
theorem r5_star_b7_avoiding (a b c d : Nat)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 126)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 126)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 126)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 126)
    (hab : colorOf a = colorOf b)
    (hac : colorOf a = colorOf c)
    (had : colorOf a = colorOf d) :
    isInduced2C2 a b c d = false := by
  have ha := mem_colorOf_class a ha1 ha2
  have hb := mem_colorOf_class b hb1 hb2
  have hc := mem_colorOf_class c hc1 hc2
  have hd := mem_colorOf_class d hd1 hd2
  rcases ha with ⟨ca, ma⟩ | ⟨ca, ma⟩ | ⟨ca, ma⟩ | ⟨ca, ma⟩ | ⟨ca, ma⟩
  · exact fishburn_no_induced2C2 class0 class0_fishburn a b c d ma
      ((pick_class hb (hab.symm.trans ca)).1 rfl)
      ((pick_class hc (hac.symm.trans ca)).1 rfl)
      ((pick_class hd (had.symm.trans ca)).1 rfl)
  · exact fishburn_no_induced2C2 class1 class1_fishburn a b c d ma
      ((pick_class hb (hab.symm.trans ca)).2.1 rfl)
      ((pick_class hc (hac.symm.trans ca)).2.1 rfl)
      ((pick_class hd (had.symm.trans ca)).2.1 rfl)
  · exact fishburn_no_induced2C2 class2 class2_fishburn a b c d ma
      ((pick_class hb (hab.symm.trans ca)).2.2.1 rfl)
      ((pick_class hc (hac.symm.trans ca)).2.2.1 rfl)
      ((pick_class hd (had.symm.trans ca)).2.2.1 rfl)
  · exact fishburn_no_induced2C2 class3 class3_fishburn a b c d ma
      ((pick_class hb (hab.symm.trans ca)).2.2.2.1 rfl)
      ((pick_class hc (hac.symm.trans ca)).2.2.2.1 rfl)
      ((pick_class hd (had.symm.trans ca)).2.2.2.1 rfl)
  · exact fishburn_no_induced2C2 class4 class4_fishburn a b c d ma
      ((pick_class hb (hab.symm.trans ca)).2.2.2.2 rfl)
      ((pick_class hc (hac.symm.trans ca)).2.2.2.2 rfl)
      ((pick_class hd (had.symm.trans ca)).2.2.2.2 rfl)

end R5StarLowerCert

#print axioms R5StarLowerCert.b7_partition_exact
#print axioms R5StarLowerCert.r5_star_b7_avoiding

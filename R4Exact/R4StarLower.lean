/-
  Standalone zero-Mathlib Lean 4 (v4.37.1) certificate for R_4^*(B | M_2) >= 7.
  Proves:
    1. `isSub`: Boolean subset order on bitmasks in `Nat`.
    2. `isInduced2C2`: exact 4-element induced `2C_2` predicate (two disjoint strict chains,
       no cross comparability).
    3. `fishburn_no_induced2C2`: if a family `F` satisfies Fishburn's nested strict-upset
       criterion (`strictUpsets F` totally ordered by inclusion), then `F` contains no
       induced `2C_2`.
    4. `b6_classes_partition`: the 4 explicit lists `class0..class3` partition all 62
       non-extreme elements `1..62` of `B_6`.
    5. `r4_star_b6_avoiding`: no 4 elements `a, b, c, d` from the same color class induce `2C_2`.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/

namespace R4StarLowerCert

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

-- Theorem: Fishburn nested strict upsets imply zero induced 2C_2.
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
      simp only [strictUpset, List.mem_filter]
      exact ⟨hb, hab⟩
    have hd_in_uc : d ∈ strictUpset F c := by
      simp only [strictUpset, List.mem_filter]
      exact ⟨hd, hcd⟩
    have hb_not_uc : b ∉ strictUpset F c := by
      simp only [strictUpset, List.mem_filter, not_and]
      intro _ hcb
      simp only [isIncomp, Bool.and_eq_true, Bool.not_eq_true'] at hbc
      simp only [isLt, Bool.and_eq_true] at hcb
      have := hcb.2
      rw [hbc.2] at this
      exact Bool.false_ne_true this
    have hd_not_ua : d ∉ strictUpset F a := by
      simp only [strictUpset, List.mem_filter, not_and]
      intro _ had'
      simp only [isIncomp, Bool.and_eq_true, Bool.not_eq_true'] at had
      simp only [isLt, Bool.and_eq_true] at had'
      have := had'.2
      rw [had.1] at this
      exact Bool.false_ne_true this
    rcases hpair with hsub | hsub
    · simp only [listSub, List.all_eq_true, List.contains_iff_mem] at hsub
      exact hb_not_uc (hsub b hb_in_ua)
    · simp only [listSub, List.all_eq_true, List.contains_iff_mem] at hsub
      exact hd_not_ua (hsub d hd_in_uc)

-- Explicit 4-coloring of B_6 = {1, ..., 62} (found by cadical195 in 28 conflicts).
def class0 : List Nat := [1, 3, 5, 6, 9, 12, 17, 18, 20, 24, 25, 31, 33, 34, 40]
def class1 : List Nat := [2, 7, 10, 11, 13, 14, 19, 21, 22, 26, 28, 35, 37, 38, 41, 42, 44, 47, 49, 50]
def class2 : List Nat := [4, 15, 23, 27, 29, 30, 36, 39, 43, 45, 46, 51, 52, 53, 54, 57, 58]
def class3 : List Nat := [8, 16, 32, 48, 55, 56, 59, 60, 61, 62]

def allClasses : List (List Nat) := [class0, class1, class2, class3]

def colorOf (x : Nat) : Nat :=
  if class0.contains x then 0
  else if class1.contains x then 1
  else if class2.contains x then 2
  else 3

theorem class0_fishburn : isFishburn class0 = true := by decide
theorem class1_fishburn : isFishburn class1 = true := by decide
theorem class2_fishburn : isFishburn class2 = true := by decide
theorem class3_fishburn : isFishburn class3 = true := by decide

theorem b6_partition_exact :
    (List.range 62).all (fun i =>
      let x := i + 1
      let cnt := (if class0.contains x then 1 else 0) +
                 (if class1.contains x then 1 else 0) +
                 (if class2.contains x then 1 else 0) +
                 (if class3.contains x then 1 else 0)
      cnt == 1) = true := by decide

theorem b6_sizes :
    class0.length = 15 ∧ class1.length = 20 ∧ class2.length = 17 ∧ class3.length = 10 := by
  decide

theorem b6_color_classes_total :
    class0.length + class1.length + class2.length + class3.length = 62 := by
  decide

theorem mem_colorOf_class (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 62) :
    (colorOf x = 0 ∧ x ∈ class0) ∨
    (colorOf x = 1 ∧ x ∈ class1) ∨
    (colorOf x = 2 ∧ x ∈ class2) ∨
    (colorOf x = 3 ∧ x ∈ class3) := by
  have hpart : (if class0.contains x = true then 1 else 0) +
               (if class1.contains x = true then 1 else 0) +
               (if class2.contains x = true then 1 else 0) +
               (if class3.contains x = true then 1 else 0) = 1 := by
    have h := b6_partition_exact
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
      · right; right; right
        have h3 : class3.contains x = true := by
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at hpart
          by_cases hc3 : class3.contains x = true
          · exact hc3
          · rw [ite_eq_right hc3] at hpart; omega
        exact ⟨by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2], List.contains_iff_mem.mp h3⟩

private theorem pick_class {x : Nat} {c : Nat}
    (hx : (colorOf x = 0 ∧ x ∈ class0) ∨
          (colorOf x = 1 ∧ x ∈ class1) ∨
          (colorOf x = 2 ∧ x ∈ class2) ∨
          (colorOf x = 3 ∧ x ∈ class3))
    (hc : colorOf x = c) :
    (c = 0 → x ∈ class0) ∧ (c = 1 → x ∈ class1) ∧
    (c = 2 → x ∈ class2) ∧ (c = 3 → x ∈ class3) := by
  rcases hx with ⟨h, m⟩ | ⟨h, m⟩ | ⟨h, m⟩ | ⟨h, m⟩ <;>
    exact ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩

/-- Main certificate: for every 4 elements `a, b, c, d` in `B_6` (`1..62`) sharing the
    same color under `colorOf`, they do NOT induce `M_2 = 2C_2`.
    Hence `R_4^*(B | M_2) >= 7` unconditionally. -/
theorem r4_star_b6_avoiding (a b c d : Nat)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 62)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 62)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 62)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 62)
    (hab : colorOf a = colorOf b)
    (hac : colorOf a = colorOf c)
    (had : colorOf a = colorOf d) :
    isInduced2C2 a b c d = false := by
  have ha := mem_colorOf_class a ha1 ha2
  have hb := mem_colorOf_class b hb1 hb2
  have hc := mem_colorOf_class c hc1 hc2
  have hd := mem_colorOf_class d hd1 hd2
  rcases ha with ⟨ca, ma⟩ | ⟨ca, ma⟩ | ⟨ca, ma⟩ | ⟨ca, ma⟩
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
      ((pick_class hb (hab.symm.trans ca)).2.2.2 rfl)
      ((pick_class hc (hac.symm.trans ca)).2.2.2 rfl)
      ((pick_class hd (had.symm.trans ca)).2.2.2 rfl)

end R4StarLowerCert

#print axioms R4StarLowerCert.fishburn_no_induced2C2
#print axioms R4StarLowerCert.b6_partition_exact
#print axioms R4StarLowerCert.r4_star_b6_avoiding

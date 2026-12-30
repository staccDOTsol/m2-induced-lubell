/-
  R4Core.lean - Core standalone zero-Mathlib Lean 4.37.1 definitions and lemmas
  for B_7 = 2^[7] \ {empty, [7]} (elements 1..126), integer Lubell weight w7
  scaled by 105 (so total weight = 630 and 4 * 157 = 628 < 630),
  LYM antichain bound (sumW7 A <= 105), S_7 + complement invariance,
  and kernel-verified maxACW7 soundness.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4LYMCore

namespace R4Exact

-- ============================================================
-- Domain B_7 = {1..126}, popCount7, weights w7, sumW7
-- ============================================================

def b7Domain : List Nat := List.range' 1 126

def popCount7 (x : Nat) : Nat :=
  (if x &&& 1 != 0 then 1 else 0) +
  (if x &&& 2 != 0 then 1 else 0) +
  (if x &&& 4 != 0 then 1 else 0) +
  (if x &&& 8 != 0 then 1 else 0) +
  (if x &&& 16 != 0 then 1 else 0) +
  (if x &&& 32 != 0 then 1 else 0) +
  (if x &&& 64 != 0 then 1 else 0)

def w7 (x : Nat) : Nat :=
  match popCount7 x with
  | 1 => 15
  | 2 => 5
  | 3 => 3
  | 4 => 3
  | 5 => 5
  | 6 => 15
  | _ => 0

def sumW7 (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => w7 x + sumW7 rest

def isSub (a b : Nat) : Bool := (a &&& b) == a
def isLt (a b : Nat) : Bool := (a != b) && isSub a b
def isComp (a b : Nat) : Bool := isSub a b || isSub b a

def isAntichainProp (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → isComp a b = false

def isFishburnProp (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs,
    (∀ y ∈ xs, isLt a y = true → isLt b y = true) ∨
    (∀ y ∈ xs, isLt b y = true → isLt a y = true)

def isInduced2C2 (a b c d : Nat) : Bool :=
  isLt a b && isLt c d &&
  !isComp a c && !isComp a d && !isComp b c && !isComp b d

def compMask7 (x : Nat) : Nat := 127 ^^^ x

theorem sumW7_append (xs ys : List Nat) :
    sumW7 (xs ++ ys) = sumW7 xs + sumW7 ys := by
  induction xs with
  | nil => simp [sumW7]
  | cons x rest ih => simp [sumW7, ih, Nat.add_assoc]

theorem sumW7_sublist_le (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : sumW7 xs ≤ sumW7 ys := by
  have hremove : ∀ (zs : List Nat) (a : Nat), a ∈ zs → sumW7 zs = w7 a + sumW7 (zs.erase a) := by
    intro zs; induction zs with
    | nil => intro _ h; cases h
    | cons z rest ih =>
      intro a ha
      by_cases hza : z = a
      · subst hza; simp [sumW7, List.erase_cons_head]
      · have hne : (z == a) = false := beq_false_of_ne hza
        have ha' : a ∈ rest := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hza
          · exact h
        simp only [sumW7, List.erase_cons, hne, Bool.false_eq_true, ite_false, ih a ha']
        omega
  induction xs generalizing ys with
  | nil => simp [sumW7]
  | cons x rest ih =>
    have hnot : x ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz => by
      have hne : z ≠ x := fun e => hnot (e ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem x hz))
    have hih := ih (ys.erase x) hnd' hsub'
    rw [hremove ys x hx]
    simp only [sumW7]; omega

-- ============================================================
-- Basic poset lemmas
-- ============================================================

theorem isSub_refl (a : Nat) : isSub a a = true := by
  simp [isSub, Nat.and_self]

theorem isSub_iff_and (a b : Nat) : isSub a b = true ↔ (a &&& b) = a := by
  simp [isSub, beq_iff_eq]

theorem isSub_antisymm {a b : Nat} (h1 : isSub a b = true) (h2 : isSub b a = true) : a = b := by
  rw [isSub_iff_and] at h1 h2
  rw [← h1, Nat.and_comm, h2]

theorem isSub_trans {a b c : Nat} (h1 : isSub a b = true) (h2 : isSub b c = true) : isSub a c = true := by
  rw [isSub_iff_and] at h1 h2 ⊢
  calc (a &&& c) = ((a &&& b) &&& c) := by rw [h1]
    _ = (a &&& (b &&& c)) := Nat.and_assoc a b c
    _ = (a &&& b) := by rw [h2]
    _ = a := h1

theorem isComp_symm (a b : Nat) : isComp a b = isComp b a := by
  simp [isComp, Bool.or_comm]

theorem isFishburnProp_no_induced2C2 (F : List Nat) (hfb : isFishburnProp F) :
    ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, isInduced2C2 a b c d = false := by
  intro a ha b hb c hc d hd
  cases h : isInduced2C2 a b c d
  · rfl
  · exfalso
    simp only [isInduced2C2, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hab, hcd⟩, hnac⟩, hnad⟩, hnbc⟩, hnbd⟩ := h
    rcases hfb a ha c hc with hl | hr
    · have hcb : isLt c b = true := hl b hb hab
      have hsub := (Bool.and_eq_true _ _ |>.mp hcb).2
      simp [isComp, hsub] at hnbc
    · have had' : isLt a d = true := hr d hd hcd
      have hsub := (Bool.and_eq_true _ _ |>.mp had').2
      simp [isComp, hsub] at hnad

-- ============================================================
-- Exact B_7 total weight = 630 & Ramsey contradiction (4 * 157 = 628 < 630)
-- ============================================================

theorem total_b7_weight : sumW7 b7Domain = 630 := by
  have h1 : sumW7 (List.range' 1 42) = 228 := by decide
  have h2 : sumW7 (List.range' 43 42) = 174 := by decide
  have h3 : sumW7 (List.range' 85 42) = 228 := by decide
  have hsp : b7Domain = List.range' 1 42 ++ (List.range' 43 42 ++ List.range' 85 42) := by rfl
  rw [hsp, sumW7_append, sumW7_append, h1, h2, h3]

theorem ramsey_b7_contradiction (c0 c1 c2 c3 : List Nat)
    (hcov : ∀ x ∈ b7Domain, x ∈ c0 ∨ x ∈ c1 ∨ x ∈ c2 ∨ x ∈ c3)
    (h0 : sumW7 c0 ≤ 157) (h1 : sumW7 c1 ≤ 157)
    (h2 : sumW7 c2 ≤ 157) (h3 : sumW7 c3 ≤ 157) : False := by
  have hle : ∀ (xs : List Nat), (∀ x ∈ xs, x ∈ c0 ∨ x ∈ c1 ∨ x ∈ c2 ∨ x ∈ c3) →
      xs.Nodup → sumW7 xs ≤ sumW7 (c0 ++ c1 ++ c2 ++ c3) := fun xs hsub hnd =>
    sumW7_sublist_le xs (c0 ++ c1 ++ c2 ++ c3) hnd (fun x hx => by
      rcases hsub x hx with h|h|h|h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h)
  have htot := hle b7Domain hcov (List.nodup_range')
  rw [total_b7_weight, sumW7_append, sumW7_append, sumW7_append] at htot
  omega

-- ============================================================
-- LYM inequality on B_7: every antichain A in 1..126 has sumW7 A <= 105
-- ============================================================

private theorem popCount_eq_popCount7 (x : Nat) (hx : x < 128) :
    M2ExactRamsey.popCount 7 x = popCount7 x := by
  have hc : (List.range 128).all (fun t => M2ExactRamsey.popCount 7 t == popCount7 t) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact hc x hx

private theorem w7_mul_48 (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 126) :
    48 * w7 x = M2ExactRamsey.fact (popCount7 x) * M2ExactRamsey.fact (7 - popCount7 x) := by
  have hc : (List.range 127).all (fun t => if t == 0 then true else
    48 * w7 t == M2ExactRamsey.fact (popCount7 t) * M2ExactRamsey.fact (7 - popCount7 t)) = true := by decide
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc x (by omega)
  simpa [show x ≠ 0 from by omega] using this

theorem lym_antichain7 (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 126) (hac : isAntichainProp A) :
    sumW7 A ≤ 105 := by
  have hA_bnd : ∀ x ∈ A, x < (1 <<< 7) := fun x hx => by
    have := (hsub x hx).2; show x < 128; omega
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hcomp : isComp a b = false := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso
      have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hcomp
  have hlym := M2ExactRamsey.lym_ineq 7 A hnd hA_bnd hA_ac
  have hsum_eq : (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 7 x) *
      M2ExactRamsey.fact (7 - M2ExactRamsey.popCount 7 x))).sum = 48 * sumW7 A := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126) →
        (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 7 x) *
          M2ExactRamsey.fact (7 - M2ExactRamsey.popCount 7 x))).sum = 48 * sumW7 xs := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        simp only [List.map_cons, List.sum_cons, sumW7]
        rw [popCount_eq_popCount7 x (by omega), ← w7_mul_48 x hxb.1 hxb.2, hr, Nat.mul_add]
    exact haux A hsub
  have hf7 : M2ExactRamsey.fact 7 = 5040 := rfl
  omega

-- ============================================================
-- Branch-and-bound max weighted antichain certificate checker
-- ============================================================

def maxACW7 (pool : List Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match pool with
    | [] => acc
    | x :: rest =>
      let b1 := maxACW7 rest f acc
      let b2 := maxACW7 (rest.filter (fun y => !isComp x y)) f (acc + w7 x)
      Nat.max b1 b2

theorem maxACW7_sound (fuel : Nat) (pool A : List Nat) (hlen : pool.length ≤ fuel)
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ pool) (hac : isAntichainProp A) :
    ∀ acc : Nat, acc + sumW7 A ≤ maxACW7 pool fuel acc := by
  induction fuel generalizing pool A with
  | zero =>
    intro acc
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hAnil : A = [] := by
      cases A with
      | nil => rfl
      | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    subst hAnil
    simp [maxACW7, sumW7]
  | succ f ih =>
    intro acc
    cases pool with
    | nil =>
      have hAnil : A = [] := by
        cases A with
        | nil => rfl
        | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
      subst hAnil
      simp [maxACW7, sumW7]
    | cons x rest =>
      simp only [maxACW7]
      have hr_len : rest.length ≤ f := by simp only [List.length_cons] at hlen; omega
      by_cases hxA : x ∈ A
      · have hfilt_len : (rest.filter (fun y => !isComp x y)).length ≤ f :=
          Nat.le_trans (List.length_filter_le _ _) hr_len
        have hA'_sub : ∀ z ∈ A.erase x, z ∈ rest.filter (fun y => !isComp x y) := fun z hz => by
          have hz_ne : z ≠ x := (List.Nodup.mem_erase_iff hnd).mp hz |>.1
          have hz_A : z ∈ A := (List.Nodup.mem_erase_iff hnd).mp hz |>.2
          have hz_r : z ∈ rest := by
            rcases List.mem_cons.mp (hsub z hz_A) with rfl | h
            · exact absurd rfl hz_ne
            · exact h
          exact List.mem_filter.mpr ⟨hz_r, by simp [hac x hxA z hz_A (Ne.symm hz_ne)]⟩
        have hA'_nd : (A.erase x).Nodup := hnd.erase x
        have hA'_ac : isAntichainProp (A.erase x) := fun a ha b hb hne =>
          hac a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hne
        have hsum_er : sumW7 A = w7 x + sumW7 (A.erase x) := by
          have hrem : ∀ (zs : List Nat), x ∈ zs → sumW7 zs = w7 x + sumW7 (zs.erase x) := by
            intro zs; induction zs with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro h
              by_cases hzx : z = x
              · subst hzx; simp [sumW7, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have h' : x ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm hzx)
                simp only [sumW7, List.erase_cons, hne, Bool.false_eq_true, ite_false, ihz h']; omega
          exact hrem A hxA
        have hih := ih (rest.filter (fun y => !isComp x y)) (A.erase x) hfilt_len hA'_nd hA'_sub hA'_ac (acc + w7 x)
        have hle : acc + sumW7 A ≤ maxACW7 (rest.filter (fun y => !isComp x y)) f (acc + w7 x) := by omega
        exact Nat.le_trans hle (Nat.le_max_right _ _)
      · have hA_sub : ∀ z ∈ A, z ∈ rest := fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with rfl | h
          · exact absurd hz hxA
          · exact h
        have hih := ih rest A hr_len hnd hA_sub hac acc
        exact Nat.le_trans hih (Nat.le_max_left _ _)

-- ============================================================
-- S_7 permutations and complement invariance
-- ============================================================

def isPerm7 (p : Nat → Nat) : Prop :=
  (∀ x, x < 7 → p x < 7) ∧ (∀ x y, x < 7 → y < 7 → p x = p y → x = y)

def permMask7 (p : Nat → Nat) (m : Nat) : Nat :=
  ([0, 1, 2, 3, 4, 5, 6] : List Nat).foldl
    (fun acc k => if m &&& (1 <<< k) != 0 then acc ||| (1 <<< p k) else acc) 0

def swapPerm7 (i j : Nat) : Nat → Nat :=
  fun k => if k == i then j else if k == j then i else k

theorem swapPerm7_isPerm7 (i j : Nat) (hi : i < 7) (hj : j < 7) : isPerm7 (swapPerm7 i j) := by
  refine ⟨fun x hx => ?_, fun x y hx hy he => ?_⟩
  · simp only [swapPerm7]; split; exact hj; split; exact hi; exact hx
  · have hinv : ∀ k, swapPerm7 i j (swapPerm7 i j k) = k := fun k => by
      simp only [swapPerm7, beq_iff_eq]
      by_cases h1 : k = i; subst h1; by_cases h2 : j = k; simp [h2]; simp [h2]
      simp only [h1, ↓reduceIte]
      by_cases h2 : k = j; subst h2; simp
      simp [h1, h2]
    have := congrArg (swapPerm7 i j) he
    rwa [hinv x, hinv y] at this

end R4Exact

#print axioms R4Exact.total_b7_weight
#print axioms R4Exact.ramsey_b7_contradiction
#print axioms R4Exact.lym_antichain7
#print axioms R4Exact.maxACW7_sound

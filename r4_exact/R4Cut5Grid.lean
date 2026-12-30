/-
  R4Cut5Grid.lean - Exact chain-averaging bounds for the two tightest
  b = 5 cut-vertex subcases (r6 = 1, s = 2 and r6 = 1, s = 1, |J5| <= 1):

    1. `nested_i_lo_s2_le_55`:
       For any antichain I in B_7 with bit 6 ON, popCount7 <= 5, and
       (z &&& 3) in {0, 2, 3}: sumW7 I <= 55.
       (Exact double-counting over `allPerms [2,3,4,5]`, 24 chains!)

    2. `nested_i_lo_s1_J5_le_1_le_66`:
       For any antichain I in B_7 with bit 6 ON, popCount7 <= 5, and
       at most 2 elements of size 5 with bit 0 OFF: sumW7 I <= 66.
       (Exact double-counting over `allPerms [1,2,3,4,5]`, 120 chains:
        75 * c + 60 * (120 - c) <= 7200 + 15 * 48 = 7920 = 120 * 66!)

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core

namespace R4Exact

def wk7g (r : Nat) : Nat :=
  match r with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem w7_eq_wk7g (z : Nat) : w7 z = wk7g (popCount7 z) := by
  simp only [w7, wk7g]
  cases popCount7 z with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => cases n with
            | zero => rfl
            | succ n => cases n <;> rfl

-- Helper: any element z in B_7 has bit i test matching ((z >>> i) &&& 1)
private theorem testBit_eq_bit (z i : Nat) :
    (z &&& (1 <<< i) != 0) = z.testBit i := by
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    cases htb : z.testBit i
    · exfalso; apply hne
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, M2ExactRamsey.testBit_one_shiftLeft]
      by_cases hji : j = i
      · subst hji; simp [htb]
      · simp [hji]
    · rfl
  · intro htb hzero
    have := congrArg (fun x => x.testBit i) hzero
    simp [Nat.testBit_and, htb] at this

private theorem popCount7_decomp (z : Nat) :
    popCount7 z =
      ((z >>> 0) &&& 1) + ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) +
      ((z >>> 3) &&& 1) + ((z >>> 4) &&& 1) + ((z >>> 5) &&& 1) + ((z >>> 6) &&& 1) := by
  have hb : ∀ i k : Nat, k = 1 <<< i →
      (if (z &&& k != 0) = true then 1 else 0) = ((z >>> i) &&& 1) := by
    intro i k hk; subst hk; rw [testBit_eq_bit]
    cases htb : z.testBit i
    · simp only [Bool.false_eq_true, ite_false]
      have hne1 : ((z >>> i) &&& 1) ≠ 1 := fun e => by
        have := (M2ExactRamsey.bit_test_iff z i).mp e; rw [htb] at this; cases this
      have := Nat.and_le_right (n := z >>> i) (m := 1); omega
    · simp only [ite_true]; exact ((M2ExactRamsey.bit_test_iff z i).mpr htb).symm
  simp only [popCount7, hb 0 1 rfl, hb 1 2 rfl, hb 2 4 rfl, hb 3 8 rfl, hb 4 16 rfl, hb 5 32 rfl, hb 6 64 rfl]

private def insertAllG (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAllG x ys).map (y :: ·)

private def allPermsG : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (allPermsG xs).flatMap (insertAllG x)

private def chainMasksG : List Nat → List Nat
  | [] => [0]
  | x :: xs => 0 :: (chainMasksG xs).map (fun m => (1 <<< x) ||| m)

private def countMaskG (t : Nat) (ps : List (List Nat)) : Nat :=
  (ps.filter (fun p => (chainMasksG p).contains t)).length

private def perms4G : List (List Nat) := allPermsG [2, 3, 4, 5]
private theorem perms4G_len : perms4G.length = 24 := by decide

private theorem perms4G_count (t : Nat) (ht : t < 16) :
    countMaskG (t <<< 2) perms4G =
      M2ExactRamsey.fact (M2ExactRamsey.popCount 4 t) *
      M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 t) := by
  have hall : (List.range 16).all (fun u =>
      countMaskG (u <<< 2) perms4G ==
        M2ExactRamsey.fact (M2ExactRamsey.popCount 4 u) *
        M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 u)) = true := by decide
  exact eq_of_beq (List.all_eq_true.mp hall t (List.mem_range.mpr ht))

-- Exact chain-score checker for s = 2:
-- Each (row, col) in {0,1,2} x {0..4} has value choose(4, col) * wk7(1 + row + col) (if 1+row+col <= 5).
private def val4 (r c : Nat) : Nat :=
  match r, c with
  | 0, 0 => 15 | 0, 1 => 20 | 0, 2 => 18 | 0, 3 => 12 | 0, 4 => 5
  | 1, 0 => 5  | 1, 1 => 12 | 1, 2 => 18 | 1, 3 => 20
  | 2, 0 => 3  | 2, 1 => 12 | 2, 2 => 30
  | _, _ => 0

-- Verify by `decide`: max sum over ALL strictly (r inc, c dec) subsets of {0,1,2} x {0..4} is <= 55!
private theorem val4_max_le_55 :
    let ok1 := (List.range 5).all (fun c0 => val4 0 c0 ≤ 55 && val4 1 c0 ≤ 55 && val4 2 c0 ≤ 55)
    let ok2 := (List.range 5).all (fun c0 => (List.range c0).all (fun c1 =>
      val4 0 c0 + val4 1 c1 ≤ 55 && val4 0 c0 + val4 2 c1 ≤ 55 && val4 1 c0 + val4 2 c1 ≤ 55))
    let ok3 := (List.range 5).all (fun c0 => (List.range c0).all (fun c1 => (List.range c1).all (fun c2 =>
      val4 0 c0 + val4 1 c1 + val4 2 c2 ≤ 55)))
    (ok1 && ok2 && ok3) = true := by decide

-- Double-counting helper for any mask function `msk : Nat → Nat`
private theorem double_count_msk (A : List Nat) (ps : List (List Nat)) (msk wt : Nat → Nat) :
    (A.map (fun z => wt z * countMaskG (msk z) ps)).sum =
    (ps.map (fun p => ((A.filter (fun z => (chainMasksG p).contains (msk z))).map wt).sum)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil]
    clear msk wt
    induction ps with
    | nil => rfl
    | cons _ ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons z rs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hcnt : wt z * countMaskG (msk z) ps =
        (ps.map (fun p => if (chainMasksG p).contains (msk z) then wt z else 0)).sum := by
      simp only [countMaskG]
      clear ih
      induction ps with
      | nil => simp
      | cons p prs ihp =>
        cases h : (chainMasksG p).contains (msk z)
        · simp only [List.filter_cons, h, List.map_cons, List.sum_cons, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; exact ihp
        · simp only [List.filter_cons, h, List.map_cons, List.sum_cons, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
    rw [hcnt]; clear ih hcnt
    induction ps with
    | nil => simp
    | cons p prs ihp =>
      have hstep : (((z :: rs).filter (fun y => (chainMasksG p).contains (msk y))).map wt).sum =
          (if (chainMasksG p).contains (msk z) then wt z else 0) +
          ((rs.filter (fun y => (chainMasksG p).contains (msk y))).map wt).sum := by
        cases h : (chainMasksG p).contains (msk z) <;>
          simp only [List.filter_cons, h, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, Nat.zero_add]
      simp only [List.map_cons, List.sum_cons, hstep]; omega

private theorem chainMasksG_comp (p : List Nat) (a b : Nat)
    (ha : (chainMasksG p).contains a = true) (hb : (chainMasksG p).contains b = true) :
    isSub a b = true ∨ isSub b a = true := by
  have haux : ∀ (xs : List Nat) (u v : Nat), u ∈ chainMasksG xs → v ∈ chainMasksG xs →
      (u &&& v = u) ∨ (v &&& u = v) := by
    intro xs; induction xs with
    | nil => intro u v hu hv; simp [chainMasksG] at hu hv; subst hu; subst hv; left; rfl
    | cons x xs ih =>
      intro u v hu hv
      simp only [chainMasksG, List.mem_cons, List.mem_map] at hu hv
      rcases hu with rfl | ⟨u', hu', rfl⟩
      · left; simp
      · rcases hv with rfl | ⟨v', hv', rfl⟩
        · right; simp
        · rcases ih u' v' hu' hv' with h | h
          · left; apply Nat.eq_of_testBit_eq; intro j
            have := congrArg (fun z => z.testBit j) h
            simp only [Nat.testBit_and, Nat.testBit_or] at this ⊢
            cases (1 <<< x).testBit j <;> cases h1 : u'.testBit j <;> cases h2 : v'.testBit j <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro j
            have := congrArg (fun z => z.testBit j) h
            simp only [Nat.testBit_and, Nat.testBit_or] at this ⊢
            cases (1 <<< x).testBit j <;> cases h1 : u'.testBit j <;> cases h2 : v'.testBit j <;> simp_all
  rcases haux p a b (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb) with h | h
  · left; simp [isSub, h]
  · right; simp [isSub, h]

-- Helper: if u &&& v = u on bits [lo..hi-1] and same popcount on those bits, then u = v on those bits!
private theorem mask_eq_of_sub_pop_eq (n u v : Nat)
    (hsub : ∀ j < n, u.testBit j = true → v.testBit j = true)
    (hpop : M2ExactRamsey.popCount n u = M2ExactRamsey.popCount n v) :
    ∀ j < n, u.testBit j = v.testBit j := by
  induction n generalizing u v with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [M2ExactRamsey.popCount] at hpop
    have h0_le : (u &&& 1) ≤ (v &&& 1) := by
      cases hu0 : u.testBit 0
      · have hne1 : (u &&& 1) ≠ 1 := fun e => by
          have := (M2ExactRamsey.bit_test_iff u 0).mp (by simpa using e); rw [hu0] at this; cases this
        have := Nat.and_le_right (n := u) (m := 1); omega
      · have hv0 := hsub 0 (by omega) hu0
        have h1 : (u &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff u 0).mpr hu0
        have h2 : (v &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff v 0).mpr hv0
        omega
    have hsh_sub : ∀ j < n, (u >>> 1).testBit j = true → (v >>> 1).testBit j = true := fun j hj hu => by
      simp only [Nat.testBit_shiftRight, Nat.add_comm 1 j] at hu ⊢
      exact hsub (j + 1) (by omega) hu
    have hpop_le : ∀ x y : Nat, (∀ j < n, x.testBit j = true → y.testBit j = true) →
        M2ExactRamsey.popCount n x ≤ M2ExactRamsey.popCount n y := by
      clear h0_le hsh_sub hpop hsub ih u v
      intro x y hxy
      have : ∀ k a b, (∀ j < k, a.testBit j = true → b.testBit j = true) →
          M2ExactRamsey.popCount k a ≤ M2ExactRamsey.popCount k b := by
        intro k; induction k with
        | zero => intro _ _ _; simp [M2ExactRamsey.popCount]
        | succ k ihk =>
          intro a b hab; simp only [M2ExactRamsey.popCount]
          have h0 : (a &&& 1) ≤ (b &&& 1) := by
            cases ha : a.testBit 0
            · have hn1 : (a &&& 1) ≠ 1 := fun e => by
                have := (M2ExactRamsey.bit_test_iff a 0).mp (by simpa using e); rw [ha] at this; cases this
              have := Nat.and_le_right (n := a) (m := 1); omega
            · have hb := hab 0 (by omega) ha
              have h1 : (a &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff a 0).mpr ha
              have h2 : (b &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff b 0).mpr hb
              omega
          have hrest := ihk (a >>> 1) (b >>> 1) (fun j hj ha => by
            simp only [Nat.testBit_shiftRight, Nat.add_comm 1 j] at ha ⊢; exact hab (j + 1) (by omega) ha)
          omega
      exact this n x y hxy
    have hsh_le := hpop_le (u >>> 1) (v >>> 1) hsh_sub
    have h0_eq : (u &&& 1) = (v &&& 1) := by omega
    have hsh_eq : M2ExactRamsey.popCount n (u >>> 1) = M2ExactRamsey.popCount n (v >>> 1) := by omega
    intro j hj
    cases j with
    | zero =>
      rw [Bool.eq_iff_iff, ← M2ExactRamsey.bit_test_iff, ← M2ExactRamsey.bit_test_iff]
      simp [h0_eq]
    | succ j' =>
      have := ih (u >>> 1) (v >>> 1) hsh_sub hsh_eq j' (by omega)
      simpa [Nat.testBit_shiftRight, Nat.add_comm 1 j'] using this

private theorem popCount_mono_sub (n u v : Nat)
    (hsub : ∀ j < n, u.testBit j = true → v.testBit j = true) :
    M2ExactRamsey.popCount n u ≤ M2ExactRamsey.popCount n v := by
  induction n generalizing u v with
  | zero => simp [M2ExactRamsey.popCount]
  | succ n ih =>
    simp only [M2ExactRamsey.popCount]
    have h0 : (u &&& 1) ≤ (v &&& 1) := by
      cases hu : u.testBit 0
      · have hn1 : (u &&& 1) ≠ 1 := fun e => by
          have := (M2ExactRamsey.bit_test_iff u 0).mp (by simpa using e); rw [hu] at this; cases this
        have := Nat.and_le_right (n := u) (m := 1); omega
      · have hv := hsub 0 (by omega) hu
        have h1 : (u &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff u 0).mpr hu
        have h2 : (v &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff v 0).mpr hv
        omega
    have hr := ih (u >>> 1) (v >>> 1) (fun j hj hu => by
      simp only [Nat.testBit_shiftRight, Nat.add_comm 1 j] at hu ⊢; exact hsub (j + 1) (by omega) hu)
    omega

-- =========================================================================
-- Theorem 1: nested_i_lo_s2_le_55 (24-chain double count on B_4)
-- =========================================================================
theorem nested_i_lo_s2_le_55 (I : List Nat) (hnd : I.Nodup)
    (hsub : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hhi : ∀ z ∈ I, z.testBit 6 = true)
    (hpop : ∀ z ∈ I, popCount7 z ≤ 5)
    (hns : ∀ z ∈ I, (z &&& 3) = 0 ∨ (z &&& 3) = 2 ∨ (z &&& 3) = 3)
    (hac : isAntichainProp I) :
    sumW7 I ≤ 55 := by
  let col : Nat → Nat := fun z => M2ExactRamsey.popCount 4 ((z >>> 2) &&& 15)
  let row : Nat → Nat := fun z => match z &&& 3 with | 3 => 2 | 2 => 1 | _ => 0
  let wt : Nat → Nat := fun z => w7 z * M2ExactRamsey.choose 4 (col z)
  have hwt_eq : ∀ z ∈ I, wt z = val4 (row z) (col z) := fun z hz => by
    have h6 : ((z >>> 6) &&& 1) = 1 := (M2ExactRamsey.bit_test_iff z 6).mpr (hhi z hz)
    have hsh : ∀ k n : Nat, (n >>> k) >>> 1 = n >>> (k + 1) := fun k n => by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hcol_eq : col z = ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1) + ((z >>> 4) &&& 1) + ((z >>> 5) &&& 1) := by
      simp only [col, M2ExactRamsey.popCount, hsh, Nat.shiftRight_zero]
      have hb : ∀ k, k < 4 → ((((z >>> 2) &&& 15) >>> k) &&& 1) = ((z >>> (2 + k)) &&& 1) := by
        intro k hk; apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          have h15 : (15 : Nat).testBit k = true := by
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases this with rfl|rfl|rfl|rfl <;> decide
          simp [Nat.testBit_and, Nat.testBit_shiftRight, h15, Nat.add_comm]
        | succ j' =>
          have h1lt : (1 : Nat) < 2 ^ (j' + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j' + 1); omega
          have h2le : 2 ≤ 2 ^ (j' + 1) := by omega
          have hl1 : ((z >>> 2 &&& 15) >>> k) % 2 < 2 ^ (j' + 1) := by omega
          have hl2 : (z >>> (2 + k)) % 2 < 2 ^ (j' + 1) := by omega
          simp [Nat.testBit_and, Nat.testBit_lt_two_pow hl1, Nat.testBit_lt_two_pow hl2]
      have h0 := hb 0 (by omega); simp only [Nat.shiftRight_zero, Nat.add_zero] at h0
      have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
      change _ = (z >>> 3 &&& 1) at h1; change _ = (z >>> 4 &&& 1) at h2; change _ = (z >>> 5 &&& 1) at h3
      rw [h0, h1, h2, h3]; omega
    have h01 : ((z >>> 0) &&& 1) + ((z >>> 1) &&& 1) = row z := by
      have h3 := hns z hz
      have hb : ∀ k, k < 2 → ((z >>> k) &&& 1) = (((z &&& 3) >>> k) &&& 1) := by
        intro k hk; apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          have h3b : (3 : Nat).testBit k = true := by
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl|rfl <;> rfl
          simp [Nat.testBit_and, Nat.testBit_shiftRight, h3b, Nat.add_comm]
        | succ j' =>
          have h2le : 2 ≤ 2 ^ (j' + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j' + 1); omega
          have hl1 : (z >>> k) % 2 < 2 ^ (j' + 1) := by omega
          have hl2 : ((z &&& 3) >>> k) % 2 < 2 ^ (j' + 1) := by omega
          simp [Nat.testBit_and, Nat.testBit_lt_two_pow hl1, Nat.testBit_lt_two_pow hl2]
      rw [hb 0 (by omega), hb 1 (by omega)]; rcases h3 with h|h|h <;> simp [row, h]
    have hpc : popCount7 z = 1 + row z + col z := by
      rw [popCount7_decomp z, h6, hcol_eq]; omega
    have hr_c : row z = 0 ∨ row z = 1 ∨ row z = 2 := by
      rcases hns z hz with h|h|h <;> simp [row, h]
    have hple := hpop z hz
    simp only [wt, w7_eq_wk7g z, hpc]
    rcases hr_c with hr|hr|hr <;> rw [hr] at hpc ⊢ <;>
      (have hc : col z = 0 ∨ col z = 1 ∨ col z = 2 ∨ col z = 3 ∨ col z = 4 := by omega
       rcases hc with hc|hc|hc|hc|hc <;> rw [hc] <;> (try omega) <;> decide)
  have hlhs : (I.map (fun z => wt z * countMaskG (z &&& 60) perms4G)).sum = 24 * sumW7 I := by
    have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
        (xs.map (fun z => wt z * countMaskG (z &&& 60) perms4G)).sum = 24 * sumW7 xs := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons z rs ih =>
        intro hxs
        have hz := hxs z List.mem_cons_self
        let t := (z >>> 2) &&& 15
        have ht_lt : t < 16 := by have := Nat.and_le_right (n := z >>> 2) (m := 15); omega
        have ht_eq : t <<< 2 = z &&& 60 := by
          apply Nat.eq_of_testBit_eq; intro j
          simp only [t, Nat.testBit_shiftLeft, Nat.testBit_and]
          by_cases hj2 : j < 2
          · have : decide (2 ≤ j) = false := by simp; omega
            have h60 : (60 : Nat).testBit j = false := by
              have : j = 0 ∨ j = 1 := by omega
              rcases this with h|h <;> rw [h] <;> rfl
            simp [this, h60]
          · by_cases hj6 : j < 6
            · have hge : decide (2 ≤ j) = true := by simp; omega
              have h15 : (15 : Nat).testBit (j - 2) = true := by
                have : j - 2 = 0 ∨ j - 2 = 1 ∨ j - 2 = 2 ∨ j - 2 = 3 := by omega
                rcases this with h|h|h|h <;> rw [h] <;> rfl
              have h60 : (60 : Nat).testBit j = true := by
                have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases this with h|h|h|h <;> rw [h] <;> rfl
              simp [hge, h15, h60, Nat.testBit_shiftRight, show 2 + (j - 2) = j by omega]
            · have h15 : (15 : Nat).testBit (j - 2) = false := by
                have : 15 < 2 ^ (j - 2) := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ j - 2); omega
                exact Nat.testBit_lt_two_pow this
              have h60 : (60 : Nat).testBit j = false := by
                have : 60 < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j); omega
                exact Nat.testBit_lt_two_pow this
              simp [h15, h60]
        have hcnt := perms4G_count t ht_lt
        rw [ht_eq] at hcnt
        have hcf := M2ExactRamsey.choose_mul_fact (by
          have : M2ExactRamsey.popCount 4 t ≤ 4 := by
            have hsh : ∀ k n : Nat, (n >>> k) >>> 1 = n >>> (k + 1) := fun k n => by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
            simp only [M2ExactRamsey.popCount, hsh, Nat.shiftRight_zero]
            have := Nat.and_le_right (n := t) (m := 1); have := Nat.and_le_right (n := t >>> 1) (m := 1)
            have := Nat.and_le_right (n := t >>> (1 + 1)) (m := 1); have := Nat.and_le_right (n := t >>> (1 + 1 + 1)) (m := 1); omega
          exact this : M2ExactRamsey.popCount 4 t ≤ 4)
        have hterm : wt z * countMaskG (z &&& 60) perms4G = 24 * w7 z := by
          simp only [wt, hcnt, Nat.mul_assoc]
          rw [show M2ExactRamsey.choose 4 (col z) *
                (M2ExactRamsey.fact (M2ExactRamsey.popCount 4 t) * M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 t)) = 24 by
              have : M2ExactRamsey.fact 4 = 24 := by decide
              rw [← this]; simpa [col, t] using hcf, Nat.mul_comm]
        simp only [List.map_cons, List.sum_cons, sumW7, hterm, ih (fun w hw => hxs w (List.mem_cons_of_mem z hw)), Nat.mul_add]
    exact haux I (fun _ h => h)
  have hchain : ∀ p ∈ perms4G, ((I.filter (fun z => (chainMasksG p).contains (z &&& 60))).map wt).sum ≤ 55 := by
    intro p _
    let Ip := I.filter (fun z => (chainMasksG p).contains (z &&& 60))
    have hIp_nd : Ip.Nodup := hnd.filter _
    have hIp_sub : ∀ z ∈ Ip, z ∈ I := fun z hz => (List.mem_filter.mp hz).1
    have hIp_fil : ∀ z ∈ Ip, (chainMasksG p).contains (z &&& 60) = true := fun z hz => (List.mem_filter.mp hz).2
    have hincomp : ∀ a ∈ Ip, ∀ b ∈ Ip, a ≠ b →
        (row a < row b ∧ col b < col a) ∨ (row b < row a ∧ col a < col b) := fun a ha b hb hne => by
      have hcmp := chainMasksG_comp p (a &&& 60) (b &&& 60) (hIp_fil a ha) (hIp_fil b hb)
      have hcontra : ∀ x ∈ Ip, ∀ y ∈ Ip, x ≠ y →
          isSub (x &&& 3) (y &&& 3) = true → isSub (x &&& 60) (y &&& 60) = true → False := by
        intro x hx y hy hxy h1 h2
        simp only [isSub, beq_iff_eq] at h1 h2
        have hand : x &&& y = x := by
          apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
          by_cases hj2 : j < 2
          · have h3b : (3 : Nat).testBit j = true := by
              have : j = 0 ∨ j = 1 := by omega
              rcases this with h|h <;> rw [h] <;> rfl
            have := congrArg (fun z => z.testBit j) h1; simp [Nat.testBit_and, h3b] at this
            cases hx : x.testBit j <;> simp [hx] at this ⊢; exact this
          · by_cases hj6 : j < 6
            · have h60b : (60 : Nat).testBit j = true := by
                have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases this with h|h|h|h <;> rw [h] <;> rfl
              have := congrArg (fun z => z.testBit j) h2; simp [Nat.testBit_and, h60b] at this
              cases hx : x.testBit j <;> simp [hx] at this ⊢; exact this
            · by_cases hj7 : j < 7
              · have hj6' : j = 6 := by omega
                rw [hj6', hhi x (hIp_sub x hx), hhi y (hIp_sub y hy)]; rfl
              · have hlt : x < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); have := (hsub x (hIp_sub x hx)).2; omega
                rw [Nat.testBit_lt_two_pow hlt]; simp
        have hnc := hac x (hIp_sub x hx) y (hIp_sub y hy) hxy
        simp [isComp, isSub, hand] at hnc
      have hsub_t : ∀ x y, isSub (x &&& 60) (y &&& 60) = true →
          ∀ j < 4, ((x >>> 2) &&& 15).testBit j = true → ((y >>> 2) &&& 15).testBit j = true := by
        intro x y hs j hj hx
        have h1 := congrArg (fun (z : Nat) => z.testBit (j + 2)) (by simpa [isSub] using hs)
        have h60b : (60 : Nat).testBit (j + 2) = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with h|h|h|h <;> rw [h] <;> rfl
        simp [Nat.testBit_and, Nat.testBit_shiftRight, h60b] at h1 hx ⊢
        rw [Nat.add_comm j 2] at h1; exact ⟨h1 hx.1, hx.2⟩
      have hrow_sub : ∀ x ∈ Ip, ∀ y ∈ Ip, row x ≤ row y → isSub (x &&& 3) (y &&& 3) = true := by
        intro x hx y hy hle
        rcases hns x (hIp_sub x hx) with g1|g1|g1 <;> rcases hns y (hIp_sub y hy) with g2|g2|g2 <;>
          simp [row, g1, g2, isSub] at hle ⊢
      have hcol_neq : ∀ x ∈ Ip, ∀ y ∈ Ip, isSub (x &&& 60) (y &&& 60) = true → col x = col y → isSub (y &&& 60) (x &&& 60) = true := by
        intro x hx y hy h60 hce
        have heq := mask_eq_of_sub_pop_eq 4 ((x >>> 2) &&& 15) ((y >>> 2) &&& 15) (hsub_t x y h60) hce
        simp only [isSub, beq_iff_eq]
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : 2 ≤ j ∧ j < 6
        · have h60b : (60 : Nat).testBit j = true := by
            have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
            rcases this with h|h|h|h <;> rw [h] <;> rfl
          have h15b : (15 : Nat).testBit (j - 2) = true := by
            have : j - 2 = 0 ∨ j - 2 = 1 ∨ j - 2 = 2 ∨ j - 2 = 3 := by omega
            rcases this with h|h|h|h <;> rw [h] <;> rfl
          have := heq (j - 2) (by omega)
          simp [Nat.testBit_and, Nat.testBit_shiftRight, h15b, h60b, show 2 + (j - 2) = j by omega] at this ⊢
          exact fun hy => by rw [this, hy]
        · have h60f : (60 : Nat).testBit j = false := by
            by_cases hj7 : j < 7
            · have : j = 0 ∨ j = 1 ∨ j = 6 := by omega
              rcases this with h|h|h <;> rw [h] <;> rfl
            · have : 60 < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); omega
              exact Nat.testBit_lt_two_pow this
          simp [Nat.testBit_and, h60f]
      rcases hcmp with h60 | h60
      · have hcle : col a ≤ col b := popCount_mono_sub 4 ((a >>> 2) &&& 15) ((b >>> 2) &&& 15) (hsub_t a b h60)
        by_cases hrl : row a ≤ row b
        · exact absurd (hcontra a ha b hb hne (hrow_sub a ha b hb hrl) h60) id
        · by_cases hce : col a = col b
          · exact absurd (hcontra b hb a ha (Ne.symm hne) (hrow_sub b hb a ha (by omega)) (hcol_neq a ha b hb h60 hce)) id
          · exact Or.inr ⟨by omega, by omega⟩
      · have hcle : col b ≤ col a := popCount_mono_sub 4 ((b >>> 2) &&& 15) ((a >>> 2) &&& 15) (hsub_t b a h60)
        by_cases hrl : row b ≤ row a
        · exact absurd (hcontra b hb a ha (Ne.symm hne) (hrow_sub b hb a ha hrl) h60) id
        · by_cases hce : col b = col a
          · exact absurd (hcontra a ha b hb hne (hrow_sub a ha b hb (by omega)) (hcol_neq b hb a ha h60 hce)) id
          · exact Or.inl ⟨by omega, by omega⟩
    have hrow_uniq : ∀ r, (Ip.filter (fun z => row z == r)).length ≤ 1 := fun r => by
      cases hf : Ip.filter (fun z => row z == r) with
      | nil => simp
      | cons a rs => cases rs with
        | nil => simp
        | cons b _ =>
          have ha := List.mem_filter.mp (hf ▸ List.mem_cons_self)
          have hb := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
          have hnd' := hIp_nd.filter (fun z => row z == r); rw [hf] at hnd'
          have hne : a ≠ b := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_cons_self)
          rcases hincomp a ha.1 b hb.1 hne with ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := eq_of_beq ha.2; have := eq_of_beq hb.2; omega)
    let r0 := Ip.filter (fun z => row z == 0)
    let r1 := Ip.filter (fun z => row z == 1)
    let r2 := Ip.filter (fun z => row z == 2)
    have hsum_sp : (Ip.map wt).sum = (r0.map wt).sum + (r1.map wt).sum + (r2.map wt).sum := by
      have haux : ∀ xs : List Nat, (∀ x ∈ xs, row x = 0 ∨ row x = 1 ∨ row x = 2) →
          (xs.map wt).sum =
            ((xs.filter (fun z => row z == 0)).map wt).sum +
            ((xs.filter (fun z => row z == 1)).map wt).sum +
            ((xs.filter (fun z => row z == 2)).map wt).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x rs ih =>
          intro hxs; have hr := ih (fun w hw => hxs w (List.mem_cons_of_mem x hw))
          rcases hxs x List.mem_cons_self with h|h|h <;> simp [h] <;> omega
      exact haux Ip (fun z hz => by rcases hns z (hIp_sub z hz) with h|h|h <;> simp [row, h])
    rw [hsum_sp]
    have hcol_lt5 : ∀ z, col z < 5 := fun z => by
      have hsh : ∀ k n : Nat, (n >>> k) >>> 1 = n >>> (k + 1) := fun k n => by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      simp only [col, M2ExactRamsey.popCount, hsh, Nat.shiftRight_zero]
      have := Nat.and_le_right (n := (z >>> 2) &&& 15) (m := 1)
      have := Nat.and_le_right (n := ((z >>> 2) &&& 15) >>> 1) (m := 1)
      have := Nat.and_le_right (n := ((z >>> 2) &&& 15) >>> (1 + 1)) (m := 1)
      have := Nat.and_le_right (n := ((z >>> 2) &&& 15) >>> (1 + 1 + 1)) (m := 1); omega
    have hcert := val4_max_le_55
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcert
    have ⟨⟨hk1, hk2⟩, hk3⟩ := hcert
    have hl0 : r0.length ≤ 1 := hrow_uniq 0
    have hl1 : r1.length ≤ 1 := hrow_uniq 1
    have hl2 : r2.length ≤ 1 := hrow_uniq 2
    have hmem_f : ∀ r z, z ∈ Ip.filter (fun z => row z == r) → z ∈ Ip ∧ row z = r := fun r z hz =>
      let ⟨h1, h2⟩ := List.mem_filter.mp hz; ⟨h1, eq_of_beq h2⟩
    cases h0 : r0 with
    | nil => cases h1 : r1 with
      | nil => cases h2 : r2 with
        | nil => simp
        | cons z2 rs2 =>
          have : rs2 = [] := by rw [h2] at hl2; cases rs2 <;> simp_all
          subst this; have ⟨hz2, hr2⟩ := hmem_f 2 z2 (by change z2 ∈ r2; rw [h2]; exact List.mem_cons_self)
          have := hwt_eq z2 (hIp_sub z2 hz2); rw [hr2] at this
          have := (hk1 (col z2) (hcol_lt5 z2)).2; simp [this]; omega
      | cons z1 rs1 =>
        have : rs1 = [] := by rw [h1] at hl1; cases rs1 <;> simp_all
        subst this; have ⟨hz1, hr1⟩ := hmem_f 1 z1 (by change z1 ∈ r1; rw [h1]; exact List.mem_cons_self)
        have hv1 := hwt_eq z1 (hIp_sub z1 hz1); rw [hr1] at hv1
        cases h2 : r2 with
        | nil =>
          have := (hk1 (col z1) (hcol_lt5 z1)).1.2; simp [hv1]; omega
        | cons z2 rs2 =>
          have : rs2 = [] := by rw [h2] at hl2; cases rs2 <;> simp_all
          subst this; have ⟨hz2, hr2⟩ := hmem_f 2 z2 (by change z2 ∈ r2; rw [h2]; exact List.mem_cons_self)
          have hv2 := hwt_eq z2 (hIp_sub z2 hz2); rw [hr2] at hv2
          have hne : z1 ≠ z2 := fun e => by rw [e, hr2] at hr1; omega
          have hlt : col z2 < col z1 := by rcases hincomp z1 hz1 z2 hz2 hne with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
          have := (hk2 (col z1) (hcol_lt5 z1) (col z2) hlt).2; simp [hv1, hv2]; omega
    | cons z0 rs0 =>
      have : rs0 = [] := by rw [h0] at hl0; cases rs0 <;> simp_all
      subst this; have ⟨hz0, hr0⟩ := hmem_f 0 z0 (by change z0 ∈ r0; rw [h0]; exact List.mem_cons_self)
      have hv0 := hwt_eq z0 (hIp_sub z0 hz0); rw [hr0] at hv0
      cases h1 : r1 with
      | nil => cases h2 : r2 with
        | nil =>
          have := (hk1 (col z0) (hcol_lt5 z0)).1.1; simp [hv0]; omega
        | cons z2 rs2 =>
          have : rs2 = [] := by rw [h2] at hl2; cases rs2 <;> simp_all
          subst this; have ⟨hz2, hr2⟩ := hmem_f 2 z2 (by change z2 ∈ r2; rw [h2]; exact List.mem_cons_self)
          have hv2 := hwt_eq z2 (hIp_sub z2 hz2); rw [hr2] at hv2
          have hne : z0 ≠ z2 := fun e => by rw [e, hr2] at hr0; omega
          have hlt : col z2 < col z0 := by rcases hincomp z0 hz0 z2 hz2 hne with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
          have := (hk2 (col z0) (hcol_lt5 z0) (col z2) hlt).1.2; simp [hv0, hv2]; omega
      | cons z1 rs1 =>
        have : rs1 = [] := by rw [h1] at hl1; cases rs1 <;> simp_all
        subst this; have ⟨hz1, hr1⟩ := hmem_f 1 z1 (by change z1 ∈ r1; rw [h1]; exact List.mem_cons_self)
        have hv1 := hwt_eq z1 (hIp_sub z1 hz1); rw [hr1] at hv1
        have hne01 : z0 ≠ z1 := fun e => by rw [e, hr1] at hr0; omega
        have hlt01 : col z1 < col z0 := by rcases hincomp z0 hz0 z1 hz1 hne01 with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
        cases h2 : r2 with
        | nil =>
          have := (hk2 (col z0) (hcol_lt5 z0) (col z1) hlt01).1.1; simp [hv0, hv1]; omega
        | cons z2 rs2 =>
          have : rs2 = [] := by rw [h2] at hl2; cases rs2 <;> simp_all
          subst this; have ⟨hz2, hr2⟩ := hmem_f 2 z2 (by change z2 ∈ r2; rw [h2]; exact List.mem_cons_self)
          have hv2 := hwt_eq z2 (hIp_sub z2 hz2); rw [hr2] at hv2
          have hne12 : z1 ≠ z2 := fun e => by rw [e, hr2] at hr1; omega
          have hlt12 : col z2 < col z1 := by rcases hincomp z1 hz1 z2 hz2 hne12 with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
          have := hk3 (col z0) (hcol_lt5 z0) (col z1) hlt01 (col z2) hlt12; simp [hv0, hv1, hv2]; omega
  have hsum_le : (perms4G.map (fun p => ((I.filter (fun z => (chainMasksG p).contains (z &&& 60))).map wt).sum)).sum ≤ 24 * 55 := by
    have haux : ∀ ps : List (List Nat), (∀ p ∈ ps, ((I.filter (fun z => (chainMasksG p).contains (z &&& 60))).map wt).sum ≤ 55) →
        (ps.map (fun p => ((I.filter (fun z => (chainMasksG p).contains (z &&& 60))).map wt).sum)).sum ≤ ps.length * 55 := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p rs ih =>
        intro hps
        have h1 := hps p List.mem_cons_self
        have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have := haux perms4G hchain
    rw [perms4G_len] at this; exact this
  have htot := double_count_msk I perms4G (fun z => z &&& 60) wt
  rw [hlhs] at htot
  omega

-- =========================================================================
-- Theorem 2: nested_i_lo_s1_J5_le_1_le_66 (120-chain double count on B_5)
-- =========================================================================
private def perms5G : List (List Nat) :=
  (allPermsG [2, 3, 4, 5]).map (1 :: ·) ++
  (allPermsG [1, 3, 4, 5]).map (2 :: ·) ++
  (allPermsG [1, 2, 4, 5]).map (3 :: ·) ++
  (allPermsG [1, 2, 3, 5]).map (4 :: ·) ++
  (allPermsG [1, 2, 3, 4]).map (5 :: ·)

private theorem perms5G_len : perms5G.length = 120 := by
  simp only [perms5G, List.length_append, List.length_map]
  have h1 : (allPermsG [2, 3, 4, 5]).length = 24 := by decide
  have h2 : (allPermsG [1, 3, 4, 5]).length = 24 := by decide
  have h3 : (allPermsG [1, 2, 4, 5]).length = 24 := by decide
  have h4 : (allPermsG [1, 2, 3, 5]).length = 24 := by decide
  have h5 : (allPermsG [1, 2, 3, 4]).length = 24 := by decide
  omega

-- Exact chain-score table for s = 1 on B_5 (bits {1..5}):
--   row 0 (bit 0 OFF, bit 6 ON, popCount7 = 1 + c): choose(5,c) * wk7(1+c)
--     c=0: 15, c=1: 25, c=2: 30, c=3: 30, c=4: 25
--   row 1 (bit 0 ON, bit 6 ON, popCount7 = 2 + c): choose(5,c) * wk7(2+c)
--     c=0: 5,  c=1: 15, c=2: 30, c=3: 50
private def val5 (r c : Nat) : Nat :=
  match r, c with
  | 0, 0 => 15 | 0, 1 => 25 | 0, 2 => 30 | 0, 3 => 30 | 0, 4 => 25
  | 1, 0 => 5  | 1, 1 => 15 | 1, 2 => 30 | 1, 3 => 50
  | _, _ => 0

private theorem val5_bounds :
    ((List.range 6).all (fun c0 => val5 0 c0 ≤ 60 && val5 1 c0 ≤ 50)) &&
    ((List.range 4).all (fun c0 => (List.range c0).all (fun c1 => val5 0 c0 + val5 1 c1 ≤ 60))) &&
    ((List.range 4).all (fun c1 => val5 0 4 + val5 1 c1 ≤ 75)) = true := by decide

private theorem perms5G_count (t : Nat) (ht : t < 32) :
    countMaskG (t <<< 1) perms5G =
      M2ExactRamsey.fact (M2ExactRamsey.popCount 5 t) *
      M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 t) := by
  have hadd : ∀ (a b : List (List Nat)), countMaskG (t <<< 1) (a ++ b) =
      countMaskG (t <<< 1) a + countMaskG (t <<< 1) b := fun a b => by
    simp [countMaskG, List.filter_append, List.length_append]
  let c1 (u : Nat) := countMaskG (u <<< 1) ((allPermsG [2, 3, 4, 5]).map (1 :: ·))
  let c2 (u : Nat) := countMaskG (u <<< 1) ((allPermsG [1, 3, 4, 5]).map (2 :: ·))
  let c3 (u : Nat) := countMaskG (u <<< 1) ((allPermsG [1, 2, 4, 5]).map (3 :: ·))
  let c4 (u : Nat) := countMaskG (u <<< 1) ((allPermsG [1, 2, 3, 5]).map (4 :: ·))
  let c5 (u : Nat) := countMaskG (u <<< 1) ((allPermsG [1, 2, 3, 4]).map (5 :: ·))
  have hsp : countMaskG (t <<< 1) perms5G = c1 t + c2 t + c3 t + c4 t + c5 t := by
    simp only [perms5G, hadd, c1, c2, c3, c4, c5]
  -- Evaluate each of the 5 terms on 0..31 by tiny `decide` (24 perms each!)
  let e1 (u : Nat) := if u == 0 then 24 else if u &&& 1 == 0 then 0 else M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u - 1) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)
  let e2 (u : Nat) := if u == 0 then 24 else if u &&& 2 == 0 then 0 else M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u - 1) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)
  let e3 (u : Nat) := if u == 0 then 24 else if u &&& 4 == 0 then 0 else M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u - 1) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)
  let e4 (u : Nat) := if u == 0 then 24 else if u &&& 8 == 0 then 0 else M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u - 1) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)
  let e5 (u : Nat) := if u == 0 then 24 else if u &&& 16 == 0 then 0 else M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u - 1) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)
  have h1 : c1 t = e1 t := eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u => c1 u == e1 u) = true) t (List.mem_range.mpr ht))
  have h2 : c2 t = e2 t := eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u => c2 u == e2 u) = true) t (List.mem_range.mpr ht))
  have h3 : c3 t = e3 t := eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u => c3 u == e3 u) = true) t (List.mem_range.mpr ht))
  have h4 : c4 t = e4 t := eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u => c4 u == e4 u) = true) t (List.mem_range.mpr ht))
  have h5 : c5 t = e5 t := eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u => c5 u == e5 u) = true) t (List.mem_range.mpr ht))
  have hsum : e1 t + e2 t + e3 t + e4 t + e5 t =
      M2ExactRamsey.fact (M2ExactRamsey.popCount 5 t) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 t) :=
    eq_of_beq (List.all_eq_true.mp (by decide : (List.range 32).all (fun u =>
      e1 u + e2 u + e3 u + e4 u + e5 u ==
        M2ExactRamsey.fact (M2ExactRamsey.popCount 5 u) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 u)) = true) t (List.mem_range.mpr ht))
  rw [hsp, h1, h2, h3, h4, h5, hsum]

theorem nested_i_lo_s1_J5_le_1_le_66 (I : List Nat) (hnd : I.Nodup)
    (hsub : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hhi : ∀ z ∈ I, z.testBit 6 = true)
    (hpop : ∀ z ∈ I, popCount7 z ≤ 5)
    (hA05 : (I.filter (fun z => !z.testBit 0 && popCount7 z == 5)).length ≤ 2)
    (hac : isAntichainProp I) :
    sumW7 I ≤ 66 := by
  let col : Nat → Nat := fun z => M2ExactRamsey.popCount 5 ((z >>> 1) &&& 31)
  let row : Nat → Nat := fun z => if z.testBit 0 then 1 else 0
  let wt : Nat → Nat := fun z => w7 z * M2ExactRamsey.choose 5 (col z)
  have hcol_eq : ∀ z, col z = ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1) +
      ((z >>> 4) &&& 1) + ((z >>> 5) &&& 1) := fun z => by
    have hsh : ∀ k n : Nat, (n >>> k) >>> 1 = n >>> (k + 1) := fun k n => by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hb : ∀ k, k < 5 → ((((z >>> 1) &&& 31) >>> k) &&& 1) = ((z >>> (1 + k)) &&& 1) := by
      intro k hk; apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        have h31 : (31 : Nat).testBit k = true := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases this with h|h|h|h|h <;> rw [h] <;> rfl
        simp [Nat.testBit_and, Nat.testBit_shiftRight, h31, Nat.add_comm]
      | succ j' =>
        have h2le : 2 ≤ 2 ^ (j' + 1) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j' + 1); omega
        have hl1 : ((z >>> 1 &&& 31) >>> k) % 2 < 2 ^ (j' + 1) := by omega
        have hl2 : (z >>> (1 + k)) % 2 < 2 ^ (j' + 1) := by omega
        simp [Nat.testBit_lt_two_pow hl1, Nat.testBit_lt_two_pow hl2]
    simp only [col, M2ExactRamsey.popCount, hsh]
    have h0 := hb 0 (by omega); simp only [Nat.shiftRight_zero, Nat.add_zero] at h0
    have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega); have h4 := hb 4 (by omega)
    change _ = (z >>> 2 &&& 1) at h1; change _ = (z >>> 3 &&& 1) at h2
    change _ = (z >>> 4 &&& 1) at h3; change _ = (z >>> 5 &&& 1) at h4
    rw [h0, h1, h2, h3, h4]; omega
  have hpc_eq : ∀ z ∈ I, popCount7 z = 1 + row z + col z := fun z hz => by
    have h6 : ((z >>> 6) &&& 1) = 1 := (M2ExactRamsey.bit_test_iff z 6).mpr (hhi z hz)
    have h0 : ((z >>> 0) &&& 1) = row z := by
      simp only [row, Nat.shiftRight_zero]
      cases ht : z.testBit 0
      · simp only [Bool.false_eq_true, ite_false]
        have hn1 : (z &&& 1) ≠ 1 := fun e => by
          have := (M2ExactRamsey.bit_test_iff z 0).mp (by simpa using e); rw [ht] at this; cases this
        have := Nat.and_le_right (n := z) (m := 1); omega
      · simp only [ite_true]; simpa using (M2ExactRamsey.bit_test_iff z 0).mpr ht
    rw [popCount7_decomp z, h6, h0, hcol_eq z]; omega
  have hwt_eq : ∀ z ∈ I, wt z = val5 (row z) (col z) := fun z hz => by
    have hpc := hpc_eq z hz
    have hple := hpop z hz
    have hr_c : row z = 0 ∨ row z = 1 := by simp only [row]; cases z.testBit 0 <;> simp
    simp only [wt, w7_eq_wk7g z, hpc]
    rcases hr_c with hr|hr <;> rw [hr] at hpc ⊢ <;>
      (have hc : col z = 0 ∨ col z = 1 ∨ col z = 2 ∨ col z = 3 ∨ col z = 4 := by omega
       rcases hc with hc|hc|hc|hc|hc <;> rw [hc] <;> (try omega) <;> decide)
  have hcol_le : ∀ z ∈ I, col z ≤ 4 := fun z hz => by
    have := hpc_eq z hz; have := hpop z hz; omega
  have hlhs : (I.map (fun z => wt z * countMaskG (z &&& 62) perms5G)).sum = 120 * sumW7 I := by
    have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
        (xs.map (fun z => wt z * countMaskG (z &&& 62) perms5G)).sum = 120 * sumW7 xs := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons z rs ih =>
        intro hxs
        have hz := hxs z List.mem_cons_self
        let t := (z >>> 1) &&& 31
        have ht_lt : t < 32 := by have := Nat.and_le_right (n := z >>> 1) (m := 31); omega
        have ht_eq : t <<< 1 = z &&& 62 := by
          apply Nat.eq_of_testBit_eq; intro j
          simp only [t, Nat.testBit_shiftLeft, Nat.testBit_and]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · by_cases hj6 : j < 6
            · have hge : decide (1 ≤ j) = true := by simp; omega
              have h31 : (31 : Nat).testBit (j - 1) = true := by
                have : j - 1 = 0 ∨ j - 1 = 1 ∨ j - 1 = 2 ∨ j - 1 = 3 ∨ j - 1 = 4 := by omega
                rcases this with h|h|h|h|h <;> rw [h] <;> rfl
              have h62 : (62 : Nat).testBit j = true := by
                have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases this with h|h|h|h|h <;> rw [h] <;> rfl
              simp [hge, h31, h62, Nat.testBit_shiftRight, show 1 + (j - 1) = j by omega]
            · have h31 : (31 : Nat).testBit (j - 1) = false := by
                have : 31 < 2 ^ (j - 1) := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j - 1); omega
                exact Nat.testBit_lt_two_pow this
              have h62 : (62 : Nat).testBit j = false := by
                have : 62 < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j); omega
                exact Nat.testBit_lt_two_pow this
              simp [h31, h62]
        have hcnt := perms5G_count t ht_lt
        rw [ht_eq] at hcnt
        have hcf := M2ExactRamsey.choose_mul_fact (by have := hcol_le z hz; change M2ExactRamsey.popCount 5 t ≤ 4 at this; omega : M2ExactRamsey.popCount 5 t ≤ 5)
        have hterm : wt z * countMaskG (z &&& 62) perms5G = 120 * w7 z := by
          simp only [wt, hcnt, Nat.mul_assoc]
          rw [show M2ExactRamsey.choose 5 (col z) *
                (M2ExactRamsey.fact (M2ExactRamsey.popCount 5 t) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 t)) = 120 by
              have : M2ExactRamsey.fact 5 = 120 := by decide
              rw [← this]; simpa [col, t] using hcf, Nat.mul_comm]
        simp only [List.map_cons, List.sum_cons, sumW7, hterm, ih (fun w hw => hxs w (List.mem_cons_of_mem z hw)), Nat.mul_add]
    exact haux I (fun _ h => h)
  -- Per-chain bound: if chain hits A_0_5 then <= 75, else <= 60!
  let A05 := I.filter (fun z => !z.testBit 0 && popCount7 z == 5)
  have hchain : ∀ p ∈ perms5G,
      ((I.filter (fun z => (chainMasksG p).contains (z &&& 62))).map wt).sum ≤
        if (A05.any (fun z => (chainMasksG p).contains (z &&& 62))) then 75 else 60 := by
    intro p _
    let Ip := I.filter (fun z => (chainMasksG p).contains (z &&& 62))
    have hIp_nd : Ip.Nodup := hnd.filter _
    have hIp_sub : ∀ z ∈ Ip, z ∈ I := fun z hz => (List.mem_filter.mp hz).1
    have hIp_fil : ∀ z ∈ Ip, (chainMasksG p).contains (z &&& 62) = true := fun z hz => (List.mem_filter.mp hz).2
    have hincomp : ∀ a ∈ Ip, ∀ b ∈ Ip, a ≠ b →
        (row a < row b ∧ col b < col a) ∨ (row b < row a ∧ col a < col b) := fun a ha b hb hne => by
      have hcmp := chainMasksG_comp p (a &&& 62) (b &&& 62) (hIp_fil a ha) (hIp_fil b hb)
      have hcontra : ∀ x ∈ Ip, ∀ y ∈ Ip, x ≠ y →
          row x ≤ row y → isSub (x &&& 62) (y &&& 62) = true → False := by
        intro x hx y hy hxy hrl h62
        simp only [isSub, beq_iff_eq] at h62
        have hand : x &&& y = x := by
          apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
          by_cases hj0 : j = 0
          · subst hj0; simp only [row] at hrl
            cases hx0 : x.testBit 0 <;> cases hy0 : y.testBit 0 <;> simp_all
          · by_cases hj6 : j < 6
            · have h62b : (62 : Nat).testBit j = true := by
                have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases this with h|h|h|h|h <;> rw [h] <;> rfl
              have := congrArg (fun z => z.testBit j) h62; simp [Nat.testBit_and, h62b] at this
              cases hx' : x.testBit j <;> simp [hx'] at this ⊢; exact this
            · by_cases hj7 : j < 7
              · have hj6' : j = 6 := by omega
                rw [hj6', hhi x (hIp_sub x hx), hhi y (hIp_sub y hy)]; rfl
              · have hlt : x < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); have := (hsub x (hIp_sub x hx)).2; omega
                rw [Nat.testBit_lt_two_pow hlt]; simp
        have hnc := hac x (hIp_sub x hx) y (hIp_sub y hy) hxy
        simp [isComp, isSub, hand] at hnc
      have hsub_t : ∀ x y, isSub (x &&& 62) (y &&& 62) = true →
          ∀ j < 5, ((x >>> 1) &&& 31).testBit j = true → ((y >>> 1) &&& 31).testBit j = true := by
        intro x y hs j hj hx
        have h1 := congrArg (fun (z : Nat) => z.testBit (j + 1)) (by simpa [isSub] using hs)
        have h62b : (62 : Nat).testBit (j + 1) = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases this with h|h|h|h|h <;> rw [h] <;> rfl
        simp [Nat.testBit_and, Nat.testBit_shiftRight, h62b] at h1 hx ⊢
        rw [Nat.add_comm j 1] at h1; exact ⟨h1 hx.1, hx.2⟩
      have hcol_neq : ∀ x ∈ Ip, ∀ y ∈ Ip, isSub (x &&& 62) (y &&& 62) = true → col x = col y → isSub (y &&& 62) (x &&& 62) = true := by
        intro x hx y hy h62 hce
        have heq := mask_eq_of_sub_pop_eq 5 ((x >>> 1) &&& 31) ((y >>> 1) &&& 31) (hsub_t x y h62) hce
        simp only [isSub, beq_iff_eq]
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : 1 ≤ j ∧ j < 6
        · have h62b : (62 : Nat).testBit j = true := by
            have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
            rcases this with h|h|h|h|h <;> rw [h] <;> rfl
          have h31b : (31 : Nat).testBit (j - 1) = true := by
            have : j - 1 = 0 ∨ j - 1 = 1 ∨ j - 1 = 2 ∨ j - 1 = 3 ∨ j - 1 = 4 := by omega
            rcases this with h|h|h|h|h <;> rw [h] <;> rfl
          have := heq (j - 1) (by omega)
          simp [Nat.testBit_and, Nat.testBit_shiftRight, h31b, h62b, show 1 + (j - 1) = j by omega] at this ⊢
          exact fun hy => by rw [this, hy]
        · have h62f : (62 : Nat).testBit j = false := by
            by_cases hj7 : j < 7
            · have : j = 0 ∨ j = 6 := by omega
              rcases this with h|h <;> rw [h] <;> rfl
            · have : 62 < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); omega
              exact Nat.testBit_lt_two_pow this
          simp [Nat.testBit_and, h62f]
      rcases hcmp with h62 | h62
      · have hcle : col a ≤ col b := popCount_mono_sub 5 ((a >>> 1) &&& 31) ((b >>> 1) &&& 31) (hsub_t a b h62)
        by_cases hrl : row a ≤ row b
        · exact absurd (hcontra a ha b hb hne hrl h62) id
        · by_cases hce : col a = col b
          · exact absurd (hcontra b hb a ha (Ne.symm hne) (by omega) (hcol_neq a ha b hb h62 hce)) id
          · exact Or.inr ⟨by omega, by omega⟩
      · have hcle : col b ≤ col a := popCount_mono_sub 5 ((b >>> 1) &&& 31) ((a >>> 1) &&& 31) (hsub_t b a h62)
        by_cases hrl : row b ≤ row a
        · exact absurd (hcontra b hb a ha (Ne.symm hne) hrl h62) id
        · by_cases hce : col b = col a
          · exact absurd (hcontra a ha b hb hne (by omega) (hcol_neq b hb a ha h62 hce)) id
          · exact Or.inl ⟨by omega, by omega⟩
    have hrow_uniq : ∀ r, (Ip.filter (fun z => row z == r)).length ≤ 1 := fun r => by
      cases hf : Ip.filter (fun z => row z == r) with
      | nil => simp
      | cons a rs => cases rs with
        | nil => simp
        | cons b _ =>
          have ha := List.mem_filter.mp (hf ▸ List.mem_cons_self)
          have hb := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
          have hnd' := hIp_nd.filter (fun z => row z == r); rw [hf] at hnd'
          have hne : a ≠ b := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_cons_self)
          rcases hincomp a ha.1 b hb.1 hne with ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := eq_of_beq ha.2; have := eq_of_beq hb.2; omega)
    let r0 := Ip.filter (fun z => row z == 0)
    let r1 := Ip.filter (fun z => row z == 1)
    have hsum_sp : (Ip.map wt).sum = (r0.map wt).sum + (r1.map wt).sum := by
      have haux : ∀ xs : List Nat, (∀ x ∈ xs, row x = 0 ∨ row x = 1) →
          (xs.map wt).sum = ((xs.filter (fun z => row z == 0)).map wt).sum +
                            ((xs.filter (fun z => row z == 1)).map wt).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x rs ih =>
          intro hxs; have hr := ih (fun w hw => hxs w (List.mem_cons_of_mem x hw))
          rcases hxs x List.mem_cons_self with h|h <;> simp [h] <;> omega
      exact haux Ip (fun z _ => by simp only [row]; cases z.testBit 0 <;> simp)
    rw [hsum_sp]
    have hb := val5_bounds
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
    have ⟨⟨hk1, hk2⟩, hk3⟩ := hb
    have hl0 : r0.length ≤ 1 := hrow_uniq 0
    have hl1 : r1.length ≤ 1 := hrow_uniq 1
    have hmem_f : ∀ r z, z ∈ Ip.filter (fun z => row z == r) → z ∈ Ip ∧ row z = r := fun r z hz =>
      let ⟨h1, h2⟩ := List.mem_filter.mp hz; ⟨h1, eq_of_beq h2⟩
    have hhit_iff : ∀ z0, z0 ∈ r0 → (popCount7 z0 = 5 → A05.any (fun z => (chainMasksG p).contains (z &&& 62)) = true) := by
      intro z0 hz0 hpc5
      have ⟨hz0p, hr0⟩ := hmem_f 0 z0 hz0
      have hz0_b0 : z0.testBit 0 = false := by simp only [row] at hr0; cases ht : z0.testBit 0 <;> simp_all
      have hz0_A05 : z0 ∈ A05 := List.mem_filter.mpr ⟨hIp_sub z0 hz0p, by simp [hz0_b0, hpc5]⟩
      exact List.any_eq_true.mpr ⟨z0, hz0_A05, hIp_fil z0 hz0p⟩
    cases h0 : r0 with
    | nil =>
      cases h1 : r1 with
      | nil => simp
      | cons z1 rs1 =>
        have : rs1 = [] := by rw [h1] at hl1; cases rs1 <;> simp_all
        subst this; have ⟨hz1, hr1⟩ := hmem_f 1 z1 (by change z1 ∈ r1; rw [h1]; exact List.mem_cons_self)
        have hv1 := hwt_eq z1 (hIp_sub z1 hz1); rw [hr1] at hv1
        have := (hk1 (col z1) (by have := hcol_le z1 (hIp_sub z1 hz1); omega)).2
        simp [hv1]; split <;> omega
    | cons z0 rs0 =>
      have : rs0 = [] := by rw [h0] at hl0; cases rs0 <;> simp_all
      subst this; have hz0_r0 : z0 ∈ r0 := by rw [h0]; exact List.mem_cons_self
      have ⟨hz0, hr0⟩ := hmem_f 0 z0 hz0_r0
      have hv0 := hwt_eq z0 (hIp_sub z0 hz0); rw [hr0] at hv0
      have hpc0 := hpc_eq z0 (hIp_sub z0 hz0); rw [hr0] at hpc0
      cases h1 : r1 with
      | nil =>
        have := (hk1 (col z0) (by have := hcol_le z0 (hIp_sub z0 hz0); omega)).1
        simp [hv0]; split <;> omega
      | cons z1 rs1 =>
        have : rs1 = [] := by rw [h1] at hl1; cases rs1 <;> simp_all
        subst this; have ⟨hz1, hr1⟩ := hmem_f 1 z1 (by change z1 ∈ r1; rw [h1]; exact List.mem_cons_self)
        have hv1 := hwt_eq z1 (hIp_sub z1 hz1); rw [hr1] at hv1
        have hne : z0 ≠ z1 := fun e => by rw [e, hr1] at hr0; omega
        have hlt : col z1 < col z0 := by rcases hincomp z0 hz0 z1 hz1 hne with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
        have hc0_le := hcol_le z0 (hIp_sub z0 hz0)
        by_cases hc0_4 : col z0 = 4
        · have hhit := hhit_iff z0 hz0_r0 (by omega)
          have h3 := hk3 (col z1) (by omega)
          simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero, hv0, hv1, hc0_4, hhit, ↓reduceIte]
          omega
        · have := hk2 (col z0) (by omega) (col z1) hlt
          simp [hv0, hv1]; split <;> omega
  -- Count permutations hitting A05: at most |A05| * 24 <= 48!
  let c := (perms5G.filter (fun p => A05.any (fun z => (chainMasksG p).contains (z &&& 62)))).length
  have hc_le : c ≤ 48 := by
    have h1 : c ≤ (A05.map (fun z => countMaskG (z &&& 62) perms5G)).sum := by
      have haux : ∀ ps : List (List Nat),
          (ps.filter (fun p => A05.any (fun z => (chainMasksG p).contains (z &&& 62)))).length ≤
          (A05.map (fun z => countMaskG (z &&& 62) ps)).sum := by
        intro ps; induction ps with
        | nil => simp [countMaskG]
        | cons p rs ih =>
          have hstep : ∀ xs : List Nat,
              (xs.map (fun z => countMaskG (z &&& 62) (p :: rs))).sum =
              (xs.map (fun z => if (chainMasksG p).contains (z &&& 62) then 1 else 0)).sum +
              (xs.map (fun z => countMaskG (z &&& 62) rs)).sum := by
            intro xs; induction xs with
            | nil => simp
            | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons]
              have hstepz : countMaskG (z &&& 62) (p :: rs) =
                  (if (chainMasksG p).contains (z &&& 62) then 1 else 0) + countMaskG (z &&& 62) rs := by
                cases hch : (chainMasksG p).contains (z &&& 62) <;>
                  simp only [countMaskG, List.filter_cons, hch, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.zero_add]
                omega
              rw [hstepz]; omega
          rw [hstep A05]
          cases ha : A05.any (fun z => (chainMasksG p).contains (z &&& 62))
          · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; omega
          · obtain ⟨z0, hz0, hhit⟩ := List.any_eq_true.mp ha
            have hpos : 1 ≤ (A05.map (fun z => if (chainMasksG p).contains (z &&& 62) then 1 else 0)).sum := by
              have haux2 : ∀ xs : List Nat, z0 ∈ xs →
                  1 ≤ (xs.map (fun z => if (chainMasksG p).contains (z &&& 62) then 1 else 0)).sum := by
                intro xs; induction xs with
                | nil => intro h; cases h
                | cons y ys ihy =>
                  intro h; rcases List.mem_cons.mp h with rfl | hy
                  · simp only [List.map_cons, List.sum_cons, hhit, ↓reduceIte]; omega
                  · have := ihy hy; simp only [List.map_cons, List.sum_cons]; omega
              exact haux2 A05 hz0
            simp only [ha, ↓reduceIte, List.filter_cons, List.length_cons]; omega
      exact haux perms5G
    have h2 : (A05.map (fun z => countMaskG (z &&& 62) perms5G)).sum ≤ 24 * A05.length := by
      have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ A05) →
          (xs.map (fun z => countMaskG (z &&& 62) perms5G)).sum ≤ 24 * xs.length := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons z rs ih =>
          intro hxs
          have hz := List.mem_filter.mp (hxs z List.mem_cons_self)
          have hzI := hz.1
          have hpc5 : popCount7 z = 5 := by simpa using (Bool.and_eq_true _ _ |>.mp hz.2).2
          have hb0 : z.testBit 0 = false := by
            have := (Bool.and_eq_true _ _ |>.mp hz.2).1; simpa using this
          have hcol4 : col z = 4 := by
            have := hpc_eq z hzI; rw [hpc5] at this
            have hr0' : row z = 0 := by simp only [row, hb0, Bool.false_eq_true, ↓reduceIte]
            rw [hr0'] at this; omega
          let t := (z >>> 1) &&& 31
          have ht_lt : t < 32 := by have := Nat.and_le_right (n := z >>> 1) (m := 31); omega
          have ht_eq : t <<< 1 = z &&& 62 := by
            apply Nat.eq_of_testBit_eq; intro j
            simp only [t, Nat.testBit_shiftLeft, Nat.testBit_and]
            by_cases hj0 : j = 0
            · subst hj0; simp
            · by_cases hj6 : j < 6
              · have hge : decide (1 ≤ j) = true := by simp; omega
                have h31 : (31 : Nat).testBit (j - 1) = true := by
                  have : j - 1 = 0 ∨ j - 1 = 1 ∨ j - 1 = 2 ∨ j - 1 = 3 ∨ j - 1 = 4 := by omega
                  rcases this with h|h|h|h|h <;> rw [h] <;> rfl
                have h62 : (62 : Nat).testBit j = true := by
                  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                  rcases this with h|h|h|h|h <;> rw [h] <;> rfl
                simp [hge, h31, h62, Nat.testBit_shiftRight, show 1 + (j - 1) = j by omega]
              · have h31 : (31 : Nat).testBit (j - 1) = false := by
                  have : 31 < 2 ^ (j - 1) := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j - 1); omega
                  exact Nat.testBit_lt_two_pow this
                have h62 : (62 : Nat).testBit j = false := by
                  have : 62 < 2 ^ j := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j); omega
                  exact Nat.testBit_lt_two_pow this
                simp [h31, h62]
          have hcnt := perms5G_count t ht_lt
          rw [ht_eq] at hcnt
          have h24 : countMaskG (z &&& 62) perms5G = 24 := by
            rw [hcnt]; have hpc : M2ExactRamsey.popCount 5 t = 4 := hcol4
            rw [hpc]; decide
          have hr := ih (fun w hw => hxs w (List.mem_cons_of_mem z hw))
          simp only [List.map_cons, List.sum_cons, h24, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      exact haux A05 (fun _ h => h)
    have hA05_2 : A05.length ≤ 2 := hA05
    omega
  have hsum_le : (perms5G.map (fun p => ((I.filter (fun z => (chainMasksG p).contains (z &&& 62))).map wt).sum)).sum ≤
      60 * perms5G.length + 15 * c := by
    have haux : ∀ ps : List (List Nat),
        (∀ p ∈ ps, ((I.filter (fun z => (chainMasksG p).contains (z &&& 62))).map wt).sum ≤
          if A05.any (fun z => (chainMasksG p).contains (z &&& 62)) then 75 else 60) →
        (ps.map (fun p => ((I.filter (fun z => (chainMasksG p).contains (z &&& 62))).map wt).sum)).sum ≤
          60 * ps.length + 15 * (ps.filter (fun p => A05.any (fun z => (chainMasksG p).contains (z &&& 62)))).length := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p rs ih =>
        intro hps
        have h1 := hps p List.mem_cons_self
        have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
        cases ha : A05.any (fun z => (chainMasksG p).contains (z &&& 62))
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
        · simp only [ha, ↓reduceIte] at h1 ⊢
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ha, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
    exact haux perms5G hchain
  have htot := double_count_msk I perms5G (fun z => z &&& 62) wt
  rw [hlhs] at htot
  rw [perms5G_len] at hsum_le
  omega

end R4Exact

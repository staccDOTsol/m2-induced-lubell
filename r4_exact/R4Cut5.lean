/-
  R4Cut5.lean - Complete unconditional zero-Mathlib Lean 4.37.1 proof of the
  b = 5 cut-vertex lemma for B_7:

    For any Fishburn family F in B_7 (1..126) and any B1 in F with popCount7 B1 = 5
    and a strict upper y in F (isLt B1 y = true) such that every non-maximal x in F
    satisfies isSub x B1 = true:
      sumW7 F <= 157.

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4Sym
import R4MaxM
import R4Nested
import R4Cut
import R4Cut5Certs
import R4Cut5Grid

namespace R4Exact

-- =========================================================================
-- Part 1: Basic list, weight, and bit helpers
-- =========================================================================

private def wk7c (r : Nat) : Nat :=
  match r with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem w7_eq_wk7c (z : Nat) : w7 z = wk7c (popCount7 z) := by
  simp only [w7, wk7c]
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

theorem list_len_le_of_nodup_subset (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rs ih =>
    have h1 := hsub x List.mem_cons_self
    have hr := ih (ys.erase x) (List.nodup_cons.mp hnd).2 (fun z hz =>
      (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd).1 (e ▸ hz))).mpr
        (hsub z (List.mem_cons_of_mem x hz)))
    have he := List.length_erase_of_mem h1
    have hpos := List.length_pos_of_mem h1
    simp only [List.length_cons] at *; omega

theorem sumW7_filter_split (xs : List Nat) (p : Nat → Bool) :
    sumW7 (xs.filter p) + sumW7 (xs.filter (fun x => !p x)) = sumW7 xs := by
  induction xs with
  | nil => simp [sumW7]
  | cons x rs ih => cases h : p x <;> simp [sumW7, h] <;> omega

theorem sumW7_erase_of_mem (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    sumW7 xs = w7 x + sumW7 (xs.erase x) := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx; simp [sumW7, List.erase_cons_head]
    · have hne : (z == x) = false := beq_false_of_ne hzx
      have h' := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
      simp only [sumW7, List.erase_cons, hne, Bool.false_eq_true, ite_false, ih h']; omega

theorem sumW7_le_of_subset_nodup (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : sumW7 xs ≤ sumW7 ys := by
  induction xs generalizing ys with
  | nil => simp [sumW7]
  | cons x rs ih =>
    have h1 := hsub x List.mem_cons_self
    have hr := ih (ys.erase x) (List.nodup_cons.mp hnd).2 (fun z hz =>
      (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd).1 (e ▸ hz))).mpr
        (hsub z (List.mem_cons_of_mem x hz)))
    have := sumW7_erase_of_mem ys x h1
    simp only [sumW7]; omega

private theorem testBit_eq_bitc (z i : Nat) :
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

private theorem popCount7_eq_popCount_7 (x : Nat) :
    popCount7 x = M2ExactRamsey.popCount 7 x := by
  have hbit : ∀ i k : Nat, k = 1 <<< i →
      (if (x &&& k != 0) = true then 1 else 0) = ((x >>> i) &&& 1) := by
    intro i k hk; subst hk; rw [testBit_eq_bitc]
    cases htb : x.testBit i
    · simp only [Bool.false_eq_true, ite_false]
      have hne1 : ((x >>> i) &&& 1) ≠ 1 := fun e => by
        have := (M2ExactRamsey.bit_test_iff x i).mp e; rw [htb] at this; cases this
      have := Nat.and_le_right (n := x >>> i) (m := 1); omega
    · simp only [ite_true]; exact ((M2ExactRamsey.bit_test_iff x i).mpr htb).symm
  have hsh : ∀ k n : Nat, (n >>> k) >>> 1 = n >>> (k + 1) := fun k n => by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  simp only [popCount7, M2ExactRamsey.popCount, hsh, Nat.shiftRight_zero,
    hbit 0 1 rfl, hbit 1 2 rfl, hbit 2 4 rfl, hbit 3 8 rfl, hbit 4 16 rfl, hbit 5 32 rfl, hbit 6 64 rfl]
  simp [Nat.add_assoc]

private theorem mask_lo_testBit (m j : Nat) (hm : 1 ≤ m ∧ m ≤ 6) :
    ((1 <<< m) - 1).testBit j = decide (j < m) := by
  by_cases hj : j < 7
  · have hm_c : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    have hj_c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hm_c with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj_c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have hlt : (1 <<< m) - 1 < 2 ^ j := by
      have h1 : (1 <<< m) = 2 ^ m := by simp [Nat.shiftLeft_eq]
      have h2 : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

-- =========================================================================
-- Part 2: LYM bound for RI_lo with p fixed high bits and popCount7 <= 5
-- =========================================================================

private theorem lym_above_high_max (p maxSz cap : Nat) (hp : 1 ≤ p ∧ p ≤ 5) (hmax : p ≤ maxSz ∧ maxSz ≤ 6)
    (hcap : ∀ k, k ≤ maxSz - p → M2ExactRamsey.choose (7 - p) k * wk7c (p + k) ≤ cap)
    (A : List Nat) (hnd : A.Nodup) (hsub : ∀ z ∈ A, 1 ≤ z ∧ z ≤ 126)
    (hhi : ∀ z ∈ A, ∀ i, 7 - p ≤ i → i < 7 → z.testBit i = true)
    (hpop : ∀ z ∈ A, popCount7 z ≤ maxSz) (hac : isAntichainProp A) :
    sumW7 A ≤ cap := by
  let m := 7 - p
  let proj : Nat → Nat := fun z => z &&& ((1 <<< m) - 1)
  have hbit_proj : ∀ z j, (proj z).testBit j = (decide (j < m) && z.testBit j) := fun z j => by
    simp only [proj, Nat.testBit_and, mask_lo_testBit m j (by omega), Bool.and_comm]
  have hrec : ∀ z ∈ A, z = proj z ||| (((1 <<< p) - 1) <<< m) := fun z hz => by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or, hbit_proj]
    by_cases hj : j < m
    · have hhi0 : (((1 <<< p) - 1) <<< m).testBit j = false := by
        rw [Nat.testBit_shiftLeft]; have : decide (m ≤ j) = false := by simp; omega
        simp [this]
      simp [hj, hhi0]
    · by_cases hj7 : j < 7
      · have hhi1 : (((1 <<< p) - 1) <<< m).testBit j = true := by
          rw [Nat.testBit_shiftLeft]; have hge : decide (m ≤ j) = true := by simp; omega
          rw [hge, Bool.true_and, mask_lo_testBit p (j - m) (by omega)]; simp; omega
        rw [hhi z hz j (by omega) hj7, hhi1]; simp
      · have hzlt : z < 2 ^ j := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); have := (hsub z hz).2; omega
        have hmlt : (((1 <<< p) - 1) <<< m) < 2 ^ j := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)
          have hp_c : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
          rcases hp_c with rfl|rfl|rfl|rfl|rfl <;> dsimp [m] <;> omega
        simp [hj, Nat.testBit_lt_two_pow hzlt, Nat.testBit_lt_two_pow hmlt]
  have hinj : ∀ z1 ∈ A, ∀ z2 ∈ A, proj z1 = proj z2 → z1 = z2 := fun z1 h1 z2 h2 he => by
    rw [hrec z1 h1, hrec z2 h2, he]
  have hpc_eq : ∀ n x, M2ExactRamsey.popCount n x = ((List.range n).filter (fun i => x.testBit i)).length := by
    intro n; induction n with
    | zero => intro x; simp [M2ExactRamsey.popCount]
    | succ n ihn =>
      intro x
      have hsh : ∀ k : Nat, (x >>> 1).testBit k = x.testBit (k + 1) := fun k => by
        rw [Nat.testBit_shiftRight, Nat.add_comm]
      have hfilt : ((List.range n).filter (fun i => (x >>> 1).testBit i)).length =
                   ((List.range' 1 n).filter (fun i => x.testBit i)).length := by
        have hmap : List.range' 1 n = (List.range n).map (· + 1) := by
          apply List.ext_getElem; simp; intro i h1 h2; simp [List.getElem_range', List.getElem_range]; omega
        rw [hmap, List.filter_map, List.length_map]; congr 1; apply List.filter_congr; intro i _; exact hsh i
      have hrange : List.range (n + 1) = 0 :: List.range' 1 n := by
        apply List.ext_getElem; simp; intro i h1 h2
        cases i with | zero => simp | succ j => simp [List.getElem_range', List.getElem_range]; omega
      have h0 : (x &&& 1) = if x.testBit 0 then 1 else 0 := by
        cases htb : x.testBit 0
        · simp only [Bool.false_eq_true, ite_false]
          have hne1 : (x &&& 1) ≠ 1 := fun e => by
            have := (M2ExactRamsey.bit_test_iff x 0).mp (by simpa using e); rw [htb] at this; cases this
          have := Nat.and_le_right (n := x) (m := 1); omega
        · simp only [ite_true]; simpa using (M2ExactRamsey.bit_test_iff x 0).mpr htb
      simp only [M2ExactRamsey.popCount, ihn (x >>> 1), hfilt, hrange, List.filter_cons, h0]
      cases x.testBit 0 <;> simp <;> omega
  have hpop_eq : ∀ z ∈ A, popCount7 z = p + M2ExactRamsey.popCount m (proj z) := fun z hz => by
    rw [popCount7_eq_popCount_7, hpc_eq 7 z, hpc_eq m (proj z)]
    have hsplit : List.range 7 = List.range m ++ List.range' m p := by
      have hp_c : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases hp_c with rfl|rfl|rfl|rfl|rfl <;> dsimp [m] <;> decide
    rw [hsplit, List.filter_append, List.length_append]
    have h1 : (List.range m).filter (fun i => z.testBit i) =
              (List.range m).filter (fun i => (proj z).testBit i) := by
      apply List.filter_congr; intro i hi; rw [hbit_proj]; simp [List.mem_range.mp hi]
    have h2 : ((List.range' m p).filter (fun i => z.testBit i)).length = p := by
      have : (List.range' m p).filter (fun i => z.testBit i) = List.range' m p := by
        apply List.filter_eq_self.mpr; intro i hi; have := List.mem_range'.mp hi
        exact hhi z hz i (by omega) (by omega)
      rw [this, List.length_range']
    rw [h1, h2]; omega
  let P := A.map proj
  have hP_nd : P.Nodup := by
    have : ∀ xs : List Nat, xs.Nodup → (∀ z ∈ xs, z ∈ A) → (xs.map proj).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons z rs ih =>
        intro hn hs; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hn).2 (fun w hw => hs w (List.mem_cons_of_mem z hw))⟩
        obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
        exact (List.nodup_cons.mp hn).1 ((hinj w (hs w (List.mem_cons_of_mem z hw)) z (hs z List.mem_cons_self) he) ▸ hw)
    exact this A hnd (fun _ h => h)
  have hP_lt : ∀ x ∈ P, x < 1 <<< m := fun u hu => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    have h1 : z &&& ((1 <<< m) - 1) ≤ (1 <<< m) - 1 := Nat.and_le_right
    have h2 : (1 <<< m) = 2 ^ m := by simp [Nat.shiftLeft_eq]
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    dsimp [proj]; omega
  have hP_ac : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u &&& v ≠ u := fun u hu v hv hne hab => by
    obtain ⟨z1, hz1, rfl⟩ := List.mem_map.mp hu
    obtain ⟨z2, hz2, rfl⟩ := List.mem_map.mp hv
    have hand : z1 &&& z2 = z1 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      by_cases hj : j < m
      · have := congrArg (fun x => x.testBit j) hab
        simp only [Nat.testBit_and, hbit_proj, hj, decide_true, Bool.true_and] at this; exact this
      · by_cases hj7 : j < 7
        · rw [hhi z1 hz1 j (by omega) hj7, hhi z2 hz2 j (by omega) hj7]; rfl
        · have hz1lt : z1 < 2 ^ j := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); have := (hsub z1 hz1).2; omega
          rw [Nat.testBit_lt_two_pow hz1lt]; simp
    have hne12 : z1 ≠ z2 := fun e => hne (by rw [e])
    have hnc := hac z1 hz1 z2 hz2 hne12; simp [isComp, isSub, hand] at hnc
  have hlym := M2ExactRamsey.lym_ineq m P hP_nd hP_lt (fun u hu v hv hne => by
    simp [M2ExactRamsey.isSub, hP_ac u hu v hv hne])
  have hmul : ∀ z ∈ A,
      w7 z * M2ExactRamsey.fact m ≤
        cap * (M2ExactRamsey.fact (M2ExactRamsey.popCount m (proj z)) *
               M2ExactRamsey.fact (m - M2ExactRamsey.popCount m (proj z))) := fun z hz => by
    let k := M2ExactRamsey.popCount m (proj z)
    have hpe := hpop_eq z hz
    have hk_le : k ≤ maxSz - p := by have := hpop z hz; omega
    have hck := hcap k hk_le
    have hcf := M2ExactRamsey.choose_mul_fact (by omega : k ≤ m)
    rw [w7_eq_wk7c z, hpe]
    have h1 : wk7c (p + k) * (M2ExactRamsey.choose m k * (M2ExactRamsey.fact k * M2ExactRamsey.fact (m - k))) =
              (M2ExactRamsey.choose m k * wk7c (p + k)) * (M2ExactRamsey.fact k * M2ExactRamsey.fact (m - k)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (wk7c (p + k)) (M2ExactRamsey.choose m k)]
    rw [← hcf, h1]; exact Nat.mul_le_mul_right _ hck
  have hsum_le : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ A) →
      sumW7 xs * M2ExactRamsey.fact m ≤
        cap * ((xs.map proj).map (fun u =>
          M2ExactRamsey.fact (M2ExactRamsey.popCount m u) *
          M2ExactRamsey.fact (m - M2ExactRamsey.popCount m u))).sum := by
    intro xs; induction xs with
    | nil => intro _; simp [sumW7]
    | cons z rs ih =>
      intro hxs
      have h1 := hmul z (hxs z List.mem_cons_self)
      have h2 := ih (fun w hw => hxs w (List.mem_cons_of_mem z hw))
      simp only [sumW7, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add h1 h2
  have hfact_pos : 0 < M2ExactRamsey.fact m := by
    have hp_c : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hp_c with rfl|rfl|rfl|rfl|rfl <;> dsimp [m] <;> decide
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (hsum_le A (fun _ h => h)) (Nat.mul_le_mul_left cap hlym)) hfact_pos

theorem lym_ri_lo_bound (r6 : Nat) (hr6 : 1 ≤ r6 ∧ r6 ≤ 4)
    (A : List Nat) (hnd : A.Nodup) (hsub : ∀ z ∈ A, 1 ≤ z ∧ z ≤ 126)
    (hpop : ∀ z ∈ A, popCount7 z ≤ 5) (hac : isAntichainProp A)
    (hhi : ∀ z ∈ A, ∀ i, 7 - r6 ≤ i → i < 7 → z.testBit i = true) :
    sumW7 A ≤ (if r6 == 1 then 75 else if r6 == 2 then 50 else if r6 == 3 then 30 else 15) := by
  have hcases : r6 = 1 ∨ r6 = 2 ∨ r6 = 3 ∨ r6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact lym_above_high_max 1 5 75 (by omega) (by omega) (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide) A hnd hsub hhi hpop hac
  · exact lym_above_high_max 2 5 50 (by omega) (by omega) (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide) A hnd hsub hhi hpop hac
  · exact lym_above_high_max 3 5 30 (by omega) (by omega) (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl <;> decide) A hnd hsub hhi hpop hac
  · exact lym_above_high_max 4 5 15 (by omega) (by omega) (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl|rfl <;> decide) A hnd hsub hhi hpop hac

-- =========================================================================
-- Part 3: B_5 Fishburn bounds via R4Cut5Certs
-- =========================================================================

theorem b5_ge2_nested5_le_11 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x)
    (hns : ∀ x ∈ L, (x &&& 31) = 0 ∨ (x &&& 31) = 16 ∨ (x &&& 31) = 24 ∨ (x &&& 31) = 28 ∨ (x &&& 31) = 30 ∨ (x &&& 31) = 31) :
    sumW7 L ≤ 11 := by
  have hmem : ∀ x ∈ L, x ∈ ([24, 28, 30] : List Nat) := fun x hx => by
    have ⟨h1, h2, h3⟩ := hsub x hx; have h4 := hns x hx
    have hlt : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
               x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨
               x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 := by omega
    rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | (exfalso; simp [popCount7] at h3 h4)
  exact Nat.le_trans (sumW7_le_of_subset_nodup L _ hnd hmem) (by decide)

theorem b5_ge2_nested4_le_22 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x)
    (hns : ∀ x ∈ L, (x &&& 15) = 0 ∨ (x &&& 15) = 8 ∨ (x &&& 15) = 12 ∨ (x &&& 15) = 14 ∨ (x &&& 15) = 15) :
    sumW7 L ≤ 22 := by
  have hmem : ∀ x ∈ L, x ∈ ([12, 14, 15, 24, 28, 30] : List Nat) := fun x hx => by
    have ⟨h1, h2, h3⟩ := hsub x hx; have h4 := hns x hx
    have hlt : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
               x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨
               x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 := by omega
    rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | (exfalso; simp [popCount7] at h3 h4)
  exact Nat.le_trans (sumW7_le_of_subset_nodup L _ hnd hmem) (by decide)

theorem b5_ge2_nested3_le_29 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x)
    (hns : ∀ x ∈ L, (x &&& 7) = 0 ∨ (x &&& 7) = 4 ∨ (x &&& 7) = 6 ∨ (x &&& 7) = 7)
    (hfb : isFishburnProp L) : sumW7 L ≤ 29 := by
  have hmem : ∀ x ∈ L, x ∈ ([6, 12, 20, 24, 7, 14, 15, 22, 23, 28, 30] : List Nat) := fun x hx => by
    have ⟨h1, h2, h3⟩ := hsub x hx; have h4 := hns x hx
    have hlt : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
               x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨
               x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 := by omega
    rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | (exfalso; simp [popCount7] at h3 h4)
  have := checkFBCode_sound 380 29 nested3_code
    [6, 12, 20, 24, 7, 14, 15, 22, 23, 28, 30] L [] 0 [] nested3_cert hnd hmem (by simpa using hfb)
  omega

theorem b5_ge2_nested2_le_41 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x)
    (hns : ∀ x ∈ L, (x &&& 3) = 0 ∨ (x &&& 3) = 2 ∨ (x &&& 3) = 3)
    (hfb : isFishburnProp L) : sumW7 L ≤ 41 := by
  have hmem : ∀ x ∈ L, x ∈ ([3, 6, 10, 12, 18, 20, 24, 7, 11, 14, 15, 19, 22, 23, 26, 27, 28, 30] : List Nat) := fun x hx => by
    have ⟨h1, h2, h3⟩ := hsub x hx; have h4 := hns x hx
    have hlt : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
               x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨
               x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 := by omega
    rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | (exfalso; simp [popCount7] at h3 h4)
  have := checkFBCode_sound 4154 41 nested2_code
    [3, 6, 10, 12, 18, 20, 24, 7, 11, 14, 15, 19, 22, 23, 26, 27, 28, 30] L [] 0 [] nested2_cert hnd hmem (by simpa using hfb)
  omega

-- Helper: surjectivity of a permutation on Fin 7
theorem isPerm7_surj' (p : Nat → Nat) (hp : isPerm7 p) (j : Nat) (hj : j < 7) :
    ∃ i < 7, p i = j := by
  have himg_nd : ((List.range 7).map p).Nodup :=
    map_nodup_of_inj List.nodup_range (fun a ha b hb he => hp.2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) he)
  have himg_sub : ∀ x ∈ (List.range 7).map p, x ∈ List.range 7 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hp.1 i (List.mem_range.mp hi))
  by_cases h : j ∈ (List.range 7).map p
  · obtain ⟨i, hi, hpi⟩ := List.mem_map.mp h
    exact ⟨i, List.mem_range.mp hi, hpi⟩
  · exfalso
    have hsub' : ∀ x ∈ (List.range 7).map p, x ∈ (List.range 7).erase j := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = j) => h (e ▸ hx))).mpr (himg_sub x hx)
    have hle := list_len_le_of_nodup_subset _ _ himg_nd hsub'
    have her := List.length_erase_of_mem (List.mem_range.mpr hj)
    simp [List.length_map, List.length_range] at hle her; omega

theorem list_len_filter_add (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x rs ih => cases h : p x <;> simp [h, List.length_cons] <;> omega

private theorem list_idxOf_getElem_eq (xs : List Nat) (hnd : xs.Nodup) (i : Nat) (hi : i < xs.length) :
    xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rs ih =>
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ j =>
      have hj_lt : j < rs.length := by simp only [List.length_cons] at hi; omega
      have hne : x ≠ rs[j] := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.getElem_mem hj_lt)
      have hbeq : (x == rs[j]) = false := beq_false_of_ne hne
      have hih := ih (List.nodup_cons.mp hnd).2 j hj_lt
      simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq, cond_false, hih]
      rfl

private theorem list_getElem_idxOf_eq (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
  induction xs with
  | nil => cases hx
  | cons y rs ih =>
    by_cases hxy : y = x
    · subst hxy; simp [List.idxOf_cons_self]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
      have := ih hx'
      simp only [List.idxOf_cons, hbeq, cond_false, List.getElem_cons_succ]
      exact this

-- Clean version of `exists_b5_perm` with inverse `p(order[i]) = i`:
private theorem exists_b5_perm_from_order (order : List Nat) (hnd : order.Nodup)
    (hlen : order.length = 5) (hlt : ∀ x ∈ order, x < 5) :
    ∃ p : Nat → Nat, isPerm7 p ∧ (∀ i < 5, p (order.getD i 0) = i) ∧ p 5 = 5 ∧ p 6 = 6 := by
  let p : Nat → Nat := fun x => if x < 5 then order.idxOf x else x
  have hmem_all : ∀ x < 5, x ∈ order := fun x hx =>
    if hm : x ∈ order then hm else by
      exfalso
      have hsub : ∀ y ∈ order, y ∈ ([0, 1, 2, 3, 4] : List Nat).erase x := fun y hy =>
        (List.mem_erase_of_ne (fun (e : y = x) => by subst e; exact hm hy)).mpr (by
          have := hlt y hy; have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
      have hlen_le := list_len_le_of_nodup_subset order _ hnd hsub
      have her : (([0, 1, 2, 3, 4] : List Nat).erase x).length = 4 := by
        have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
      omega
  refine ⟨p, ⟨fun x hx => by
      by_cases h5 : x < 5
      · simp only [p, h5, ↓reduceIte]
        have := List.idxOf_lt_length_of_mem (hmem_all x h5); omega
      · simp only [p, h5, ↓reduceIte]; exact hx,
    fun x y hx hy heq => by
      by_cases h5x : x < 5 <;> by_cases h5y : y < 5
      · simp only [p, h5x, h5y, ↓reduceIte] at heq
        have hmx := hmem_all x h5x; have hmy := hmem_all y h5y
        have h1 := list_getElem_idxOf_eq order x hmx
        have h2 := list_getElem_idxOf_eq order y hmy
        rw [← h1, ← h2]; congr 1
      · simp only [p, h5x, h5y, ↓reduceIte] at heq
        have := List.idxOf_lt_length_of_mem (hmem_all x h5x); omega
      · simp only [p, h5x, h5y, ↓reduceIte] at heq
        have := List.idxOf_lt_length_of_mem (hmem_all y h5y); omega
      · simp only [p, h5x, h5y, ↓reduceIte] at heq; exact heq⟩,
    fun i hi => by
      have hli : i < order.length := by omega
      have hget : order.getD i 0 = order[i] := by simp [List.getD, List.getElem?_eq_getElem hli]
      rw [hget]
      have hlt' : order[i] < 5 := hlt _ (List.getElem_mem hli)
      simp only [p, hlt', ↓reduceIte]
      exact list_idxOf_getElem_eq order hnd i hli,
    by simp [p], by simp [p]⟩

-- Helper: any subset S of {0..4} maps to {0..|S|-1} by a perm fixing 5 and 6
theorem exists_perm_b5_front (S : List Nat) (hnd : S.Nodup) (hsub : ∀ i ∈ S, i < 5) :
    ∃ p : Nat → Nat, isPerm7 p ∧ (∀ i ∈ S, p i < S.length) ∧ p 5 = 5 ∧ p 6 = 6 := by
  let rest := [0, 1, 2, 3, 4].filter (fun i => !S.contains i)
  let order := S ++ rest
  have hord_nd : order.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, fun a ha b hb he => ?_⟩
    subst he; have hf := (List.mem_filter.mp hb).2
    have hcnt : S.contains a = true := List.contains_iff_mem.mpr ha
    rw [hcnt] at hf; cases hf
  have hord_lt : ∀ x ∈ order, x < 5 := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hsub x h
    · have hm := (List.mem_filter.mp h).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  have hord_len : order.length = 5 := by
    have hf := list_len_filter_add [0,1,2,3,4] (fun i => S.contains i)
    have h1 : ([0,1,2,3,4].filter (fun i => S.contains i)).length = S.length := by
      have ha : ∀ x ∈ [0,1,2,3,4].filter (fun i => S.contains i), x ∈ S := fun x hx =>
        List.contains_iff_mem.mp (List.mem_filter.mp hx).2
      have hb : ∀ x ∈ S, x ∈ [0,1,2,3,4].filter (fun i => S.contains i) := fun x hx =>
        List.mem_filter.mpr ⟨by
          have := hsub x hx; have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl <;> decide,
          List.contains_iff_mem.mpr hx⟩
      have hl1 := list_len_le_of_nodup_subset _ _ ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _) ha
      have hl2 := list_len_le_of_nodup_subset _ _ hnd hb; omega
    simp only [order, List.length_append, rest, List.length_cons, List.length_nil] at hf ⊢; omega
  obtain ⟨p, hp, hmap, h5, h6⟩ := exists_b5_perm_from_order order hord_nd hord_len hord_lt
  refine ⟨p, hp, fun i hi => ?_, h5, h6⟩
  have hidx := List.idxOf_lt_length_of_mem hi
  have hget : order.getD (S.idxOf i) 0 = i := by
    have hlt_o : S.idxOf i < order.length := by simp [order]; omega
    have h1 := list_getElem_idxOf_eq S i hi
    simp only [List.getD, List.getElem?_eq_getElem hlt_o, order,
      List.getElem_append_left hidx]
    exact h1
  have hS_le : S.length ≤ 5 := by simp [order] at hord_len; omega
  have := hmap (S.idxOf i) (by omega)
  rw [hget] at this; rw [this]; exact hidx

-- Helper: any subset S of {0..6} maps to {7-|S|..6} by a perm of {0..6}
theorem exists_perm_to_high (S : List Nat) (hnd : S.Nodup) (hsub : ∀ i ∈ S, i < 7) :
    ∃ p : Nat → Nat, isPerm7 p ∧ (∀ i ∈ S, 7 - S.length ≤ p i) := by
  let rest := (List.range 7).filter (fun i => !S.contains i)
  let order := rest ++ S
  have hord_nd : order.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range.filter _, hnd, fun a ha b hb he => ?_⟩
    subst he; have hf := (List.mem_filter.mp ha).2
    have hcnt : S.contains a = true := List.contains_iff_mem.mpr hb
    rw [hcnt] at hf; cases hf
  have hord_lt : ∀ x ∈ order, x < 7 := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_range.mp (List.mem_filter.mp h).1
    · exact hsub x h
  have hord_len : order.length = 7 := by
    have hf := list_len_filter_add (List.range 7) (fun i => S.contains i)
    have h1 : ((List.range 7).filter (fun i => S.contains i)).length = S.length := by
      have ha : ∀ x ∈ (List.range 7).filter (fun i => S.contains i), x ∈ S := fun x hx =>
        List.contains_iff_mem.mp (List.mem_filter.mp hx).2
      have hb : ∀ x ∈ S, x ∈ (List.range 7).filter (fun i => S.contains i) := fun x hx =>
        List.mem_filter.mpr ⟨List.mem_range.mpr (hsub x hx), List.contains_iff_mem.mpr hx⟩
      have := list_len_le_of_nodup_subset _ _ (List.nodup_range.filter _) ha
      have := list_len_le_of_nodup_subset _ _ hnd hb; omega
    have h2 : (List.range 7).filter (fun i => !S.contains i) = rest := rfl
    have hlen_sum : rest.length + S.length = 7 := by
      have := hf; rw [List.length_range, h1, h2] at this; omega
    simp only [order, List.length_append]; omega
  have hmem_all : ∀ x < 7, x ∈ order := fun x hx => by
    by_cases hS : x ∈ S
    · exact List.mem_append_right _ hS
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simp [List.contains_iff_mem, hS]⟩)
  let p : Nat → Nat := fun x => if x < 7 then order.idxOf x else x
  refine ⟨p, ⟨fun x hx => by
      simp only [p, hx, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all x hx); omega,
    fun x y hx hy he => by
      simp only [p, hx, hy, ↓reduceIte] at he
      have h1 := list_getElem_idxOf_eq order x (hmem_all x hx)
      have h2 := list_getElem_idxOf_eq order y (hmem_all y hy)
      rw [← h1, ← h2]; congr 1⟩,
    fun i hi => by
      have hi7 := hsub i hi
      simp only [p, hi7, ↓reduceIte]
      have hnr : i ∉ rest := fun hm => by
        have hf := (List.mem_filter.mp hm).2
        have hcnt : S.contains i = true := List.contains_iff_mem.mpr hi
        rw [hcnt] at hf; cases hf
      have hrl : rest.length = 7 - S.length := by simp [order] at hord_len; omega
      have hpos : order.idxOf i = rest.length + S.idxOf i := by
        have hidx := list_getElem_idxOf_eq order i (hmem_all i hi7)
        have hlt_o := List.idxOf_lt_length_of_mem (hmem_all i hi7)
        by_cases hlt_r : order.idxOf i < rest.length
        · exfalso
          have hmem_r : order[order.idxOf i] ∈ rest := by
            simp only [order, List.getElem_append_left hlt_r]; exact List.getElem_mem hlt_r
          rw [hidx] at hmem_r; exact hnr hmem_r
        · have hge_r : rest.length ≤ order.idxOf i := by omega
          have hsub_idx : order.idxOf i - rest.length < S.length := by
            have h1 : order.length = rest.length + S.length := List.length_append; omega
          have heq : S[order.idxOf i - rest.length] = i := by
            have := hidx; simp only [order, List.getElem_append_right hge_r] at this; exact this
          have hi_eq := list_idxOf_getElem_eq S hnd (order.idxOf i - rest.length) hsub_idx
          rw [heq] at hi_eq; omega
      omega⟩

-- Helper: downsets of two incomparable elements in a Fishburn family are nested!
theorem downset_total_of_fishburn (F : List Nat) (hfb : isFishburnProp F)
    (a b : Nat) (ha : a ∈ F) (hb : b ∈ F) (hinc : isComp a b = false) :
    (∀ x ∈ F, isLt x a = true → isSub x b = true) ∨
    (∀ x ∈ F, isLt x b = true → isSub x a = true) := by
  have hsub_tr : ∀ u v w, isSub u v = true → isSub v w = true → isSub u w = true := fun u v w h1 h2 => by
    simp only [isSub, beq_iff_eq] at h1 h2 ⊢
    apply Nat.eq_of_testBit_eq; intro j
    have e1 := congrArg (fun (z : Nat) => z.testBit j) h1
    have e2 := congrArg (fun (z : Nat) => z.testBit j) h2
    simp only [Nat.testBit_and] at e1 e2 ⊢
    cases hu : u.testBit j <;> cases hv : v.testBit j <;> cases hw : w.testBit j <;> simp_all
  have hnc_ab : isSub a b = false ∧ isSub b a = false := by
    simp only [isComp, Bool.or_eq_false_iff] at hinc; exact hinc
  cases h1 : F.any (fun x => isLt x a && !isSub x b)
  · left; intro x hx hlt
    have hf := List.any_eq_false.mp h1 x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hf
    cases hs : isSub x b
    · exfalso; exact absurd rfl (hf hlt |> fun h => by rw [hs] at h; exact h)
    · rfl
  · cases h2 : F.any (fun x => isLt x b && !isSub x a)
    · right; intro x hx hlt
      have hf := List.any_eq_false.mp h2 x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hf
      cases hs : isSub x a
      · exfalso; exact absurd rfl (hf hlt |> fun h => by rw [hs] at h; exact h)
      · rfl
    · exfalso
      obtain ⟨x1, hx1, hxt1⟩ := List.any_eq_true.mp h1
      obtain ⟨x2, hx2, hxt2⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxt1 hxt2
      obtain ⟨hlt1, hns1⟩ := hxt1
      obtain ⟨hlt2, hns2⟩ := hxt2
      have hs1a : isSub x1 a = true := (Bool.and_eq_true _ _ |>.mp hlt1).2
      have hs2b : isSub x2 b = true := (Bool.and_eq_true _ _ |>.mp hlt2).2
      have hnb1 : isSub b x1 = false := by
        cases h : isSub b x1
        · rfl
        · have := hsub_tr b x1 a h hs1a; rw [hnc_ab.2] at this; cases this
      have hna2 : isSub a x2 = false := by
        cases h : isSub a x2
        · rfl
        · have := hsub_tr a x2 b h hs2b; rw [hnc_ab.1] at this; cases this
      have h12 : isSub x1 x2 = false := by
        cases h : isSub x1 x2
        · rfl
        · have := hsub_tr x1 x2 b h hs2b; rw [hns1] at this; cases this
      have h21 : isSub x2 x1 = false := by
        cases h : isSub x2 x1
        · rfl
        · have := hsub_tr x2 x1 a h hs1a; rw [hns2] at this; cases this
      have hno := isFishburnProp_no_induced2C2 F hfb x1 hx1 a ha x2 hx2 b hb
      simp [isInduced2C2, hlt1, hlt2, isComp, h12, h21, hns1, hnb1, hns2, hna2, hnc_ab.1, hnc_ab.2] at hno

-- Helper: two distinct masks with equal popCount7 are incomparable
theorem incomp_of_popCount7_eq (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hne : a ≠ b) (hpc : popCount7 a = popCount7 b) : isComp a b = false := by
  have hsub_ne : ∀ u v, u < 128 → v < 128 → isSub u v = true → popCount7 u = popCount7 v → u = v := by
    intro u v hu hv hs hp
    rw [popCount7_eq_popCount_7, popCount7_eq_popCount_7] at hp
    have hsb : ∀ j < 7, u.testBit j = true → v.testBit j = true := fun j hj h => by
      have := congrArg (fun (z : Nat) => z.testBit j) (by simpa [isSub] using hs)
      simp [Nat.testBit_and, h] at this; exact this
    have hpc_mono : ∀ n x y, (∀ j < n, x.testBit j = true → y.testBit j = true) →
        M2ExactRamsey.popCount n x ≤ M2ExactRamsey.popCount n y := by
      intro n; induction n with
      | zero => intro _ _ _; simp [M2ExactRamsey.popCount]
      | succ n ih =>
        intro x y hxy; simp only [M2ExactRamsey.popCount]
        have h0 : (x &&& 1) ≤ (y &&& 1) := by
          cases hx0 : x.testBit 0
          · have hn1 : (x &&& 1) ≠ 1 := fun e => by
              have := (M2ExactRamsey.bit_test_iff x 0).mp (by simpa using e); rw [hx0] at this; cases this
            have := Nat.and_le_right (n := x) (m := 1); omega
          · have hy0 := hxy 0 (by omega) hx0
            have h1 : (x &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff x 0).mpr hx0
            have h2 : (y &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff y 0).mpr hy0
            omega
        have hr := ih (x >>> 1) (y >>> 1) (fun j hj h => by
          simp only [Nat.testBit_shiftRight, Nat.add_comm 1 j] at h ⊢; exact hxy (j + 1) (by omega) h)
        omega
    have heq_b : ∀ n x y, (∀ j < n, x.testBit j = true → y.testBit j = true) →
        M2ExactRamsey.popCount n x = M2ExactRamsey.popCount n y → ∀ j < n, x.testBit j = y.testBit j := by
      intro n; induction n with
      | zero => intro _ _ _ _ j hj; omega
      | succ n ih =>
        intro x y hxy hpe; simp only [M2ExactRamsey.popCount] at hpe
        have h0_le : (x &&& 1) ≤ (y &&& 1) := by
          cases hx0 : x.testBit 0
          · have hn1 : (x &&& 1) ≠ 1 := fun e => by
              have := (M2ExactRamsey.bit_test_iff x 0).mp (by simpa using e); rw [hx0] at this; cases this
            have := Nat.and_le_right (n := x) (m := 1); omega
          · have hy0 := hxy 0 (by omega) hx0
            have h1 : (x &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff x 0).mpr hx0
            have h2 : (y &&& 1) = 1 := by simpa using (M2ExactRamsey.bit_test_iff y 0).mpr hy0
            omega
        have hr_le := hpc_mono n (x >>> 1) (y >>> 1) (fun j hj h => by
          simp only [Nat.testBit_shiftRight, Nat.add_comm 1 j] at h ⊢; exact hxy (j + 1) (by omega) h)
        intro j hj; cases j with
        | zero => rw [Bool.eq_iff_iff, ← M2ExactRamsey.bit_test_iff, ← M2ExactRamsey.bit_test_iff]; simp [show (x &&& 1) = (y &&& 1) by omega]
        | succ j' =>
          have := ih (x >>> 1) (y >>> 1) (fun k hk h => by simp only [Nat.testBit_shiftRight, Nat.add_comm 1 k] at h ⊢; exact hxy (k + 1) (by omega) h) (by omega) j' (by omega)
          simpa [Nat.testBit_shiftRight, Nat.add_comm 1 j'] using this
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 7
    · exact heq_b 7 u v hsb hp j hj
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)
      rw [Nat.testBit_lt_two_pow (by omega : u < 2 ^ j), Nat.testBit_lt_two_pow (by omega : v < 2 ^ j)]
  cases h1 : isSub a b <;> cases h2 : isSub b a
  · simp [isComp, h1, h2]
  · exact absurd (hsub_ne b a hb ha h2 hpc.symm).symm hne
  · exact absurd (hsub_ne a b ha hb h1 hpc) hne
  · exact absurd (hsub_ne a b ha hb h1 hpc) hne

-- Helper: bit lookup under permMask7
theorem permMask7_testBit_of_eq (p : Nat → Nat) (hp : isPerm7 p) (m k j : Nat)
    (hk : k < 7) (hpk : p k = j) :
    (permMask7 p m).testBit j = m.testBit k := by
  rw [← hpk]; exact permMask7_testBit_at p hp m k hk

-- Helper: any two elements a, b in B_5 of size 2..4 give one of B / C1 / C2 up to b5 perm
theorem b5_ge2_fishburn_le_56 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x)
    (hfb : isFishburnProp L) : sumW7 L ≤ 56 := by
  let L3 := L.filter (fun x => popCount7 x == 3)
  let L4 := L.filter (fun x => popCount7 x == 4)
  let L2 := L.filter (fun x => popCount7 x == 2)
  have hsum_sp : sumW7 L = sumW7 L2 + sumW7 L3 + sumW7 L4 := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, popCount7 x = 2 ∨ popCount7 x = 3 ∨ popCount7 x = 4) →
        sumW7 xs = sumW7 (xs.filter (fun x => popCount7 x == 2)) +
                   sumW7 (xs.filter (fun x => popCount7 x == 3)) +
                   sumW7 (xs.filter (fun x => popCount7 x == 4)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rs ih =>
        intro hxs; have hr := ih (fun w hw => hxs w (List.mem_cons_of_mem x hw))
        rcases hxs x List.mem_cons_self with h|h|h <;> simp [sumW7, h] <;> omega
    exact haux L (fun x hx => by
      have ⟨h1, h2, h3⟩ := hsub x hx
      have : popCount7 x ≤ 4 := by
        have hlt : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                   x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
        rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      omega)
  have hperm_L : ∀ (p : Nat → Nat), isPerm7 p → p 5 = 5 → p 6 = 6 →
      let Lp := L.map (permMask7 p)
      Lp.Nodup ∧ (∀ x ∈ Lp, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x) ∧
      isFishburnProp Lp ∧ sumW7 Lp = sumW7 L := fun p hp h5 h6 => by
    have hnd' := map_nodup_of_inj hnd (fun u hu v hv he =>
      permMask7_inj p hp u v (by have := (hsub u hu).2.1; omega) (by have := (hsub v hv).2.1; omega) he)
    have hsub' : ∀ y ∈ L.map (permMask7 p), 1 ≤ y ∧ y ≤ 30 ∧ 2 ≤ popCount7 y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have ⟨hx1, hx2, hx3⟩ := hsub x hx
      have hge := permMask7_mem_b7 p hp hx1 (by omega)
      have hb5 : (permMask7 p x).testBit 5 = false := by
        rw [permMask7_testBit_of_eq p hp x 5 5 (by omega) h5]
        exact Nat.testBit_lt_two_pow (by omega : x < 32)
      have hb6 : (permMask7 p x).testBit 6 = false := by
        rw [permMask7_testBit_of_eq p hp x 6 6 (by omega) h6]
        exact Nat.testBit_lt_two_pow (by omega : x < 64)
      have hlt32 : permMask7 p x < 32 :=
        if hlt : permMask7 p x < 32 then hlt else by
          exfalso
          have hhi : permMask7 p x < 128 := by have := hge.2; omega
          have : (permMask7 p x).testBit 5 = true ∨ (permMask7 p x).testBit 6 = true := by
            by_cases h64 : 64 ≤ permMask7 p x
            · right; rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
            · left; rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
          rcases this with h | h <;> simp_all
      have hpc' := permMask7_popCount7 p hp x
      have hne31 : permMask7 p x ≠ 31 := fun e => by
        rw [e] at hpc'; have h31 : popCount7 31 = 5 := by decide
        have hle4 : popCount7 x ≤ 4 := by
          have : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                 x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        omega
      exact ⟨hge.1, by omega, by omega⟩
    exact ⟨hnd', hsub', isFishburnProp_perm7 p hp L (fun x hx => by have := (hsub x hx).2.1; omega) hfb,
      sumW7_map_permMask7 p hp L⟩
  -- Shared cert-checking closure for two elements (u, v) mapped to (tu, tv)
  have hcert_apply : ∀ (p : Nat → Nat) (u v tu tv : Nat) (pool : List Nat) (code : List Nat) (fuel : Nat),
      isPerm7 p → p 5 = 5 → p 6 = 6 →
      u ∈ L → v ∈ L → tu ≠ tv →
      permMask7 p u = tu → permMask7 p v = tv →
      w7 tu = 3 → w7 tv = 3 →
      (∀ x ∈ L, isLt x v = true → isSub x u = true) →
      (∀ y, 1 ≤ y ∧ y ≤ 30 ∧ 2 ≤ popCount7 y → y ≠ tu → y ≠ tv →
        ¬(isLt y tv = true ∧ isSub y tu = false) → y ∈ pool) →
      checkFBCode fuel code pool [tu, tv] 6 56 = some [] →
      sumW7 L ≤ 56 := fun p u v tu tv pool code fuel hp h5 h6 hu hv htne hpmu hpmv hwtu hwtv hkill hpool hcert => by
    obtain ⟨hnd', hsub', hfb', hsum'⟩ := hperm_L p hp h5 h6
    let Lp := L.map (permMask7 p)
    let M := (Lp.erase tu).erase tv
    have hu_Lp : tu ∈ Lp := hpmu ▸ List.mem_map_of_mem hu
    have hv_Lp : tv ∈ Lp.erase tu := (List.mem_erase_of_ne (Ne.symm htne)).mpr (hpmv ▸ List.mem_map_of_mem hv)
    have hM_sub : ∀ y ∈ M, y ∈ pool := fun y hy => by
      have hnetv : y ≠ tv := (List.Nodup.mem_erase_iff (hnd'.erase tu) |>.mp hy).1
      have hnetu : y ≠ tu := (List.Nodup.mem_erase_iff hnd' |>.mp (List.mem_of_mem_erase hy)).1
      have hyLp : y ∈ Lp := List.mem_of_mem_erase (List.mem_of_mem_erase hy)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hyLp
      have hnk : ¬(isLt (permMask7 p x) tv = true ∧ isSub (permMask7 p x) tu = false) := by
        rintro ⟨hltv', hnsu'⟩
        rw [← hpmv, permMask7_isLt p hp x v (by have := (hsub x hx).2.1; omega) (by have := (hsub v hv).2.1; omega)] at hltv'
        have hsu := hkill x hx hltv'
        have hsu' : isSub (permMask7 p x) tu = true := by
          rw [← hpmu, permMask7_isSub p hp x u (by have := (hsub x hx).2.1; omega) (by have := (hsub u hu).2.1; omega)]
          exact hsu
        rw [hsu'] at hnsu'; cases hnsu'
      exact hpool (permMask7 p x) (hsub' _ hyLp) hnetu hnetv hnk
    have hM_fb : isFishburnProp (M ++ [tu, tv]) := by
      have hmem : ∀ y, y ∈ M ++ [tu, tv] → y ∈ Lp := fun y hy => by
        rcases List.mem_append.mp hy with h | h
        · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
        · rcases List.mem_cons.mp h with rfl | h'; exact hu_Lp; simp at h'; subst h'; exact List.mem_of_mem_erase hv_Lp
      intro x hx y hy; rcases hfb' x (hmem x hx) y (hmem y hy) with hl | hr
      · left; intro z hz; exact hl z (hmem z hz)
      · right; intro z hz; exact hr z (hmem z hz)
    have hbd := checkFBCode_sound fuel 56 code pool M [tu, tv] 6 [] hcert ((hnd'.erase tu).erase tv) hM_sub hM_fb
    have hs1 := sumW7_erase_of_mem Lp tu hu_Lp
    have hs2 := sumW7_erase_of_mem (Lp.erase tu) tv hv_Lp
    change sumW7 Lp = w7 tu + sumW7 (Lp.erase tu) at hs1
    change sumW7 (Lp.erase tu) = w7 tv + sumW7 M at hs2
    change sumW7 Lp = sumW7 L at hsum'
    omega
  -- Helper: check permMask7 p u = target from an order of {0..4} matching bits!
  have hmatch5 : ∀ (p : Nat → Nat) (u tu : Nat), isPerm7 p → p 5 = 5 → p 6 = 6 → u < 32 → tu < 32 →
      (∀ i < 5, (permMask7 p u).testBit i = tu.testBit i) → permMask7 p u = tu := fun p u tu hp h5 h6 hu htu hbits => by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj5 : j < 5
    · exact hbits j hj5
    · by_cases hj7 : j < 7
      · have hjc : j = 5 ∨ j = 6 := by omega
        rcases hjc with rfl|rfl
        · rw [permMask7_testBit_of_eq p hp u 5 5 (by omega) h5, Nat.testBit_lt_two_pow hu, Nat.testBit_lt_two_pow htu]
        · rw [permMask7_testBit_of_eq p hp u 6 6 (by omega) h6, Nat.testBit_lt_two_pow (by omega : u < 64), Nat.testBit_lt_two_pow (by omega : tu < 64)]
      · have h1 : permMask7 p u < 2 ^ j := by
          have := permMask7_lt_128 p hp u; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); omega
        have h2 : tu < 2 ^ j := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j); omega
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  -- Split on |L4| >= 2, |L3| >= 2, or both <= 1!
  by_cases h4 : 2 ≤ L4.length
  · cases hf : L4 with
    | nil => simp [hf] at h4
    | cons a rs => cases rs with
      | nil => simp [hf] at h4
      | cons b _ =>
        have ha_m := List.mem_filter.mp (by change a ∈ L4; rw [hf]; exact List.mem_cons_self)
        have hb_m := List.mem_filter.mp (by change b ∈ L4; rw [hf]; exact List.mem_cons_of_mem a List.mem_cons_self)
        have hnd4 : L4.Nodup := hnd.filter (fun x => popCount7 x == 4)
        rw [hf] at hnd4
        have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd4).1 (e ▸ List.mem_cons_self)
        have hwlog : ∃ u v, u ∈ L ∧ v ∈ L ∧ u ≠ v ∧ popCount7 u = 4 ∧ popCount7 v = 4 ∧
            (∀ x ∈ L, isLt x v = true → isSub x u = true) := by
          have hinc := incomp_of_popCount7_eq a b (by have := (hsub a ha_m.1).2.1; omega)
            (by have := (hsub b hb_m.1).2.1; omega) hab (by rw [eq_of_beq ha_m.2, eq_of_beq hb_m.2])
          rcases downset_total_of_fishburn L hfb a b ha_m.1 hb_m.1 hinc with hl | hr
          · exact ⟨b, a, hb_m.1, ha_m.1, Ne.symm hab, eq_of_beq hb_m.2, eq_of_beq ha_m.2, hl⟩
          · exact ⟨a, b, ha_m.1, hb_m.1, hab, eq_of_beq ha_m.2, eq_of_beq hb_m.2, hr⟩
        obtain ⟨u, v, hu, hv, huv, hpu, hpv, hkill⟩ := hwlog
        have hmiss_ex : ∀ w, 1 ≤ w ∧ w ≤ 30 → popCount7 w = 4 → ∃ i < 5, w = 31 ^^^ (1 <<< i) := fun w ⟨h1, h2⟩ hpw => by
          have : w=1∨w=2∨w=3∨w=4∨w=5∨w=6∨w=7∨w=8∨w=9∨w=10∨w=11∨w=12∨w=13∨w=14∨w=15∨
                 w=16∨w=17∨w=18∨w=19∨w=20∨w=21∨w=22∨w=23∨w=24∨w=25∨w=26∨w=27∨w=28∨w=29∨w=30 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            first | exact ⟨4, by omega, by decide⟩ | exact ⟨3, by omega, by decide⟩ | exact ⟨2, by omega, by decide⟩ |
                    exact ⟨1, by omega, by decide⟩ | exact ⟨0, by omega, by decide⟩ | (exfalso; revert hpw; decide)
        obtain ⟨iu, hiu, hueq⟩ := hmiss_ex u ⟨(hsub u hu).1, (hsub u hu).2.1⟩ hpu
        obtain ⟨iv, hiv, hveq⟩ := hmiss_ex v ⟨(hsub v hv).1, (hsub v hv).2.1⟩ hpv
        have hne_i : iu ≠ iv := fun e => huv (by rw [hueq, hveq, e])
        -- Construct explicit 5-element perm sending iu -> 4, iv -> 3
        let rest := [0,1,2,3,4].filter (fun k => k != iu && k != iv)
        let ord := rest ++ [iv, iu]
        have hord_nd : ord.Nodup := by
          rw [List.nodup_append]
          refine ⟨(by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, by simp [Ne.symm hne_i], fun x hx y hy he => ?_⟩
          subst he; have hxf := (List.mem_filter.mp hx).2
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp at hxf
          · simp at hy'; subst hy'; simp at hxf
        have hord_lt : ∀ x ∈ ord, x < 5 := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · have hm := (List.mem_filter.mp h).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
          · rcases List.mem_cons.mp h with rfl | h'; exact hiv; simp at h'; subst h'; exact hiu
        have hord_len : ord.length = 5 := by
          have h1 : iu=0∨iu=1∨iu=2∨iu=3∨iu=4 := by omega
          have h2 : iv=0∨iv=1∨iv=2∨iv=3∨iv=4 := by omega
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl|rfl <;>
            first | (exact absurd rfl hne_i) | rfl
        obtain ⟨p, hp, hpmap, h5, h6⟩ := exists_b5_perm_from_order ord hord_nd hord_len hord_lt
        have hbit_ord : ∀ j < 5, ∀ w, (permMask7 p w).testBit j = w.testBit (ord.getD j 0) := fun j hj w => by
          have hm : ord.getD j 0 ∈ ord := by
            have hlt : j < ord.length := by omega
            simp only [List.getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
          exact permMask7_testBit_of_eq p hp w (ord.getD j 0) j (by have := hord_lt _ hm; omega) (hpmap j hj)
        have hrl : rest.length = 3 := by simp [ord] at hord_len; omega
        have hget4 : ord.getD 4 0 = iu := by
          simp [ord, List.getD, List.getElem?_append_right (by omega : rest.length ≤ 4), hrl]
        have hget3 : ord.getD 3 0 = iv := by
          simp [ord, List.getD, List.getElem?_append_right (by omega : rest.length ≤ 3), hrl]
        have hget_lt3 : ∀ j < 3, ord.getD j 0 ≠ iu ∧ ord.getD j 0 ≠ iv ∧ ord.getD j 0 < 5 := fun j hj => by
          have hm : ord.getD j 0 ∈ rest := by
            have : j < rest.length := by omega
            simp only [ord, List.getD, List.getElem?_append_left this, List.getElem?_eq_getElem this]; exact List.getElem_mem this
          have hmf := List.mem_filter.mp hm
          have h5' : ord.getD j 0 < 5 := by
            have hm' := hmf.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with e|e|e|e|e <;> (rw [e]; decide)
          have hne := hmf.2; simp only [Bool.and_eq_true, bne_iff_ne] at hne
          exact ⟨hne.1, hne.2, h5'⟩
        have hbit_miss : ∀ a b : Nat, a < 5 → b < 5 → (31 ^^^ (1 <<< a)).testBit b = decide (b ≠ a) := by
          intro a b ha hb
          have ha' : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
          have hb' : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
          rcases ha' with rfl|rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl|rfl <;> decide
        have hpm_u : permMask7 p u = 15 := hmatch5 p u 15 hp h5 h6 (by have := (hsub u hu).2.1; omega) (by omega) (fun j hj => by
          rw [hbit_ord j hj u, hueq]
          have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases hjc with rfl|rfl|rfl|rfl|rfl
          · have ⟨hne, _, hlt⟩ := hget_lt3 0 (by omega); rw [hbit_miss iu _ hiu hlt]; exact decide_eq_true hne
          · have ⟨hne, _, hlt⟩ := hget_lt3 1 (by omega); rw [hbit_miss iu _ hiu hlt]; exact decide_eq_true hne
          · have ⟨hne, _, hlt⟩ := hget_lt3 2 (by omega); rw [hbit_miss iu _ hiu hlt]; exact decide_eq_true hne
          · rw [hget3, hbit_miss iu iv hiu hiv]; exact decide_eq_true (Ne.symm hne_i)
          · rw [hget4, hbit_miss iu iu hiu hiu]; simp; rfl)
        have hpm_v : permMask7 p v = 23 := hmatch5 p v 23 hp h5 h6 (by have := (hsub v hv).2.1; omega) (by omega) (fun j hj => by
          rw [hbit_ord j hj v, hveq]
          have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases hjc with rfl|rfl|rfl|rfl|rfl
          · have ⟨_, hne, hlt⟩ := hget_lt3 0 (by omega); rw [hbit_miss iv _ hiv hlt]; exact decide_eq_true hne
          · have ⟨_, hne, hlt⟩ := hget_lt3 1 (by omega); rw [hbit_miss iv _ hiv hlt]; exact decide_eq_true hne
          · have ⟨_, hne, hlt⟩ := hget_lt3 2 (by omega); rw [hbit_miss iv _ hiv hlt]; exact decide_eq_true hne
          · rw [hget3, hbit_miss iv iv hiv hiv]; simp; rfl
          · rw [hget4, hbit_miss iv iu hiv hiu]; exact decide_eq_true hne_i)
        exact hcert_apply p u v 15 23 [3,5,6,7,9,10,11,12,13,14,24,25,26,27,28,29,30] caseB_code 308
          hp h5 h6 hu hv (by decide) hpm_u hpm_v (by decide) (by decide) hkill
          (fun y ⟨h1, h2, h3⟩ h15 h23 hnk => by
            have hall : (List.range' 1 30).all (fun z =>
                !(2 ≤ popCount7 z) || z == 15 || z == 23 || (isLt z 23 && !isSub z 15) ||
                ([3,5,6,7,9,10,11,12,13,14,24,25,26,27,28,29,30] : List Nat).contains z) = true := by decide
            have h := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not, List.contains_iff_mem] at h
            rcases h with (((h | h) | h) | h) | h
            · exact absurd h3 h
            · exact absurd h h15
            · exact absurd h h23
            · exact absurd ⟨h.1, h.2⟩ hnk
            · exact h)
          caseB_cert
  · by_cases h3 : 2 ≤ L3.length
    · cases hf : L3 with
      | nil => simp [hf] at h3
      | cons a rs => cases rs with
        | nil => simp [hf] at h3
        | cons b _ =>
          have ha_m := List.mem_filter.mp (by change a ∈ L3; rw [hf]; exact List.mem_cons_self)
          have hb_m := List.mem_filter.mp (by change b ∈ L3; rw [hf]; exact List.mem_cons_of_mem a List.mem_cons_self)
          have hnd3 : L3.Nodup := hnd.filter (fun x => popCount7 x == 3)
          rw [hf] at hnd3
          have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd3).1 (e ▸ List.mem_cons_self)
          have hdir : ∃ u v, u ∈ L ∧ v ∈ L ∧ u ≠ v ∧ popCount7 u = 3 ∧ popCount7 v = 3 ∧
              (∀ x ∈ L, isLt x v = true → isSub x u = true) := by
            have hinc := incomp_of_popCount7_eq a b (by have := (hsub a ha_m.1).2.1; omega)
              (by have := (hsub b hb_m.1).2.1; omega) hab (by rw [eq_of_beq ha_m.2, eq_of_beq hb_m.2])
            rcases downset_total_of_fishburn L hfb a b ha_m.1 hb_m.1 hinc with hl | hr
            · exact ⟨b, a, hb_m.1, ha_m.1, Ne.symm hab, eq_of_beq hb_m.2, eq_of_beq ha_m.2, hl⟩
            · exact ⟨a, b, ha_m.1, hb_m.1, hab, eq_of_beq ha_m.2, eq_of_beq hb_m.2, hr⟩
          obtain ⟨u, v, hu, hv, huv, hpu, hpv, hkill⟩ := hdir
          -- Compute exact 1-line orbit classification of (u, v) in B_5 triples!
          let triples : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]
          have htr_mem : ∀ w, 1 ≤ w ∧ w ≤ 30 → popCount7 w = 3 → w ∈ triples := fun w ⟨h1, h2⟩ hpw => by
            have : w=1∨w=2∨w=3∨w=4∨w=5∨w=6∨w=7∨w=8∨w=9∨w=10∨w=11∨w=12∨w=13∨w=14∨w=15∨
                   w=16∨w=17∨w=18∨w=19∨w=20∨w=21∨w=22∨w=23∨w=24∨w=25∨w=26∨w=27∨w=28∨w=29∨w=30 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              first | decide | (exfalso; revert hpw; decide)
          have hut : u ∈ triples := htr_mem u ⟨(hsub u hu).1, (hsub u hu).2.1⟩ hpu
          have hvt : v ∈ triples := htr_mem v ⟨(hsub v hv).1, (hsub v hv).2.1⟩ hpv
          have hinter : popCount7 (u &&& v) = 2 ∨ popCount7 (u &&& v) = 1 := by
            have hall : triples.all (fun x => triples.all (fun y => x == y || popCount7 (x &&& y) == 2 || popCount7 (x &&& y) == 1)) = true := by decide
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall u hut) v hvt
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with (he | h2) | h1; exact absurd he huv; exact Or.inl h2; exact Or.inr h1
          have hlen_pc : ∀ w, w ∈ triples → ([0,1,2,3,4].filter (fun i => w.testBit i)).length = 3 := fun w hw =>
            eq_of_beq (List.all_eq_true.mp (by decide : triples.all (fun w => ([0,1,2,3,4].filter (fun i => w.testBit i)).length == 3) = true) w hw)
          rcases hinter with hi2 | hi1
          · -- C1: |u & v| = 2 => (u, v) -> (7, 11)
            let b_comm := [0,1,2,3,4].filter (fun i => (u &&& v).testBit i)
            let b_u := [0,1,2,3,4].filter (fun i => u.testBit i && !v.testBit i)
            let b_v := [0,1,2,3,4].filter (fun i => !u.testBit i && v.testBit i)
            let b_rest := [0,1,2,3,4].filter (fun i => !u.testBit i && !v.testBit i)
            let ord := b_comm ++ b_u ++ b_v ++ b_rest
            have hlen_c : b_comm.length = 2 := by
              have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide :
                triples.all (fun x => triples.all (fun y => !(popCount7 (x &&& y) == 2) ||
                  ([0,1,2,3,4].filter (fun i => (x &&& y).testBit i)).length == 2)) = true) u hut) v hvt
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
              rcases h with h | h; exact absurd hi2 h; exact h
            have hlen_u : b_u.length = 1 := by
              have hfu := list_len_filter_add ([0,1,2,3,4].filter (fun i => u.testBit i)) (fun i => v.testBit i)
              have hc : ([0,1,2,3,4].filter (fun i => u.testBit i)).filter (fun i => v.testBit i) = b_comm := by simp [b_comm, List.filter_filter, Nat.testBit_and, Bool.and_comm]
              have hd : ([0,1,2,3,4].filter (fun i => u.testBit i)).filter (fun i => !v.testBit i) = b_u := by simp [b_u, List.filter_filter, Bool.and_comm]
              rw [hc, hd, hlen_c, hlen_pc u hut] at hfu; omega
            have hlen_v : b_v.length = 1 := by
              have hfv := list_len_filter_add ([0,1,2,3,4].filter (fun i => v.testBit i)) (fun i => u.testBit i)
              have hc : ([0,1,2,3,4].filter (fun i => v.testBit i)).filter (fun i => u.testBit i) = b_comm := by simp [b_comm, List.filter_filter, Nat.testBit_and]
              have hd : ([0,1,2,3,4].filter (fun i => v.testBit i)).filter (fun i => !u.testBit i) = b_v := by simp [b_v, List.filter_filter]
              rw [hc, hd, hlen_c, hlen_pc v hvt] at hfv; omega
            have hord_nd : ord.Nodup := by
              have hnd5 : ([0,1,2,3,4] : List Nat).Nodup := by decide
              simp only [ord, List.nodup_append]
              refine ⟨⟨⟨hnd5.filter _, hnd5.filter _, fun x hx y hy e => by subst e; simp [b_comm, b_u, Nat.testBit_and] at hx hy; simp_all⟩,
                hnd5.filter _, fun x hx y hy e => by subst e; simp [b_comm, b_u, b_v, Nat.testBit_and] at hx hy; rcases hx with h|h <;> simp_all⟩,
                hnd5.filter _, fun x hx y hy e => by subst e; simp [b_comm, b_u, b_v, b_rest, Nat.testBit_and] at hx hy; rcases hx with (h|h)|h <;> simp_all⟩
            have hord_lt : ∀ x ∈ ord, x < 5 := fun x hx => by
              simp only [ord, List.mem_append, b_comm, b_u, b_v, b_rest, List.mem_filter] at hx
              rcases hx with ((⟨h, _⟩|⟨h, _⟩)|⟨h, _⟩)|⟨h, _⟩ <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
            have hmem_5 : ∀ x ∈ ([0,1,2,3,4] : List Nat), x ∈ ord := fun x hx => by
              simp only [ord, List.mem_append, b_comm, b_u, b_v, b_rest, List.mem_filter, hx, true_and]
              cases hu' : u.testBit x <;> cases hv' : v.testBit x <;> simp [Nat.testBit_and, hu', hv']
            have hord_len : ord.length = 5 := by
              have h1 := list_len_le_of_nodup_subset [0,1,2,3,4] ord (by decide) hmem_5
              have h2 := list_len_le_of_nodup_subset ord [0,1,2,3,4] hord_nd (fun x hx => by
                have := hord_lt x hx; have hx5 : x=0∨x=1∨x=2∨x=3∨x=4 := by omega
                rcases hx5 with h|h|h|h|h <;> (rw [h]; decide))
              change 5 ≤ ord.length at h1; change ord.length ≤ 5 at h2; omega
            obtain ⟨p, hp, hpmap, h5, h6⟩ := exists_b5_perm_from_order ord hord_nd hord_len hord_lt
            have hbit_ord : ∀ j < 5, ∀ w, (permMask7 p w).testBit j = w.testBit (ord.getD j 0) := fun j hj w => by
              have hm : ord.getD j 0 ∈ ord := by
                have hlt : j < ord.length := by omega
                simp only [List.getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
              exact permMask7_testBit_of_eq p hp w (ord.getD j 0) j (by have := hord_lt _ hm; omega) (hpmap j hj)
            have hpm_u : permMask7 p u = 7 := hmatch5 p u 7 hp h5 h6 (by have := (hsub u hu).2.1; omega) (by omega) (fun j hj => by
              rw [hbit_ord j hj u]
              have hlen_r : b_rest.length = 1 := by simp only [ord, List.length_append] at hord_len; omega
              have hget_c : ∀ k < 2, ord.getD k 0 ∈ b_comm := fun k hk => by
                have hk' : k < b_comm.length := by omega
                have hlt : k < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt,
                  List.getElem?_append_left (by simp only [List.length_append]; omega : k < (b_comm ++ b_u).length),
                  List.getElem?_append_left hk', List.getElem?_eq_getElem hk']; exact List.getElem_mem hk'
              have hget_u : ord.getD 2 0 ∈ b_u := by
                have hlt : 2 < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                have hlt2 : 2 < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                have hge : b_comm.length ≤ 2 := by omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_left hlt2,
                  List.getElem?_append_right hge, List.getElem?_eq_getElem (by omega : 2 - b_comm.length < b_u.length)]
                exact List.getElem_mem _
              have hget_v : ord.getD 3 0 ∈ b_v := by
                have hlt : 3 < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                have hge : (b_comm ++ b_u).length ≤ 3 := by simp only [List.length_append]; omega
                have hsub3 : 3 - (b_comm ++ b_u).length < b_v.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub3]
                exact List.getElem_mem hsub3
              have hget_r : ord.getD 4 0 ∈ b_rest := by
                have hge : (b_comm ++ b_u ++ b_v).length ≤ 4 := by simp only [List.length_append]; omega
                have hsub4 : 4 - (b_comm ++ b_u ++ b_v).length < b_rest.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub4]
                exact List.getElem_mem hsub4
              have hjc : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
              rcases hjc with rfl|rfl|rfl|rfl|rfl
              · have h := (List.mem_filter.mp (hget_c 0 (by omega))).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp (hget_c 1 (by omega))).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp hget_u).2; simp only [Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp hget_v).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp hget_r).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1]; rfl)
            have hpm_v : permMask7 p v = 11 := hmatch5 p v 11 hp h5 h6 (by have := (hsub v hv).2.1; omega) (by omega) (fun j hj => by
              rw [hbit_ord j hj v]
              have hlen_r : b_rest.length = 1 := by simp only [ord, List.length_append] at hord_len; omega
              have hget_c : ∀ k < 2, ord.getD k 0 ∈ b_comm := fun k hk => by
                have hk' : k < b_comm.length := by omega
                have hlt : k < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt,
                  List.getElem?_append_left (by simp only [List.length_append]; omega : k < (b_comm ++ b_u).length),
                  List.getElem?_append_left hk', List.getElem?_eq_getElem hk']; exact List.getElem_mem hk'
              have hget_u : ord.getD 2 0 ∈ b_u := by
                have hlt : 2 < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                have hlt2 : 2 < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                have hge : b_comm.length ≤ 2 := by omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_left hlt2,
                  List.getElem?_append_right hge, List.getElem?_eq_getElem (by omega : 2 - b_comm.length < b_u.length)]
                exact List.getElem_mem _
              have hget_v : ord.getD 3 0 ∈ b_v := by
                have hlt : 3 < (b_comm ++ b_u ++ b_v).length := by simp only [List.length_append]; omega
                have hge : (b_comm ++ b_u).length ≤ 3 := by simp only [List.length_append]; omega
                have hsub3 : 3 - (b_comm ++ b_u).length < b_v.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub3]
                exact List.getElem_mem hsub3
              have hget_r : ord.getD 4 0 ∈ b_rest := by
                have hge : (b_comm ++ b_u ++ b_v).length ≤ 4 := by simp only [List.length_append]; omega
                have hsub4 : 4 - (b_comm ++ b_u ++ b_v).length < b_rest.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub4]
                exact List.getElem_mem hsub4
              have hjc : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
              rcases hjc with rfl|rfl|rfl|rfl|rfl
              · have h := (List.mem_filter.mp (hget_c 0 (by omega))).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp (hget_c 1 (by omega))).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp hget_u).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp hget_v).2; simp only [Bool.and_eq_true] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp hget_r).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.2]; rfl)
            exact hcert_apply p u v 7 11 [3,5,6,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30] caseC1_code 1076
              hp h5 h6 hu hv (by decide) hpm_u hpm_v (by decide) (by decide) hkill
              (fun y ⟨h1, h2, h3⟩ h7 h11 hnk => by
                have hall : (List.range' 1 30).all (fun z =>
                    !(2 ≤ popCount7 z) || z == 7 || z == 11 || (isLt z 11 && !isSub z 7) ||
                    ([3,5,6,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).contains z) = true := by decide
                have h := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not, List.contains_iff_mem] at h
                rcases h with (((h | h) | h) | h) | h
                · exact absurd h3 h
                · exact absurd h h7
                · exact absurd h h11
                · exact absurd ⟨h.1, h.2⟩ hnk
                · exact h)
              caseC1_cert
          · -- C2: |u & v| = 1 => (u, v) -> (7, 25)
            let b_comm := [0,1,2,3,4].filter (fun i => (u &&& v).testBit i)
            let b_u := [0,1,2,3,4].filter (fun i => u.testBit i && !v.testBit i)
            let b_v := [0,1,2,3,4].filter (fun i => !u.testBit i && v.testBit i)
            let ord := b_comm ++ b_u ++ b_v
            have hlen_c : b_comm.length = 1 := by
              have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide :
                triples.all (fun x => triples.all (fun y => !(popCount7 (x &&& y) == 1) ||
                  ([0,1,2,3,4].filter (fun i => (x &&& y).testBit i)).length == 1)) = true) u hut) v hvt
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
              rcases h with h | h; exact absurd hi1 h; exact h
            have hlen_u : b_u.length = 2 := by
              have hfu := list_len_filter_add ([0,1,2,3,4].filter (fun i => u.testBit i)) (fun i => v.testBit i)
              have hc : ([0,1,2,3,4].filter (fun i => u.testBit i)).filter (fun i => v.testBit i) = b_comm := by simp [b_comm, List.filter_filter, Nat.testBit_and, Bool.and_comm]
              have hd : ([0,1,2,3,4].filter (fun i => u.testBit i)).filter (fun i => !v.testBit i) = b_u := by simp [b_u, List.filter_filter, Bool.and_comm]
              rw [hc, hd, hlen_c, hlen_pc u hut] at hfu; omega
            have hlen_v : b_v.length = 2 := by
              have hfv := list_len_filter_add ([0,1,2,3,4].filter (fun i => v.testBit i)) (fun i => u.testBit i)
              have hc : ([0,1,2,3,4].filter (fun i => v.testBit i)).filter (fun i => u.testBit i) = b_comm := by simp [b_comm, List.filter_filter, Nat.testBit_and]
              have hd : ([0,1,2,3,4].filter (fun i => v.testBit i)).filter (fun i => !u.testBit i) = b_v := by simp [b_v, List.filter_filter]
              rw [hc, hd, hlen_c, hlen_pc v hvt] at hfv; omega
            have hord_nd : ord.Nodup := by
              have hnd5 : ([0,1,2,3,4] : List Nat).Nodup := by decide
              simp only [ord, List.nodup_append]
              exact ⟨⟨hnd5.filter _, hnd5.filter _, fun x hx y hy e => by subst e; simp [b_comm, b_u, Nat.testBit_and] at hx hy; simp_all⟩,
                hnd5.filter _, fun x hx y hy e => by subst e; simp [b_comm, b_u, b_v, Nat.testBit_and] at hx hy; rcases hx with h|h <;> simp_all⟩
            have hord_lt : ∀ x ∈ ord, x < 5 := fun x hx => by
              simp only [ord, List.mem_append, b_comm, b_u, b_v, List.mem_filter] at hx
              rcases hx with (⟨h, _⟩|⟨h, _⟩)|⟨h, _⟩ <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
            have hord_len : ord.length = 5 := by simp [ord, hlen_c, hlen_u, hlen_v]
            obtain ⟨p, hp, hpmap, h5, h6⟩ := exists_b5_perm_from_order ord hord_nd hord_len hord_lt
            have hbit_ord : ∀ j < 5, ∀ w, (permMask7 p w).testBit j = w.testBit (ord.getD j 0) := fun j hj w => by
              have hm : ord.getD j 0 ∈ ord := by
                have hlt : j < ord.length := by omega
                simp only [List.getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
              exact permMask7_testBit_of_eq p hp w (ord.getD j 0) j (by have := hord_lt _ hm; omega) (hpmap j hj)
            have hpm_u : permMask7 p u = 7 := hmatch5 p u 7 hp h5 h6 (by have := (hsub u hu).2.1; omega) (by omega) (fun j hj => by
              rw [hbit_ord j hj u]
              have hget_c : ord.getD 0 0 ∈ b_comm := by
                have hlt : 0 < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_left (by omega : 0 < b_comm.length),
                  List.getElem?_eq_getElem (by omega : 0 < b_comm.length)]; exact List.getElem_mem _
              have hget_u : ∀ k, (k = 1 ∨ k = 2) → ord.getD k 0 ∈ b_u := fun k hk => by
                have hlt : k < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                have hge : b_comm.length ≤ k := by omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem (by omega : k - b_comm.length < b_u.length)]; exact List.getElem_mem _
              have hget_v : ∀ k, (k = 3 ∨ k = 4) → ord.getD k 0 ∈ b_v := fun k hk => by
                have hge : (b_comm ++ b_u).length ≤ k := by simp only [List.length_append]; omega
                have hsub_k : k - (b_comm ++ b_u).length < b_v.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub_k]; exact List.getElem_mem hsub_k
              have hjc : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
              rcases hjc with rfl|rfl|rfl|rfl|rfl
              · have h := (List.mem_filter.mp hget_c).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp (hget_u 1 (Or.inl rfl))).2; simp only [Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp (hget_u 2 (Or.inr rfl))).2; simp only [Bool.and_eq_true] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp (hget_v 3 (Or.inl rfl))).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1]; rfl
              · have h := (List.mem_filter.mp (hget_v 4 (Or.inr rfl))).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1]; rfl)
            have hpm_v : permMask7 p v = 25 := hmatch5 p v 25 hp h5 h6 (by have := (hsub v hv).2.1; omega) (by omega) (fun j hj => by
              rw [hbit_ord j hj v]
              have hget_c : ord.getD 0 0 ∈ b_comm := by
                have hlt : 0 < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_left (by omega : 0 < b_comm.length),
                  List.getElem?_eq_getElem (by omega : 0 < b_comm.length)]; exact List.getElem_mem _
              have hget_u : ∀ k, (k = 1 ∨ k = 2) → ord.getD k 0 ∈ b_u := fun k hk => by
                have hlt : k < (b_comm ++ b_u).length := by simp only [List.length_append]; omega
                have hge : b_comm.length ≤ k := by omega
                simp only [List.getD, ord, List.getElem?_append_left hlt, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem (by omega : k - b_comm.length < b_u.length)]; exact List.getElem_mem _
              have hget_v : ∀ k, (k = 3 ∨ k = 4) → ord.getD k 0 ∈ b_v := fun k hk => by
                have hge : (b_comm ++ b_u).length ≤ k := by simp only [List.length_append]; omega
                have hsub_k : k - (b_comm ++ b_u).length < b_v.length := by simp only [List.length_append]; omega
                simp only [List.getD, ord, List.getElem?_append_right hge,
                  List.getElem?_eq_getElem hsub_k]; exact List.getElem_mem hsub_k
              have hjc : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
              rcases hjc with rfl|rfl|rfl|rfl|rfl
              · have h := (List.mem_filter.mp hget_c).2; simp only [Nat.testBit_and, Bool.and_eq_true] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp (hget_u 1 (Or.inl rfl))).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp (hget_u 2 (Or.inr rfl))).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp (hget_v 3 (Or.inl rfl))).2; simp only [Bool.and_eq_true] at h; rw [h.2]; rfl
              · have h := (List.mem_filter.mp (hget_v 4 (Or.inr rfl))).2; simp only [Bool.and_eq_true] at h; rw [h.2]; rfl)
            exact hcert_apply p u v 7 25 [3,5,6,10,11,12,13,14,15,18,19,20,21,22,23,26,27,28,29,30] caseC2_code 512
              hp h5 h6 hu hv (by decide) hpm_u hpm_v (by decide) (by decide) hkill
              (fun y ⟨h1, h2, h3⟩ h7 h25 hnk => by
                have hall : (List.range' 1 30).all (fun z =>
                    !(2 ≤ popCount7 z) || z == 7 || z == 25 || (isLt z 25 && !isSub z 7) ||
                    ([3,5,6,10,11,12,13,14,15,18,19,20,21,22,23,26,27,28,29,30] : List Nat).contains z) = true := by decide
                have h := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not, List.contains_iff_mem] at h
                rcases h with (((h | h) | h) | h) | h
                · exact absurd h3 h
                · exact absurd h h7
                · exact absurd h h25
                · exact absurd ⟨h.1, h.2⟩ hnk
                · exact h)
              caseC2_cert
    · -- Case A: |L3| <= 1 and |L4| <= 1 => 50 + 3 + 3 = 56
      have h2_le : sumW7 L2 ≤ 50 := by
        have hm : ∀ x ∈ L2, x ∈ ([3,5,6,9,10,12,17,18,20,24] : List Nat) := fun x hx => by
          have hx' := List.mem_filter.mp hx; have ⟨h1, h2, _⟩ := hsub x hx'.1; have hpc : popCount7 x = 2 := eq_of_beq hx'.2
          have : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                 x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            first | decide | (exfalso; revert hpc; decide)
        exact Nat.le_trans (sumW7_le_of_subset_nodup L2 _ (hnd.filter _) hm) (by decide)
      have h3_le : sumW7 L3 ≤ 3 := by
        cases hf : L3 with
        | nil => simp [sumW7]
        | cons x rs =>
          have : rs = [] := by rw [hf] at h3; cases rs <;> simp_all
          subst this; have hx := List.mem_filter.mp (by change x ∈ L3; rw [hf]; exact List.mem_cons_self)
          simp only [sumW7, w7_eq_wk7c x, eq_of_beq hx.2, wk7c]; omega
      have h4_le : sumW7 L4 ≤ 3 := by
        cases hf : L4 with
        | nil => simp [sumW7]
        | cons x rs =>
          have : rs = [] := by rw [hf] at h4; cases rs <;> simp_all
          subst this; have hx := List.mem_filter.mp (by change x ∈ L4; rw [hf]; exact List.mem_cons_self)
          simp only [sumW7, w7_eq_wk7c x, eq_of_beq hx.2, wk7c]; omega
      omega

end R4Exact

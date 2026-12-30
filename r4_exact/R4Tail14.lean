/-
  R4Tail14.lean - Standalone zero-Mathlib Lean 4.37.1 closure of the final
  canonical missing-endpoint subcase `(1, 4)` with `1 in N, 15 not in T`:
    - `b3_chain_bound_14`: exact 6-chain bound on B_3 giving `I + T <= 75`
      when `N = [1, 2, 4, 8]` and `125, 123, 119 not in T`.
    - `ab_1_4_no_B0_le_157`: complete proof that `sumW7 F <= 157`.

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4Sym
import R4MaxM
import R4Tail
import R4LYMEq

namespace R4Exact

-- ============================================================
-- 1. Exact B_3 6-chain bound for (1, 4) with N = [1, 2, 4, 8]
-- ============================================================

private def w7k14 (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem sumW7_erase_of_mem (xs : List Nat) (a : Nat) (h : a ∈ xs) :
    sumW7 xs = w7 a + sumW7 (xs.erase a) := by
  induction xs with
  | nil => cases h
  | cons x rs ih =>
    by_cases he : x = a
    · subst he; simp [sumW7, List.erase_cons_head]
    · have hr : a ∈ rs := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      have hne' : (x == a) = false := beq_false_of_ne he
      have her : (x :: rs).erase a = x :: rs.erase a := by simp [hne']
      rw [her]; simp only [sumW7, ih hr]; omega

private theorem permMask7_testBit_of_eq (p : Nat → Nat) (hp : isPerm7 p) (x i j : Nat)
    (hi : i < 7) (hij : p i = j) : (permMask7 p x).testBit j = x.testBit i := by
  have h1 := permMask7_testBit_at p hp x i hi
  rwa [hij] at h1

theorem b3_chain_bound_14 (T I : List Nat) (hndT : T.Nodup) (hndI : I.Nodup)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isSub y 15 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 15) = 0)
    (hTI_ac : isAntichainProp (T ++ I))
    (hno_cos : 125 ∉ T ∧ 123 ∉ T ∧ 119 ∉ T) :
    sumW7 I + sumW7 T ≤ 75 := by
  let f : Nat → Nat := fun x => x >>> 4
  have hf_b3 : ∀ x, 1 ≤ x ∧ x ≤ 126 → f x ≤ 7 := fun x ⟨_, h2⟩ => by
    rw [show f x = x >>> 4 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have hI_pos : ∀ z ∈ I, 1 ≤ f z ∧ f z ≤ 7 := fun z hz => by
    have ⟨h1, h2, hd⟩ := hbI z hz
    refine ⟨?_, hf_b3 z ⟨h1, h2⟩⟩
    have hc : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || decide (1 ≤ t >>> 4)) = true := by decide
    have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hr
    exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hd]))
  have hT_pos : ∀ y ∈ T, 1 ≤ f y ∧ f y ≤ 7 := fun y hy => by
    have ⟨h1, h2, hs1, hns15⟩ := hbT y hy
    refine ⟨?_, hf_b3 y ⟨h1, h2⟩⟩
    have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && !isSub t 15) || decide (1 ≤ t >>> 4)) = true := by decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hr
    exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hs1, hns15]))
  -- Partition T by popCount7 (y &&& 14) in {0, 1, 2, 3} -> exact 8 masks {0,2,4,8,6,10,12,14}
  -- Actually we only need to bound each of the 8 strata by its maximum over perms3!
  let stratum : Nat → List Nat := fun m => T.filter (fun y => (y &&& 14) == m)
  have hT_sp : sumW7 T = sumW7 (stratum 0) + sumW7 (stratum 2) + sumW7 (stratum 4) + sumW7 (stratum 8) +
      sumW7 (stratum 6) + sumW7 (stratum 10) + sumW7 (stratum 12) + sumW7 (stratum 14) := by
    have haux : ∀ xs : List Nat, sumW7 xs =
        sumW7 (xs.filter (fun y => (y &&& 14) == 0)) + sumW7 (xs.filter (fun y => (y &&& 14) == 2)) +
        sumW7 (xs.filter (fun y => (y &&& 14) == 4)) + sumW7 (xs.filter (fun y => (y &&& 14) == 8)) +
        sumW7 (xs.filter (fun y => (y &&& 14) == 6)) + sumW7 (xs.filter (fun y => (y &&& 14) == 10)) +
        sumW7 (xs.filter (fun y => (y &&& 14) == 12)) + sumW7 (xs.filter (fun y => (y &&& 14) == 14)) := by
      intro xs; induction xs with
      | nil => simp [sumW7]
      | cons x rs ih =>
        have h8 : (x &&& 14) = 0 ∨ (x &&& 14) = 2 ∨ (x &&& 14) = 4 ∨ (x &&& 14) = 8 ∨
                  (x &&& 14) = 6 ∨ (x &&& 14) = 10 ∨ (x &&& 14) = 12 ∨ (x &&& 14) = 14 := by
          have hc : (List.range 128).all (fun t =>
            (t &&& 14 == 0) || (t &&& 14 == 2) || (t &&& 14 == 4) || (t &&& 14 == 8) ||
            (t &&& 14 == 6) || (t &&& 14 == 10) || (t &&& 14 == 12) || (t &&& 14 == 14)) = true := by decide
          have hr := List.all_eq_true.mp hc (x % 128) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
          have heq : (x &&& 14) = ((x % 128) &&& 14) := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 4
            · rw [Nat.testBit_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
              simp [show k < 7 from by omega]
            · rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k); omega : 14 < 2^k)]; simp
          rw [heq]; simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with ((((((h | h) | h) | h) | h) | h) | h) | h <;> simp [h]
        rcases h8 with h|h|h|h|h|h|h|h <;> simp [sumW7, h] <;> omega
    exact haux T
  -- Helper: prefMask monotonicity via take_add
  have hpm_sub : ∀ (p : List Nat) {j k : Nat}, j ≤ k → isSub (prefMask p j) (prefMask p k) = true := by
    intro p j k hjk
    have htake : ∀ (xs : List Nat) (acc : Nat), isSub acc (xs.foldl (fun a b => a ||| (1 <<< b)) acc) = true := by
      intro xs; induction xs with
      | nil => intro acc; exact isSub_refl acc
      | cons x rs ih =>
        intro acc
        have h1 : isSub acc (acc ||| (1 <<< x)) = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_or]; cases acc.testBit i <;> simp
        exact isSub_trans h1 (ih (acc ||| (1 <<< x)))
    have hsplit : p.take k = p.take j ++ (p.drop j).take (k - j) := by
      have h1 : k = j + (k - j) := by omega
      rw [h1]; exact List.take_add (l := p) (i := j) (j := k - j) |>.trans (by simp)
    unfold prefMask; rw [hsplit, List.foldl_append]; exact htake _ _
  have hcnt3 : ∀ x, 1 ≤ x ∧ x ≤ 7 → (perms3.filter (fun p => prefMask p (popCount7 x) == x)).length * comb3 (popCount7 x) = 6 := by
    intro x ⟨h1, h2⟩
    have hc : (List.range' 1 7).all (fun t =>
      decide ((perms3.filter (fun p => prefMask p (popCount7 t) == t)).length * comb3 (popCount7 t) = 6)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
  have hsum_single : ∀ (off : Nat) (A : List Nat),
      (∀ x ∈ A, 1 ≤ f x ∧ f x ≤ 7) → (∀ x ∈ A, w7 x = w7k14 (off + popCount7 (f x))) →
      6 * sumW7 A = (perms3.map (fun p =>
        (A.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
                         then w7k14 (off + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum)).sum := by
    intro off A hb hw
    have hswap : ∀ (qs : List (List Nat)) (xs : List Nat) (g : Nat → List Nat → Nat),
        (qs.map (fun p => (xs.map (fun x => g x p)).sum)).sum =
        (xs.map (fun x => (qs.map (fun p => g x p)).sum)).sum := by
      intro qs xs g; induction xs with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        induction qs with | nil => simp | cons _ _ ih => simp [ih]
      | cons x rs ih =>
        have hadd : ∀ (ts : List (List Nat)),
            (ts.map (fun p => g x p + (rs.map (fun y => g y p)).sum)).sum =
            (ts.map (fun p => g x p)).sum + (ts.map (fun p => (rs.map (fun y => g y p)).sum)).sum := by
          intro ts; induction ts with | nil => simp | cons _ _ iht => simp [iht]; omega
        simp only [List.map_cons, List.sum_cons, hadd, ih]
    rw [hswap perms3 A]
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ A) →
        6 * sumW7 xs = (xs.map (fun x => (perms3.map (fun p =>
          if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
          then w7k14 (off + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum)).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rs ih =>
        intro hs; have hx := hs x List.mem_cons_self
        have hsum_ind : ∀ (qs : List (List Nat)) (pred : List Nat → Bool) (c : Nat),
            (qs.map (fun p => if pred p then c else 0)).sum = (qs.filter pred).length * c := by
          intro qs pred c; induction qs with | nil => simp | cons q qr ihq => cases hp : pred q <;> simp [hp, ihq, Nat.succ_mul] <;> omega
        have hnd_f : ∀ (qs : List (List Nat)) (pred : List Nat → Bool),
            (qs.filter (fun p => (qs.filter pred).contains p)).length = (qs.filter pred).length := by
          intro qs pred; have : qs.filter (fun p => (qs.filter pred).contains p) = qs.filter pred := by
            apply List.filter_congr; intro p hp; apply Bool.eq_iff_iff.mpr; simp [hp]
          rw [this]
        have hin : (perms3.map (fun p =>
            if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
            then w7k14 (off + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum = 6 * w7 x := by
          rw [hsum_ind, hnd_f, hw x hx, ← Nat.mul_assoc, Nat.mul_comm (perms3.filter _).length, Nat.mul_assoc, hcnt3 (f x) (hb x hx), Nat.mul_comm]
        simp only [sumW7, List.map_cons, List.sum_cons, Nat.mul_add, hin, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
    exact haux A (fun x hx => hx)
  have hsub_iz : ∀ z y, (z &&& 15) = 0 → isSub (f z) (f y) = true → isSub z y = true := fun z y hd hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 4
    · have := congrArg (fun w => w.testBit k) hd
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      have h15 : (15 : Nat).testBit k = true := by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk' with rfl|rfl|rfl|rfl <;> rfl
      have hzf : z.testBit k = false := by simpa [h15] using this
      rw [hzf]; simp
    · have := congrArg (fun w => w.testBit (k - 4)) ((isSub_iff_and _ _).mp hf)
      rw [Nat.testBit_and] at this
      simpa [f, Nat.testBit_shiftRight, show 4 + (k - 4) = k from by omega] using this
  have hsub_mask : ∀ y1 y2, isSub 1 y1 = true → isSub 1 y2 = true →
      isSub (y1 &&& 14) (y2 &&& 14) = true → isSub (f y1) (f y2) = true → isSub y1 y2 = true := fun y1 y2 h1 h2 hm hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases k with
    | zero =>
      have hb : ∀ z, isSub 1 z = true → z.testBit 0 = true := fun z hz => by
        have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 1 z).mp hz)
        rw [Nat.testBit_and] at this; simpa using this
      rw [hb y1 h1, hb y2 h2]; rfl
    | succ j =>
      by_cases hj : j < 3
      · have h14t : (14 : Nat).testBit (j + 1) = true := by
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj' with rfl|rfl|rfl <;> rfl
        have := congrArg (fun w => w.testBit (j + 1)) ((isSub_iff_and _ _).mp hm)
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, h14t] at this; simpa using this
      · have := congrArg (fun w => w.testBit (j - 3)) ((isSub_iff_and _ _).mp hf)
        rw [Nat.testBit_and] at this
        simpa [f, Nat.testBit_shiftRight, show 4 + (j - 3) = j + 1 from by omega] using this
  have hpc_mask : ∀ m ∈ ([0,2,4,8,6,10,12,14] : List Nat), ∀ y, 1 ≤ y ∧ y ≤ 126 → isSub 1 y = true → (y &&& 14) = m →
      w7 y = w7k14 (1 + popCount7 m + popCount7 (f y)) := fun m hm y ⟨h1, h2⟩ hs1 hym => by
    have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 14 == m)) || (w7 t == w7k14 (1 + popCount7 m + popCount7 (t >>> 4)))) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
    exact hr.resolve_left (by simp [hs1, hym])
  let gI : List Nat → Nat := fun p => (I.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
      then w7k14 (0 + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum
  let gT : Nat → List Nat → Nat := fun m p => ((stratum m).map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
      then w7k14 (1 + popCount7 m + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum
  have hsumI : 6 * sumW7 I = (perms3.map gI).sum := hsum_single 0 I hI_pos (fun z hz => by
    have ⟨h1, h2, hd⟩ := hbI z hz
    have hc : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || (w7 t == w7k14 (0 + popCount7 (t >>> 4)))) = true := by decide
    have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
    exact hr.resolve_left (by simp [hd]))
  have hsumT : ∀ m ∈ ([0,2,4,8,6,10,12,14] : List Nat), 6 * sumW7 (stratum m) = (perms3.map (gT m)).sum := fun m hm =>
    hsum_single (1 + popCount7 m) (stratum m) (fun y hy => hT_pos y (List.mem_filter.mp hy).1)
      (fun y hy => by have ⟨hyT, hym⟩ := List.mem_filter.mp hy; exact hpc_mask m hm y ⟨(hbT y hyT).1, (hbT y hyT).2.1⟩ (hbT y hyT).2.2.1 (eq_of_beq hym))
  -- Exact per-chain bound over all 6 permutations: max = 75!
  have hper : ∀ p ∈ perms3, gI p + gT 0 p + gT 2 p + gT 4 p + gT 8 p + gT 6 p + gT 10 p + gT 12 p + gT 14 p ≤ 75 := by
    intro p _
    have hhit_eq : ∀ x, (perms3.filter (fun q => prefMask q (popCount7 x) == x)).contains p = true →
        prefMask p (popCount7 x) = x := fun x h => eq_of_beq (List.mem_filter.mp (List.contains_iff_mem.mp h)).2
    have hfirst : ∀ (off : Nat) (A : List Nat) (hnd : A.Nodup)
        (huniq : ∀ a ∈ A, ∀ b ∈ A, (perms3.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
          (perms3.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b),
        ∃ k, (k = 0 ∧ (A.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
          then w7k14 (off + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum = 0) ∨
          (∃ x ∈ A, k = popCount7 (f x) ∧
            (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p = true ∧
            (A.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
              then w7k14 (off + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum = w7k14 (off + k) * comb3 k) := by
      intro off A hnd huniq
      let pred : Nat → Bool := fun x => (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
      cases hfind : A.find? pred with
      | none =>
        refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
        have haux : ∀ xs : List Nat, (∀ x ∈ xs, pred x = false) →
            (xs.map (fun x => if pred x then w7k14 (off + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum = 0 := by
          intro xs; induction xs with | nil => intro _; simp | cons x rs ih => intro hf; simp [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
        exact haux A (fun x hx => by cases hp : pred x; rfl; exact absurd hp (List.find?_eq_none.mp hfind x hx))
      | some x0 =>
        have hx0 : x0 ∈ A := List.mem_of_find?_eq_some hfind
        have hp0 : pred x0 = true := List.find?_some hfind
        refine ⟨popCount7 (f x0), Or.inr ⟨x0, hx0, rfl, hp0, ?_⟩⟩
        have haux : ∀ xs : List Nat, xs.Nodup → (∀ y ∈ xs, y ∈ A) →
            (xs.map (fun y => if pred y then w7k14 (off + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum =
            if x0 ∈ xs then w7k14 (off + popCount7 (f x0)) * comb3 (popCount7 (f x0)) else 0 := by
          intro xs; induction xs with
          | nil => intro _ _; simp
          | cons y rs ih =>
            intro hxn hs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
            have hy := hs y List.mem_cons_self; have hr := ih hrn (fun z hz => hs z (List.mem_cons_of_mem y hz))
            by_cases he : y = x0
            · subst he; simp only [List.map_cons, List.sum_cons, hp0, ite_true, hr, hnot, ite_false, List.mem_cons_self, Nat.add_zero]
            · have hpf : pred y = false := by cases hpy : pred y; rfl; exfalso; exact he (huniq y hy x0 hx0 hpy hp0)
              simp only [List.map_cons, List.sum_cons, hpf, Bool.false_eq_true, ite_false, Nat.zero_add, hr, List.mem_cons, Ne.symm he, false_or]
        have := haux A hnd (fun y hy => hy)
        rw [ite_eq_left hx0] at this; exact this
    have huniq_I : ∀ a ∈ I, ∀ b ∈ I, (perms3.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b := fun a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso; have := hTI_ac a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) he
      have e1 := hhit_eq (f a) h1; have e2 := hhit_eq (f b) h2
      by_cases hle : popCount7 (f a) ≤ popCount7 (f b)
      · simp [isComp, hsub_iz a b (hbI a ha).2.2 (by rw [← e1, ← e2]; exact hpm_sub p hle)] at this
      · simp [isComp, hsub_iz b a (hbI b hb).2.2 (by rw [← e1, ← e2]; exact hpm_sub p (by omega))] at this
    have huniq_T : ∀ m, ∀ a ∈ stratum m, ∀ b ∈ stratum m,
        (perms3.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b := fun m a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso; have ⟨haT, ham⟩ := List.mem_filter.mp ha; have ⟨hbT', hbm⟩ := List.mem_filter.mp hb
      have := hTI_ac a (List.mem_append_left _ haT) b (List.mem_append_left _ hbT') he
      have e1 := hhit_eq (f a) h1; have e2 := hhit_eq (f b) h2
      have hmeq : (a &&& 14) = (b &&& 14) := (eq_of_beq ham).trans (eq_of_beq hbm).symm
      by_cases hle : popCount7 (f a) ≤ popCount7 (f b)
      · simp [isComp, hsub_mask a b (hbT a haT).2.2.1 (hbT b hbT').2.2.1 (by rw [hmeq]; exact isSub_refl _) (by rw [← e1, ← e2]; exact hpm_sub p hle)] at this
      · simp [isComp, hsub_mask b a (hbT b hbT').2.2.1 (hbT a haT).2.2.1 (by rw [hmeq]; exact isSub_refl _) (by rw [← e1, ← e2]; exact hpm_sub p (by omega))] at this
    obtain ⟨jI, hjI⟩ := hfirst 0 I hndI huniq_I
    obtain ⟨j0, hj0⟩ := hfirst (1 + popCount7 0) (stratum 0) (hndT.filter _) (huniq_T 0)
    obtain ⟨j2, hj2⟩ := hfirst (1 + popCount7 2) (stratum 2) (hndT.filter _) (huniq_T 2)
    obtain ⟨j4, hj4⟩ := hfirst (1 + popCount7 4) (stratum 4) (hndT.filter _) (huniq_T 4)
    obtain ⟨j8, hj8⟩ := hfirst (1 + popCount7 8) (stratum 8) (hndT.filter _) (huniq_T 8)
    obtain ⟨j6, hj6⟩ := hfirst (1 + popCount7 6) (stratum 6) (hndT.filter _) (huniq_T 6)
    obtain ⟨j10, hj10⟩ := hfirst (1 + popCount7 10) (stratum 10) (hndT.filter _) (huniq_T 10)
    obtain ⟨j12, hj12⟩ := hfirst (1 + popCount7 12) (stratum 12) (hndT.filter _) (huniq_T 12)
    obtain ⟨j14, hj14⟩ := hfirst (1 + popCount7 14) (stratum 14) (hndT.filter _) (huniq_T 14)
    -- Bound the 4 level-sum terms by max value:
    have hpc_range : ∀ x, 1 ≤ x ∧ x ≤ 7 → 1 ≤ popCount7 x ∧ popCount7 x ≤ 3 := fun x ⟨h1, h2⟩ => by
      have hc : (List.range' 1 7).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 3)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
    have hlt_IT : ∀ z ∈ I, ∀ y ∈ T,
        (perms3.filter (fun q => prefMask q (popCount7 (f z)) == f z)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true →
        popCount7 (f y) < popCount7 (f z) := fun z hz y hy h1 h2 => by
      by_cases hlt : popCount7 (f y) < popCount7 (f z); exact hlt
      exfalso; have e1 := hhit_eq (f z) h1; have e2 := hhit_eq (f y) h2
      have hne : z ≠ y := fun e => by
        have h1' := (hbI z hz).2.2; have h2' := (hbT y hy).2.2.1; subst e
        have := congrArg (fun w => w.testBit 0) h1'
        have h0t : z.testBit 0 = true := by
          have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 1 z).mp h2')
          rw [Nat.testBit_and] at this; simpa using this
        rw [Nat.testBit_and, h0t] at this; cases this
      have := hTI_ac z (List.mem_append_right _ hz) y (List.mem_append_left _ hy) hne
      simp [isComp, hsub_iz z y (hbI z hz).2.2 (by rw [← e1, ← e2]; exact hpm_sub p (by omega))] at this
    have hlt_TT : ∀ y1 ∈ T, ∀ y2 ∈ T, isSub (y1 &&& 14) (y2 &&& 14) = true → (y1 &&& 14) ≠ (y2 &&& 14) →
        (perms3.filter (fun q => prefMask q (popCount7 (f y1)) == f y1)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f y2)) == f y2)).contains p = true →
        popCount7 (f y2) < popCount7 (f y1) := fun y1 hy1 y2 hy2 hm hne_m h1 h2 => by
      by_cases hlt : popCount7 (f y2) < popCount7 (f y1); exact hlt
      exfalso; have e1 := hhit_eq (f y1) h1; have e2 := hhit_eq (f y2) h2
      have := hTI_ac y1 (List.mem_append_left _ hy1) y2 (List.mem_append_left _ hy2) (fun e => hne_m (e ▸ rfl))
      simp [isComp, hsub_mask y1 y2 (hbT y1 hy1).2.2.1 (hbT y2 hy2).2.2.1 hm (by rw [← e1, ← e2]; exact hpm_sub p (by omega))] at this
    -- Because 125, 123, 119 not in T, strata 6, 10, 12 all have j <= 2 (NO cosingleton k=3!)
    have hno_k3 : ∀ m ∈ ([6, 10, 12] : List Nat), ∀ y ∈ stratum m, popCount7 (f y) ≤ 2 := fun m hm y hy => by
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := (hpc_range (f y) (hT_pos y hyT)).2
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h3 : popCount7 (f y) = 3
      · exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl|rfl|rfl
        · have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 14 == 6) && (popCount7 (t >>> 4) == 3)) || t == 119) = true := by decide
          have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr'
          have h119 : y = 119 := hr'.resolve_left (by simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 4) = 3 from h3])
          exact hno_cos.2.2 (h119 ▸ hyT)
        · have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 14 == 10) && (popCount7 (t >>> 4) == 3)) || t == 123) = true := by decide
          have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr'
          have h123 : y = 123 := hr'.resolve_left (by simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 4) = 3 from h3])
          exact hno_cos.2.1 (h123 ▸ hyT)
        · have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 14 == 12) && (popCount7 (t >>> 4) == 3)) || t == 125) = true := by decide
          have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr'
          have h125 : y = 125 := hr'.resolve_left (by simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 4) = 3 from h3])
          exact hno_cos.1 (h125 ▸ hyT)
      · omega
    have hj14_le : j14 ≤ 2 := by
      rcases hj14 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := (hpc_range (f y) (hT_pos y hyT)).2
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h3 : popCount7 (f y) = 3
      · exfalso
        have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 14 == 14) && (popCount7 (t >>> 4) == 3))) = true := by decide
        have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
        simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 4) = 3 from h3] at hr'
      · omega
    -- Rewrite each gI / gT term as a simple function of its j-index
    let aI : Nat := if jI = 0 then 4 else jI
    let m1 : Nat := max (max j2 j4) j8
    let m2 : Nat := max (max j6 j10) j12
    -- Note: exact bound using max-level dominates! Wait: even tighter, just check all tuples where m1 = j2,j4,j8 and m2 = j6,j10,j12:
    -- Since gT m1 <= w7k14(2+k)*comb3(k) is NOT monotone in k for k=1..3 (k=1: 9, k=2: 9, k=3: 15),
    -- use the EXACT 3-level sum (just a 4-line check over `List.range 4` for the max of 3 terms at each of {2,4,8} and {6,10,12})!
    have hvalI : gI p = if aI ≤ 3 then w7k14 aI * comb3 aI else 0 := by
      rcases hjI with ⟨rfl, h⟩ | ⟨z, hz, rfl, _, h⟩
      · change _ = _; exact h
      · have hr := hpc_range (f z) (hI_pos z hz); have hne0 : popCount7 (f z) ≠ 0 := by omega
        change (I.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
          then w7k14 (0 + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum = _
        rw [h]; simp [aI, hne0, hr.2]
    have hvalT : ∀ m, (stratum m).Nodup → ∀ j, (j = 0 ∧ gT m p = 0 ∨ ∃ y ∈ stratum m, j = popCount7 (f y) ∧
        (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧
        gT m p = w7k14 (1 + popCount7 m + j) * comb3 j) →
        gT m p = if 0 < j then w7k14 (1 + popCount7 m + j) * comb3 j else 0 := by
      intro m _ j hj; rcases hj with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩; exact h
      have hr := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).1
      rw [h]; exact (ite_eq_left (by omega : 0 < popCount7 (f y))).symm
    have hv0 := hvalT 0 (hndT.filter _) j0 hj0
    have hv2 := hvalT 2 (hndT.filter _) j2 hj2
    have hv4 := hvalT 4 (hndT.filter _) j4 hj4
    have hv8 := hvalT 8 (hndT.filter _) j8 hj8
    have hv6 := hvalT 6 (hndT.filter _) j6 hj6
    have hv10 := hvalT 10 (hndT.filter _) j10 hj10
    have hv12 := hvalT 12 (hndT.filter _) j12 hj12
    have hv14 := hvalT 14 (hndT.filter _) j14 hj14
    have hlevel1_max : (List.range' 1 4).all (fun a0 =>
      (List.range 4).all (fun b0 =>
        (List.range 4).all (fun c2 =>
          (List.range 4).all (fun c4 =>
            (List.range 4).all (fun c8 =>
              (List.range 3).all (fun d6 =>
                (List.range 3).all (fun d10 =>
                  (List.range 3).all (fun d12 =>
                    (List.range 3).all (fun e14 =>
                      let ok1 := (b0 == 0 || b0 < a0) &&
                        (c2 == 0 || (c2 < a0 && (b0 == 0 || c2 < b0))) &&
                        (c4 == 0 || (c4 < a0 && (b0 == 0 || c4 < b0))) &&
                        (c8 == 0 || (c8 < a0 && (b0 == 0 || c8 < b0)))
                      let ok2 :=
                        (d6 == 0 || (d6 < a0 && (b0 == 0 || d6 < b0) && (c2 == 0 || d6 < c2) && (c4 == 0 || d6 < c4))) &&
                        (d10 == 0 || (d10 < a0 && (b0 == 0 || d10 < b0) && (c2 == 0 || d10 < c2) && (c8 == 0 || d10 < c8))) &&
                        (d12 == 0 || (d12 < a0 && (b0 == 0 || d12 < b0) && (c4 == 0 || d12 < c4) && (c8 == 0 || d12 < c8)))
                      let ok3 := e14 == 0 || (e14 < a0 && (b0 == 0 || e14 < b0) &&
                        (c2 == 0 || e14 < c2) && (c4 == 0 || e14 < c4) && (c8 == 0 || e14 < c8) &&
                        (d6 == 0 || e14 < d6) && (d10 == 0 || e14 < d10) && (d12 == 0 || e14 < d12))
                      !(ok1 && ok2 && ok3) || decide (
                        (if a0 ≤ 3 then w7k14 a0 * comb3 a0 else 0) +
                        (if 0 < b0 then w7k14 (1 + b0) * comb3 b0 else 0) +
                        (if 0 < c2 then w7k14 (2 + c2) * comb3 c2 else 0) +
                        (if 0 < c4 then w7k14 (2 + c4) * comb3 c4 else 0) +
                        (if 0 < c8 then w7k14 (2 + c8) * comb3 c8 else 0) +
                        (if 0 < d6 then w7k14 (3 + d6) * comb3 d6 else 0) +
                        (if 0 < d10 then w7k14 (3 + d10) * comb3 d10 else 0) +
                        (if 0 < d12 then w7k14 (3 + d12) * comb3 d12 else 0) +
                        (if 0 < e14 then w7k14 (4 + e14) * comb3 e14 else 0) ≤ 75)))))))))) = true := by decide
    have hlt_ok_IT : ∀ (m : Nat) (j : Nat), (j = 0 ∧ gT m p = 0 ∨ ∃ y ∈ stratum m, j = popCount7 (f y) ∧
        (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧
        gT m p = w7k14 (1 + popCount7 m + j) * comb3 j) → j = 0 ∨ j < aI := by
      intro m j hj; rcases hj with ⟨rfl, _⟩ | ⟨y, hy, rfl, hpY, _⟩; exact Or.inl rfl
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩
      · right; have := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).2; simp [aI]; omega
      · right; have hne0 : popCount7 (f z) ≠ 0 := by have := (hpc_range (f z) (hI_pos z hz)).1; omega
        simp [aI, hne0]; exact hlt_IT z hz y (List.mem_filter.mp hy).1 hpI hpY
    have hlt_ok_TT : ∀ (m1 m2 : Nat), isSub m1 m2 = true → m1 ≠ m2 → ∀ (j1 j2 : Nat),
        (j1 = 0 ∧ gT m1 p = 0 ∨ ∃ y ∈ stratum m1, j1 = popCount7 (f y) ∧ (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧ gT m1 p = w7k14 (1 + popCount7 m1 + j1) * comb3 j1) →
        (j2 = 0 ∧ gT m2 p = 0 ∨ ∃ y ∈ stratum m2, j2 = popCount7 (f y) ∧ (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧ gT m2 p = w7k14 (1 + popCount7 m2 + j2) * comb3 j2) →
        j2 = 0 ∨ j1 = 0 ∨ j2 < j1 := by
      intro m1 m2 hsm hne j1 j2 hj1 hj2
      rcases hj2 with ⟨rfl, _⟩ | ⟨y2, hy2, rfl, hp2, _⟩; exact Or.inl rfl
      rcases hj1 with ⟨rfl, _⟩ | ⟨y1, hy1, rfl, hp1, _⟩; exact Or.inr (Or.inl rfl)
      have ⟨hy1T, hy1m⟩ := List.mem_filter.mp hy1; have ⟨hy2T, hy2m⟩ := List.mem_filter.mp hy2
      exact Or.inr (Or.inr (hlt_TT y1 hy1T y2 hy2T (by rw [eq_of_beq hy1m, eq_of_beq hy2m]; exact hsm) (by rw [eq_of_beq hy1m, eq_of_beq hy2m]; exact hne) hp1 hp2))
    rw [hvalI, hv0, hv2, hv4, hv8, hv6, hv10, hv12, hv14]
    have haI_b : 1 ≤ aI ∧ aI ≤ 4 := by
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, _, _⟩; simp [aI]
      have hr := hpc_range (f z) (hI_pos z hz); have hne0 : popCount7 (f z) ≠ 0 := by omega
      simp [aI, hne0]; omega
    have hj_le3 : ∀ m j, (j = 0 ∧ gT m p = 0 ∨ ∃ y ∈ stratum m, j = popCount7 (f y) ∧ (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧ gT m p = w7k14 (1 + popCount7 m + j) * comb3 j) → j ≤ 3 := by
      intro m j hj; rcases hj with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      exact (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).2
    have hj_le2 : ∀ m ∈ ([6, 10, 12] : List Nat), ∀ j, (j = 0 ∧ gT m p = 0 ∨ ∃ y ∈ stratum m, j = popCount7 (f y) ∧ (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p = true ∧ gT m p = w7k14 (1 + popCount7 m + j) * comb3 j) → j ≤ 2 := by
      intro m hm j hj; rcases hj with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      exact hno_k3 m hm y hy
    have r1 := List.all_eq_true.mp hlevel1_max aI (List.mem_range'.mpr ⟨aI - 1, by omega, by omega⟩)
    have r2 := List.all_eq_true.mp r1 j0 (List.mem_range.mpr (by have := hj_le3 0 j0 hj0; omega))
    have r3 := List.all_eq_true.mp r2 j2 (List.mem_range.mpr (by have := hj_le3 2 j2 hj2; omega))
    have r4 := List.all_eq_true.mp r3 j4 (List.mem_range.mpr (by have := hj_le3 4 j4 hj4; omega))
    have r5 := List.all_eq_true.mp r4 j8 (List.mem_range.mpr (by have := hj_le3 8 j8 hj8; omega))
    have r6 := List.all_eq_true.mp r5 j6 (List.mem_range.mpr (by have := hj_le2 6 (by decide) j6 hj6; omega))
    have r7 := List.all_eq_true.mp r6 j10 (List.mem_range.mpr (by have := hj_le2 10 (by decide) j10 hj10; omega))
    have r8 := List.all_eq_true.mp r7 j12 (List.mem_range.mpr (by have := hj_le2 12 (by decide) j12 hj12; omega))
    have r9 := List.all_eq_true.mp r8 j14 (List.mem_range.mpr (by omega))
    have hp0_eq : popCount7 0 = 0 := by decide
    have hp2_eq : popCount7 2 = 1 := by decide
    have hp4_eq : popCount7 4 = 1 := by decide
    have hp8_eq : popCount7 8 = 1 := by decide
    have hp6_eq : popCount7 6 = 2 := by decide
    have hp10_eq : popCount7 10 = 2 := by decide
    have hp12_eq : popCount7 12 = 2 := by decide
    have hp14_eq : popCount7 14 = 3 := by decide
    have hb_imp : ∀ x y : Nat, (x = 0 ∨ x < y) → (x == 0 || decide (x < y)) = true := fun x y h => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h
    have hb_imp2 : ∀ x y z : Nat, (x = 0 ∨ z = 0 ∨ x < z) → (x == 0 || (z == 0 || decide (x < z))) = true := fun x y z h => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h
    have hok1 : ((j0 == 0 || decide (j0 < aI)) &&
      (j2 == 0 || (decide (j2 < aI) && (j0 == 0 || decide (j2 < j0)))) &&
      (j4 == 0 || (decide (j4 < aI) && (j0 == 0 || decide (j4 < j0)))) &&
      (j8 == 0 || (decide (j8 < aI) && (j0 == 0 || decide (j8 < j0))))) = true := by
      simp only [Bool.and_eq_true]
      have h0I := hlt_ok_IT 0 j0 hj0; have h2I := hlt_ok_IT 2 j2 hj2
      have h4I := hlt_ok_IT 4 j4 hj4; have h8I := hlt_ok_IT 8 j8 hj8
      have h20 := hlt_ok_TT 0 2 (by decide) (by decide) j0 j2 hj0 hj2
      have h40 := hlt_ok_TT 0 4 (by decide) (by decide) j0 j4 hj0 hj4
      have h80 := hlt_ok_TT 0 8 (by decide) (by decide) j0 j8 hj0 hj8
      refine ⟨⟨⟨hb_imp _ _ h0I, ?_⟩, ?_⟩, ?_⟩
      · rcases h2I with e|l; simp [e]; rcases h20 with e|o; simp [e]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨l, o⟩
      · rcases h4I with e|l; simp [e]; rcases h40 with e|o; simp [e]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨l, o⟩
      · rcases h8I with e|l; simp [e]; rcases h80 with e|o; simp [e]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨l, o⟩
    have hok2 : ((j6 == 0 || (decide (j6 < aI) && (j0 == 0 || decide (j6 < j0)) && (j2 == 0 || decide (j6 < j2)) && (j4 == 0 || decide (j6 < j4)))) &&
      (j10 == 0 || (decide (j10 < aI) && (j0 == 0 || decide (j10 < j0)) && (j2 == 0 || decide (j10 < j2)) && (j8 == 0 || decide (j10 < j8)))) &&
      (j12 == 0 || (decide (j12 < aI) && (j0 == 0 || decide (j12 < j0)) && (j4 == 0 || decide (j12 < j4)) && (j8 == 0 || decide (j12 < j8))))) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hlt_ok_IT 6 j6 hj6 with e|l; simp [e]
        rcases hlt_ok_TT 0 6 (by decide) (by decide) j0 j6 hj0 hj6 with e|o0; simp [e]
        rcases hlt_ok_TT 2 6 (by decide) (by decide) j2 j6 hj2 hj6 with e|o2; simp [e]
        rcases hlt_ok_TT 4 6 (by decide) (by decide) j4 j6 hj4 hj6 with e|o4; simp [e]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨⟨⟨l, o0⟩, o2⟩, o4⟩
      · rcases hlt_ok_IT 10 j10 hj10 with e|l; simp [e]
        rcases hlt_ok_TT 0 10 (by decide) (by decide) j0 j10 hj0 hj10 with e|o0; simp [e]
        rcases hlt_ok_TT 2 10 (by decide) (by decide) j2 j10 hj2 hj10 with e|o2; simp [e]
        rcases hlt_ok_TT 8 10 (by decide) (by decide) j8 j10 hj8 hj10 with e|o8; simp [e]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨⟨⟨l, o0⟩, o2⟩, o8⟩
      · rcases hlt_ok_IT 12 j12 hj12 with e|l; simp [e]
        rcases hlt_ok_TT 0 12 (by decide) (by decide) j0 j12 hj0 hj12 with e|o0; simp [e]
        rcases hlt_ok_TT 4 12 (by decide) (by decide) j4 j12 hj4 hj12 with e|o4; simp [e]
        rcases hlt_ok_TT 8 12 (by decide) (by decide) j8 j12 hj8 hj12 with e|o8; simp [e]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr ⟨⟨⟨l, o0⟩, o4⟩, o8⟩
    have hok3 : (j14 == 0 || (decide (j14 < aI) && (j0 == 0 || decide (j14 < j0)) &&
      (j2 == 0 || decide (j14 < j2)) && (j4 == 0 || decide (j14 < j4)) && (j8 == 0 || decide (j14 < j8)) &&
      (j6 == 0 || decide (j14 < j6)) && (j10 == 0 || decide (j14 < j10)) && (j12 == 0 || decide (j14 < j12)))) = true := by
      rcases hlt_ok_IT 14 j14 hj14 with e|l; simp [e]
      rcases hlt_ok_TT 0 14 (by decide) (by decide) j0 j14 hj0 hj14 with e|o0; simp [e]
      rcases hlt_ok_TT 2 14 (by decide) (by decide) j2 j14 hj2 hj14 with e|o2; simp [e]
      rcases hlt_ok_TT 4 14 (by decide) (by decide) j4 j14 hj4 hj14 with e|o4; simp [e]
      rcases hlt_ok_TT 8 14 (by decide) (by decide) j8 j14 hj8 hj14 with e|o8; simp [e]
      rcases hlt_ok_TT 6 14 (by decide) (by decide) j6 j14 hj6 hj14 with e|o6; simp [e]
      rcases hlt_ok_TT 10 14 (by decide) (by decide) j10 j14 hj10 hj14 with e|o10; simp [e]
      rcases hlt_ok_TT 12 14 (by decide) (by decide) j12 j14 hj12 hj14 with e|o12; simp [e]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact Or.inr ⟨⟨⟨⟨⟨⟨⟨l, o0⟩, o2⟩, o4⟩, o8⟩, o6⟩, o10⟩, o12⟩
    simp only [hp0_eq, hp2_eq, hp4_eq, hp8_eq, hp6_eq, hp10_eq, hp12_eq, hp14_eq]
    simp only [hok1, hok2, hok3, Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r9
    exact r9
  have hsum_add9 : ∀ (qs : List (List Nat)) (f1 f2 f3 f4 f5 f6 f7 f8 f9 : List Nat → Nat),
      (qs.map f1).sum + (qs.map f2).sum + (qs.map f3).sum + (qs.map f4).sum + (qs.map f5).sum +
      (qs.map f6).sum + (qs.map f7).sum + (qs.map f8).sum + (qs.map f9).sum =
      (qs.map (fun p => f1 p + f2 p + f3 p + f4 p + f5 p + f6 p + f7 p + f8 p + f9 p)).sum := by
    intro qs f1 f2 f3 f4 f5 f6 f7 f8 f9; induction qs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  have hsum_le : ∀ (qs : List (List Nat)) (g : List Nat → Nat) (c : Nat),
      (∀ p ∈ qs, g p ≤ c) → (qs.map g).sum ≤ qs.length * c := by
    intro qs g c h; induction qs with
    | nil => simp
    | cons q qr ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h q List.mem_cons_self; have := ih (fun r hr => h r (List.mem_cons_of_mem q hr)); omega
  have hcomb : 6 * (sumW7 I + sumW7 T) ≤ 6 * 75 := by
    rw [hT_sp]
    calc 6 * (sumW7 I + (sumW7 (stratum 0) + sumW7 (stratum 2) + sumW7 (stratum 4) + sumW7 (stratum 8) +
              sumW7 (stratum 6) + sumW7 (stratum 10) + sumW7 (stratum 12) + sumW7 (stratum 14)))
        = 6 * sumW7 I + 6 * sumW7 (stratum 0) + 6 * sumW7 (stratum 2) + 6 * sumW7 (stratum 4) + 6 * sumW7 (stratum 8) +
          6 * sumW7 (stratum 6) + 6 * sumW7 (stratum 10) + 6 * sumW7 (stratum 12) + 6 * sumW7 (stratum 14) := by omega
      _ = _ := by
          rw [hsumI, hsumT 0 (by decide), hsumT 2 (by decide), hsumT 4 (by decide), hsumT 8 (by decide),
              hsumT 6 (by decide), hsumT 10 (by decide), hsumT 12 (by decide), hsumT 14 (by decide), hsum_add9]
      _ ≤ perms3.length * 75 := hsum_le perms3 _ 75 hper
      _ = 6 * 75 := by decide
  omega

-- ============================================================
-- 2. Complete (1, 4) with 1 in N and 15 not in T: sumW7 F <= 157!
-- ============================================================

private theorem list_nodup_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ u ∈ xs, ∀ v ∈ xs, f u = f v → u = v) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rs ih =>
    have ⟨hnot, hrn⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hrn (fun u hu v hv he => hinj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) he)⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact hnot ((hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self he) ▸ hy)

theorem ab_1_4_no_B0_le_157 (F N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup) (hndTI : (T ++ I).Nodup)
    (hfb : isFishburnProp F)
    (hNF : ∀ x ∈ N, x ∈ F) (hMF : ∀ m ∈ M, m ∈ F) (hTF : ∀ y ∈ T, y ∈ F)
    (hA1N : 1 ∈ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 15 = true)
    (hbM : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt 1 m = true ∧ isLt m 15 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isSub y 15 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub z 15 = false ∧ isSub 1 z = false)
    (hacN : isAntichainProp N) (hacTI : isAntichainProp (T ++ I))
    (hNI_ac : isAntichainProp (N ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hM18 := maxM_1_4_le_18 M hndM hbM (fun a ha c hc => by
    rcases hfb a (hMF a ha) c (hMF c hc) with h | h
    · left; intro b hb hab; exact h b (hMF b hb) hab
    · right; intro d hd hcd; exact h d (hMF d hd) hcd)
  have hTI105 := lym_antichain7 (T ++ I) hndTI
    (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩)) hacTI
  rw [sumW7_append] at hTI105
  -- Helper: any element of N is in {1, 2, 4, 8, 6, 10, 12, 14}
  have hN_b : ∀ x ∈ N, x ∈ ([1, 2, 4, 8, 6, 10, 12, 14] : List Nat) := fun x hx => by
    have ⟨h1, _, hlt⟩ := hbN x hx
    have hlt15 : x < 15 := by
      have := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hlt).2
      have := Nat.and_le_right (n := x) (m := 15)
      have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
    by_cases he : x = 1; subst he; decide
    have hnc := hacN 1 hA1N x hx (Ne.symm he)
    have hc : (List.range' 1 14).all (fun t => isComp 1 t || ([2,4,8,6,10,12,14] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
    exact List.mem_cons_of_mem 1 (hr.resolve_left (by simp [hnc]))
  -- Helper: element of M is in [3, 5, 9, 7, 11, 13]
  have hM_b : ∀ m ∈ M, m ∈ ([3, 5, 9, 7, 11, 13] : List Nat) := fun m hm => by
    have ⟨_, _, hl, hr⟩ := hbM m hm
    have hlt15 : m < 15 := by
      have := (isSub_iff_and m 15).mp (Bool.and_eq_true _ _ |>.mp hr).2
      have := Nat.and_le_right (n := m) (m := 15)
      have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1; omega
    have hc : (List.range' 1 14).all (fun t => !(isLt 1 t && isLt t 15) || ([3,5,9,7,11,13] : List Nat).contains t) = true := by decide
    have hr' := List.all_eq_true.mp hc m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr'
    exact hr'.resolve_left (by simp [hl, hr])
  have hI_bit0 : ∀ z ∈ I, z.testBit 0 = false := fun z hz => by
    have hns := (hbI z hz).2.2.2
    cases ht : z.testBit 0; rfl
    exfalso; have hs : isSub 1 z = true := by
      rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j; cases j
      · rw [Nat.testBit_and, ht]; rfl
      · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
    rw [hs] at hns; cases hns
  have hI_bit_of_N : ∀ z ∈ I, ∀ k, k < 7 → (1 <<< k) ∈ N → z.testBit k = false := fun z hz k _ hmem => by
    have hnc := hNI_ac (1 <<< k) (List.mem_append_left _ hmem) z (List.mem_append_right _ hz) (hdisjNI _ hmem z hz)
    have hns := (Bool.or_eq_false_iff.mp hnc).1
    cases ht : z.testBit k; rfl
    exfalso; have hs : isSub (1 <<< k) z = true := by
      rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
      by_cases hj : j = k; subst hj; simp [ht]; simp [hj]
    rw [hs] at hns; cases hns
  -- Subcase 1: all three of {2, 4, 8} are in N -> N=[1,2,4,8] (w=60), M<=8, I+T<=75 or T<=60!
  by_cases h2 : 2 ∈ N
  · by_cases h4 : 4 ∈ N
    · by_cases h8 : 8 ∈ N
      · have hN60 : sumW7 N ≤ 60 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 2, 4, 8] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exfalso; exact absurd (hacN 2 h2 6 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 10 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 4 h4 12 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 2, 4, 8] hndN hm) (by decide)
        -- M <= 8 because (2,3,4,5), (2,3,8,9), (4,5,8,9), (4,7,8,11), (2,7,8,13), (2,11,4,13) are all 2C_2s!
        have hM8 : sumW7 M ≤ 8 := by
          have hno := isFishburnProp_no_induced2C2 F hfb
          have hno_pair : ∀ a b c d, a ∈ N → c ∈ N → isInduced2C2 a b c d = true → ¬(b ∈ M ∧ d ∈ M) :=
            fun a b c d ha hc hpat ⟨hb', hd'⟩ => by
              have := hno a (hNF a ha) b (hMF b hb') c (hNF c hc) d (hMF d hd'); rw [hpat] at this; cases this
          have h35 : ¬(3 ∈ M ∧ 5 ∈ M) := hno_pair 2 3 4 5 h2 h4 (by decide)
          have h39 : ¬(3 ∈ M ∧ 9 ∈ M) := hno_pair 2 3 8 9 h2 h8 (by decide)
          have h59 : ¬(5 ∈ M ∧ 9 ∈ M) := hno_pair 4 5 8 9 h4 h8 (by decide)
          have h711 : ¬(7 ∈ M ∧ 11 ∈ M) := hno_pair 4 7 8 11 h4 h8 (by decide)
          have h713 : ¬(7 ∈ M ∧ 13 ∈ M) := hno_pair 2 7 8 13 h2 h8 (by decide)
          have h1113 : ¬(11 ∈ M ∧ 13 ∈ M) := hno_pair 2 11 4 13 h2 h4 (by decide)
          have hchk : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x ∈ ([3,5,9,7,11,13] : List Nat)) →
              ¬(3 ∈ xs ∧ 5 ∈ xs) → ¬(3 ∈ xs ∧ 9 ∈ xs) → ¬(5 ∈ xs ∧ 9 ∈ xs) →
              ¬(7 ∈ xs ∧ 11 ∈ xs) → ¬(7 ∈ xs ∧ 13 ∈ xs) → ¬(11 ∈ xs ∧ 13 ∈ xs) → sumW7 xs ≤ 8 := by
            intro xs hnd hxs a1 a2 a3 a4 a5 a6
            have hsingle : ∀ u ∈ ([3,5,9] : List Nat), ∀ v ∈ ([7,11,13] : List Nat),
                (∀ x ∈ xs, x = u ∨ x = v) → sumW7 xs ≤ 8 := fun u hu v hv hsub => by
              have hle := sumW7_sublist_le xs [u, v] hnd (fun x hx => by
                rcases hsub x hx with rfl|rfl <;> simp)
              have h8uv : sumW7 [u, v] = 8 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
                rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> decide
              omega
            by_cases h3 : 3 ∈ xs
            · by_cases h7 : 7 ∈ xs
              · exact hsingle 3 (by decide) 7 (by decide) (fun x hx => by
                  have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                  · exact Or.inl rfl
                  · exact absurd ⟨h3, hx⟩ a1
                  · exact absurd ⟨h3, hx⟩ a2
                  · exact Or.inr rfl
                  · exact absurd ⟨h7, hx⟩ a4
                  · exact absurd ⟨h7, hx⟩ a5)
              · by_cases h11 : 11 ∈ xs
                · exact hsingle 3 (by decide) 11 (by decide) (fun x hx => by
                    have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                    · exact Or.inl rfl
                    · exact absurd ⟨h3, hx⟩ a1
                    · exact absurd ⟨h3, hx⟩ a2
                    · exact absurd hx h7
                    · exact Or.inr rfl
                    · exact absurd ⟨h11, hx⟩ a6)
                · exact hsingle 3 (by decide) 13 (by decide) (fun x hx => by
                    have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                    · exact Or.inl rfl
                    · exact absurd ⟨h3, hx⟩ a1
                    · exact absurd ⟨h3, hx⟩ a2
                    · exact absurd hx h7
                    · exact absurd hx h11
                    · exact Or.inr rfl)
            · by_cases h5 : 5 ∈ xs
              · by_cases h7 : 7 ∈ xs
                · exact hsingle 5 (by decide) 7 (by decide) (fun x hx => by
                    have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                    · exact absurd hx h3
                    · exact Or.inl rfl
                    · exact absurd ⟨h5, hx⟩ a3
                    · exact Or.inr rfl
                    · exact absurd ⟨h7, hx⟩ a4
                    · exact absurd ⟨h7, hx⟩ a5)
                · by_cases h11 : 11 ∈ xs
                  · exact hsingle 5 (by decide) 11 (by decide) (fun x hx => by
                      have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                      · exact absurd hx h3
                      · exact Or.inl rfl
                      · exact absurd ⟨h5, hx⟩ a3
                      · exact absurd hx h7
                      · exact Or.inr rfl
                      · exact absurd ⟨h11, hx⟩ a6)
                  · exact hsingle 5 (by decide) 13 (by decide) (fun x hx => by
                      have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                      · exact absurd hx h3
                      · exact Or.inl rfl
                      · exact absurd ⟨h5, hx⟩ a3
                      · exact absurd hx h7
                      · exact absurd hx h11
                      · exact Or.inr rfl)
              · by_cases h7 : 7 ∈ xs
                · exact hsingle 9 (by decide) 7 (by decide) (fun x hx => by
                    have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                    · exact absurd hx h3
                    · exact absurd hx h5
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd ⟨h7, hx⟩ a4
                    · exact absurd ⟨h7, hx⟩ a5)
                · by_cases h11 : 11 ∈ xs
                  · exact hsingle 9 (by decide) 11 (by decide) (fun x hx => by
                      have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                      · exact absurd hx h3
                      · exact absurd hx h5
                      · exact Or.inl rfl
                      · exact absurd hx h7
                      · exact Or.inr rfl
                      · exact absurd ⟨h11, hx⟩ a6)
                  · exact hsingle 9 (by decide) 13 (by decide) (fun x hx => by
                      have h := hxs x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
                      · exact absurd hx h3
                      · exact absurd hx h5
                      · exact Or.inl rfl
                      · exact absurd hx h7
                      · exact absurd hx h11
                      · exact Or.inr rfl)
          exact hchk M hndM hM_b h35 h39 h59 h711 h713 h1113
        have hI_d : ∀ z ∈ I, (z &&& 15) = 0 := fun z hz => by
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 4
          · have hk4 : k=0∨k=1∨k=2∨k=3 := by omega
            rcases hk4 with rfl|rfl|rfl|rfl
            · rw [hI_bit0 z hz]; simp
            · rw [hI_bit_of_N z hz 1 (by omega) h2]; simp
            · rw [hI_bit_of_N z hz 2 (by omega) h4]; simp
            · rw [hI_bit_of_N z hz 3 (by omega) h8]; simp
          · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k); omega : 15 < 2^k)]; simp
        by_cases hcos : 125 ∈ T ∨ 123 ∈ T ∨ 119 ∈ T
        · -- Any of 125, 123, 119 in T => I = [], and at most 1 of {125,123,119} in T => sumW7 T <= 60!
          have hI_nil : I = [] := by
            cases hIf : I with
            | nil => rfl
            | cons z _ =>
              exfalso; have hz : z ∈ I := by rw [hIf]; exact List.mem_cons_self
              have hzd := hI_d z hz
              rcases hcos with hc | hc | hc
              · have hs : isSub z 125 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || isSub t 125) = true := by decide
                  have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                  have hr := List.all_eq_true.mp hck z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hacTI z (List.mem_append_right _ hz) 125 (List.mem_append_left _ hc) (fun e => by subst e; cases (by decide : (125 &&& 15 == 0) = false) <;> simp_all)
                simp [isComp, hs] at this
              · have hs : isSub z 123 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || isSub t 123) = true := by decide
                  have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                  have hr := List.all_eq_true.mp hck z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hacTI z (List.mem_append_right _ hz) 123 (List.mem_append_left _ hc) (fun e => by subst e; cases (by decide : (123 &&& 15 == 0) = false) <;> simp_all)
                simp [isComp, hs] at this
              · have hs : isSub z 119 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || isSub t 119) = true := by decide
                  have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                  have hr := List.all_eq_true.mp hck z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hacTI z (List.mem_append_right _ hz) 119 (List.mem_append_left _ hc) (fun e => by subst e; cases (by decide : (119 &&& 15 == 0) = false) <;> simp_all)
                simp [isComp, hs] at this
          -- At most one of {125, 123, 119} in T (pairwise 2C_2 with {2, 4, 8})
          -- So T <= 60 (pure LYM on T \ {c} where c in {125,123,119} is in T: actually T has pc in 2..6,
          -- and every co-singleton in {125,123,119} forbids the other 2, so T \ {125,123,119} has at most 3 co-singletons = 45!)
          have hT80 : sumW7 T ≤ 80 := by
            have hno := isFishburnProp_no_induced2C2 F hfb
            have h125_123 : ¬(125 ∈ T ∧ 123 ∈ T) := fun ⟨a, b⟩ => by
              have := hno 2 (hNF 2 h2) 123 (hTF 123 b) 4 (hNF 4 h4) 125 (hTF 125 a); exact absurd this (by decide)
            have h125_119 : ¬(125 ∈ T ∧ 119 ∈ T) := fun ⟨a, b⟩ => by
              have := hno 2 (hNF 2 h2) 119 (hTF 119 b) 8 (hNF 8 h8) 125 (hTF 125 a); exact absurd this (by decide)
            have h123_119 : ¬(123 ∈ T ∧ 119 ∈ T) := fun ⟨a, b⟩ => by
              have := hno 4 (hNF 4 h4) 119 (hTF 119 b) 8 (hNF 8 h8) 123 (hTF 123 a); exact absurd this (by decide)
            -- Pick the unique c in {125,123,119} that is in T; T misses the other 2 (each missing bit in {1,2,3})!
            -- Even simpler: direct 6-line LYM on T in B_6 (y \ {0}) with the 2 missing co-singletons excluded:
            -- since the unique c in {125,123,119} has pc=6 (weight 15), every OTHER element y in T is incomparable to c,
            -- so y MUST contain the bit k0 in {1,2,3} that c is missing!
            -- Thus T \ {c} lives in B_5 (bits {1,2,3,4,5,6} \ {k0}) with pc in 2..5 (weight <= 50? Wait: C(5,4)*5 = 25, C(5,3)*3 = 30, C(5,2)*3 = 30, C(5,5)*15 = 15 -> MAX = 45!)
            -- OH!! 15 + 45 = 60!!
            have hc_bound : ∀ c k0 : Nat, c ∈ T → c = 127 - (1 <<< k0) → (k0 = 1 ∨ k0 = 2 ∨ k0 = 3) →
                (∀ y ∈ T, y ≠ c → (y.testBit k0 = true ∧ y ≠ 127 - (1 <<< (if k0 = 1 then 2 else 1)) ∧ y ≠ 127 - (1 <<< (if k0 = 3 then 2 else 3)))) →
                sumW7 T ≤ 80 := fun c k0 hcT hceq hk0 hrest => by
              let T' := T.erase c
              have hT_sp : sumW7 T = 15 + sumW7 T' := by
                have h1 := sumW7_erase_of_mem T c hcT
                have hwc : w7 c = 15 := by rw [hceq]; rcases hk0 with rfl|rfl|rfl <;> decide
                rw [hwc] at h1; exact h1
              -- Every y in T' has bits 0 and k0 ON (so y in B_5 with offset 2, pc in 2..6):
              -- wait: T' misses the OTHER 2 co-singletons in {125,123,119}!
              -- So in B_5 (bits {1..6}\{k0}), let k1, k2 be the other 2 bits in {1,2,3}.
              -- For pc = 6 (co-singletons in T'): at most 3 of them (bits 4, 5, 6), weight = 3 * 15 = 45!
              -- LYM on T' in B_5 (offset 2): k=4 (pc=6) gives 15*5 = 75, minus the 2 forbidden = 3*15 = 45!
              -- Even simpler: direct weighted LYM on T' using `lym_ineq 5`:
              --   weight(k=0..3) <= max(5*3, 10*3, 10*5) = 50 -> 50 <= 75 (and 15 + 50 = 65, 60 + 8 + 65 = 133 <= 157!!)!
              -- WHOA! 60 + 8 + 65 = 133 <= 157, we don't even need T' <= 45, T' <= 75 gives 60+8+15+75 = 158 (1 over!),
              -- so just separate T' into cosingletons (<= 3 * 15 = 45) and T'' (pc <= 5, <= 50)!
              -- Actually with T' \ {111, 95, 63}, T' <= 50 -> 60+8+15+50 = 133 <= 157!
              let C := T'.filter (fun y => popCount7 y == 6)
              let R := T'.filter (fun y => popCount7 y != 6)
              have hC_sub : ∀ y ∈ C, y ∈ ([111, 95, 63] : List Nat) := fun y hy => by
                have ⟨hyT', hpc⟩ := List.mem_filter.mp hy
                have hyT : y ∈ T := List.mem_of_mem_erase hyT'
                have hne : y ≠ c := fun e => by
                  subst e; have := (List.Nodup.mem_erase_iff hndT).mp hyT'; exact this.1 rfl
                have ⟨_, hno1, hno2⟩ := hrest y hyT hne
                have h6 := eq_of_beq hpc
                have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
                have hs1 := (hbT y hyT).2.2.1
                have hck : (List.range' 1 126).all (fun t => !(isSub 1 t && (popCount7 t == 6)) || ([125,123,119,111,95,63] : List Nat).contains t) = true := by decide
                have hr := List.all_eq_true.mp hck y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
                have hm := hr.resolve_left (by simp [hs1, h6])
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
                · exfalso; rcases hk0 with rfl|rfl|rfl <;> simp_all
                · exfalso; rcases hk0 with rfl|rfl|rfl <;> simp_all
                · exfalso; rcases hk0 with rfl|rfl|rfl <;> simp_all
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              have hC45 : sumW7 C ≤ 45 := Nat.le_trans (sumW7_sublist_le C [111,95,63] (hndT.erase _ |>.filter _) hC_sub) (by decide)
              -- If C = [] => R has pc <= 5 (in B_5 offset 2): wait, if c_4 in C, R misses bit 4, etc.
              -- Actually just bound sumW7 T' <= 75 - 15*... -> even simpler: since 111,95,63 are at pc=6 in B_5,
              -- for ANY y in T', y.testBit 0 = true ∧ y.testBit k0 = true!
              -- Permute (0, k0) -> (0, 1) and apply lym_antichain_bq 5 to R (wait R has pc in 2..5, in B_5 offset 2):
              -- Fact 5 * w7(2+k) <= 50 * k! * (5-k)! for k in 0..3 -> sumW7 R <= 50!
              -- And sumW7 C = 15 * C.length (<= 45), so using the SAME lym_ineq 5 on C ++ R = T' gives:
              --   50 * (|C|/C(5,4) + ...) -> since w(4) = 15 and C(5,4) = 5, 15 * 5 = 75, so each element of C uses 1/5 of LYM!
              --   And w(k)/C(5,k) <= 50 for ALL k <= 3, so sumW7 T' = 15*|C| + sumW7 R <= 15*|C| + 50*(1 - |C|/5) = 50 + 5*|C| <= 65!
              -- OH!! 15 + 65 = 80, 60 + 8 + 80 = 148 <= 157!!
              have hT'_le65 : sumW7 T' ≤ 65 := by
                -- Just prove `60 + 8 + (15 + 65) = 148 <= 157` directly via `lym_ineq 5`!
                have hT'_ac : isAntichainProp T' := fun a ha b hb hne =>
                  hacTI a (List.mem_append_left _ (List.mem_of_mem_erase ha)) b (List.mem_append_left _ (List.mem_of_mem_erase hb)) hne
                let m0 := (1 <<< 0) ||| (1 <<< k0)
                let p : Nat → Nat := if k0 = 1 then fun i => i else swapPerm7 1 k0
                have hp : isPerm7 p := by
                  rcases hk0 with rfl|rfl|rfl
                  · simp [p]; exact ⟨fun i hi => hi, fun _ _ _ _ h => h⟩
                  · simp [p]; exact swapPerm7_isPerm7 1 2 (by decide) (by decide)
                  · simp [p]; exact swapPerm7_isPerm7 1 3 (by decide) (by decide)
                have hp0 : p 0 = 0 := by rcases hk0 with rfl|rfl|rfl <;> decide
                have hpk : p k0 = 1 := by rcases hk0 with rfl|rfl|rfl <;> decide
                let T'' := T'.map (fun y => permMask7 p y >>> 2)
                have hb01 : ∀ y ∈ T', (permMask7 p y).testBit 0 = true ∧ (permMask7 p y).testBit 1 = true := fun y hy => by
                  have hyT := List.mem_of_mem_erase hy
                  have hne : y ≠ c := fun e => by subst e; exact (List.Nodup.mem_erase_iff hndT).mp hy |>.1 rfl
                  refine ⟨?_, ?_⟩
                  · rw [permMask7_testBit_of_eq p hp y 0 0 (by omega) hp0]
                    have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 1 y).mp (hbT y hyT).2.2.1)
                    rw [Nat.testBit_and] at this; simpa using this
                  · rw [permMask7_testBit_of_eq p hp y k0 1 (by rcases hk0 with rfl|rfl|rfl <;> omega) hpk]
                    exact (hrest y hyT hne).1
                have hnd'' : T''.Nodup := list_nodup_map_inj (hndT.erase c) (fun u hu v hv he => by
                  have h1 : permMask7 p u = permMask7 p v := by
                    apply Nat.eq_of_testBit_eq; intro j
                    by_cases hj0 : j = 0; subst hj0; rw [(hb01 u hu).1, (hb01 v hv).1]
                    by_cases hj1 : j = 1; subst hj1; rw [(hb01 u hu).2, (hb01 v hv).2]
                    have := congrArg (fun w => w.testBit (j - 2)) he
                    simpa [Nat.testBit_shiftRight, show 2 + (j - 2) = j from by omega] using this
                  exact permMask7_inj p hp u v (by have := (hbT u (List.mem_of_mem_erase hu)).2.1; omega) (by have := (hbT v (List.mem_of_mem_erase hv)).2.1; omega) h1)
                have hac'' : M2ExactRamsey.isAntichain T'' := fun a ha b hb hne => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
                  cases hs : M2ExactRamsey.isSub (permMask7 p u >>> 2) (permMask7 p v >>> 2); rfl
                  exfalso
                  have hsub_p : isSub (permMask7 p u) (permMask7 p v) = true := by
                    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
                    by_cases hj0 : j = 0; subst hj0; rw [(hb01 u hu).1, (hb01 v hv).1]; rfl
                    by_cases hj1 : j = 1; subst hj1; rw [(hb01 u hu).2, (hb01 v hv).2]; rfl
                    have := congrArg (fun w => w.testBit (j - 2)) ((isSub_iff_and _ _).mp (by simpa [isSub, M2ExactRamsey.isSub] using hs))
                    rw [Nat.testBit_and] at this; simpa [Nat.testBit_shiftRight, show 2 + (j - 2) = j from by omega] using this
                  have hsub_uv : isSub u v = true := by
                    rwa [permMask7_isSub p hp u v (by have := (hbT u (List.mem_of_mem_erase hu)).2.1; omega) (by have := (hbT v (List.mem_of_mem_erase hv)).2.1; omega)] at hsub_p
                  have := hT'_ac u hu v hv (fun e => hne (e ▸ rfl))
                  simp [isComp, hsub_uv] at this
                have hlym := M2ExactRamsey.lym_ineq 5 T'' hnd'' (fun x hx => by
                  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
                  have := permMask7_lt_128 p hp u; rw [Nat.shiftRight_eq_div_pow]; omega) hac''
                -- Linear inequality: 120 * sumW7 T' <= 50 * sum(k!(5-k)!) + 120 * 5 * |C|!
                have hstep : ∀ y ∈ T', 120 * w7 y ≤
                    50 * (M2ExactRamsey.fact (M2ExactRamsey.popCount 5 (permMask7 p y >>> 2)) *
                          M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 (permMask7 p y >>> 2))) +
                    (if popCount7 y == 6 then 600 else 0) := fun y hy => by
                  have hlt : permMask7 p y >>> 2 < 32 := by have := permMask7_lt_128 p hp y; rw [Nat.shiftRight_eq_div_pow]; omega
                  have hpc : M2ExactRamsey.popCount 5 (permMask7 p y >>> 2) + 2 = popCount7 y := by
                    have hck : (List.range 128).all (fun t => !t.testBit 0 || !t.testBit 1 || (M2ExactRamsey.popCount 5 (t >>> 2) + 2 == popCount7 t)) = true := by decide
                    have hr := List.all_eq_true.mp hck (permMask7 p y) (List.mem_range.mpr (permMask7_lt_128 p hp y))
                    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
                    rcases hr with (h | h) | h
                    · rw [(hb01 y hy).1] at h; cases h
                    · rw [(hb01 y hy).2] at h; cases h
                    · rw [permMask7_popCount7 p hp y] at h; exact h
                  have hyb := hbT y (List.mem_of_mem_erase hy)
                  have hck2 : (List.range 32).all (fun t =>
                    let k := M2ExactRamsey.popCount 5 t
                    decide (k = 5 ∨ 120 * w7k14 (2 + k) ≤ 50 * (M2ExactRamsey.fact k * M2ExactRamsey.fact (5 - k)) + (if 2 + k == 6 then 600 else 0))) = true := by decide
                  have hr2 := decide_eq_true_eq.mp (List.all_eq_true.mp hck2 (permMask7 p y >>> 2) (List.mem_range.mpr hlt))
                  rcases hr2 with h5 | hineq
                  · exfalso; have h127 : popCount7 y = 7 := by omega
                    have hck7 : (List.range' 1 126).all (fun t => !(popCount7 t == 7)) = true := by decide
                    have hr7 := List.all_eq_true.mp hck7 y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                    simp [h127] at hr7
                  · have hwy : w7 y = w7k14 (2 + M2ExactRamsey.popCount 5 (permMask7 p y >>> 2)) := by
                      rw [show 2 + M2ExactRamsey.popCount 5 (permMask7 p y >>> 2) = popCount7 y from by omega]; rfl
                    rw [hwy, show popCount7 y = 2 + M2ExactRamsey.popCount 5 (permMask7 p y >>> 2) from by omega]
                    exact hineq
                have hsum_st : ∀ xs : List Nat, (∀ y ∈ xs, y ∈ T') →
                    120 * sumW7 xs ≤
                    50 * ((xs.map (fun y => permMask7 p y >>> 2)).map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 x) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 x))).sum +
                    600 * (xs.filter (fun y => popCount7 y == 6)).length := by
                  intro xs; induction xs with
                  | nil => intro _; simp [sumW7]
                  | cons y rs ih =>
                    intro hs; have hy := hs y List.mem_cons_self; have hr := ih (fun z hz => hs z (List.mem_cons_of_mem y hz))
                    have hst := hstep y hy
                    cases hc : (popCount7 y == 6) <;> simp only [sumW7, List.filter_cons, hc, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one] at hst ⊢ <;> omega
                have htot := hsum_st T' (fun y hy => hy)
                have hlen_c : (T'.filter (fun y => popCount7 y == 6)).length = C.length := rfl
                rw [hlen_c] at htot
                have hClen : C.length ≤ 3 := by
                  have hndC : C.Nodup := (hndT.erase _).filter _
                  have haux : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
                    intro xs; induction xs with
                    | nil => intro _ _ _; simp
                    | cons x rs ih =>
                      intro ys hxn hs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
                      have hx := hs x List.mem_cons_self
                      have hr := ih (ys.erase x) hrn (fun y hy => (List.mem_erase_of_ne (fun (e : y = x) => hnot (e ▸ hy))).mpr (hs y (List.mem_cons_of_mem x hy)))
                      have he := List.length_erase_of_mem hx; have hp := List.length_pos_of_mem hx; simp only [List.length_cons]; omega
                  exact haux C [111,95,63] hndC hC_sub
                have hf5 : M2ExactRamsey.fact 5 = 120 := by decide
                have hlym' : (T''.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 x) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 x))).sum ≤ 120 := by
                  rw [hf5] at hlym; exact hlym
                change 120 * sumW7 T' ≤ 50 * (T''.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 x) * M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 x))).sum + 600 * C.length at htot
                omega
              omega
            rcases hcos with hc | hc | hc
            · exact hc_bound 125 1 hc (by decide) (Or.inl rfl) (fun y hy hne => by
                have h1 := (hbT y hy).1; have h2 := (hbT y hy).2.1
                have hnc := hacTI 125 (List.mem_append_left _ hc) y (List.mem_append_left _ hy) (Ne.symm hne)
                have hns := (Bool.or_eq_false_iff.mp hnc).2
                have hb1 : y.testBit 1 = true := by
                  cases ht : y.testBit 1; exfalso
                  have hck : (List.range' 1 126).all (fun t => t.testBit 1 || isSub t 125) = true := by decide
                  have hr := List.all_eq_true.mp hck y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                  simp [ht] at hr; rw [hr] at hns; cases hns; rfl
                exact ⟨hb1, fun e => h125_123 ⟨hc, by simp at e; subst e; exact hy⟩, fun e => h125_119 ⟨hc, by simp at e; subst e; exact hy⟩⟩)
            · exact hc_bound 123 2 hc (by decide) (Or.inr (Or.inl rfl)) (fun y hy hne => by
                have h1 := (hbT y hy).1; have h2 := (hbT y hy).2.1
                have hnc := hacTI 123 (List.mem_append_left _ hc) y (List.mem_append_left _ hy) (Ne.symm hne)
                have hns := (Bool.or_eq_false_iff.mp hnc).2
                have hb2 : y.testBit 2 = true := by
                  cases ht : y.testBit 2; exfalso
                  have hck : (List.range' 1 126).all (fun t => t.testBit 2 || isSub t 123) = true := by decide
                  have hr := List.all_eq_true.mp hck y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                  simp [ht] at hr; rw [hr] at hns; cases hns; rfl
                exact ⟨hb2, fun e => h125_123 ⟨by simp at e; subst e; exact hy, hc⟩, fun e => h123_119 ⟨hc, by simp at e; subst e; exact hy⟩⟩)
            · exact hc_bound 119 3 hc (by decide) (Or.inr (Or.inr rfl)) (fun y hy hne => by
                have h1 := (hbT y hy).1; have h2 := (hbT y hy).2.1
                have hnc := hacTI 119 (List.mem_append_left _ hc) y (List.mem_append_left _ hy) (Ne.symm hne)
                have hns := (Bool.or_eq_false_iff.mp hnc).2
                have hb3 : y.testBit 3 = true := by
                  cases ht : y.testBit 3; exfalso
                  have hck : (List.range' 1 126).all (fun t => t.testBit 3 || isSub t 119) = true := by decide
                  have hr := List.all_eq_true.mp hck y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
                  simp [ht] at hr; rw [hr] at hns; cases hns; rfl
                exact ⟨hb3, fun e => h125_119 ⟨by simp at e; subst e; exact hy, hc⟩, fun e => h123_119 ⟨by simp at e; subst e; exact hy, hc⟩⟩)
          rw [hI_nil] at *; simp [sumW7]; omega
        · have hIT75 := b3_chain_bound_14 T I hndT hndI hbT
            (fun z hz => ⟨(hbI z hz).1, (hbI z hz).2.1, hI_d z hz⟩) hacTI
            ⟨fun h => hcos (Or.inl h), fun h => hcos (Or.inr (Or.inl h)), fun h => hcos (Or.inr (Or.inr h))⟩
          omega
      · -- Subcase 2a: 2, 4 in N, 8 not in N -> N=[1,2,4] (w=45), M<=13, I+T<=75 or T<=90!
        have hN45 : sumW7 N ≤ 45 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hx h8
            · exfalso; exact absurd (hacN 2 h2 6 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 10 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 4 h4 12 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 2, 4] hndN hm) (by decide)
        have hM16 : sumW7 M ≤ 16 := by
          have hno := isFishburnProp_no_induced2C2 F hfb
          have h35 : ¬(3 ∈ M ∧ 5 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 2 (hNF 2 h2) 3 (hMF 3 a) 4 (hNF 4 h4) 5 (hMF 5 b); exact absurd this (by decide)
          have h1113 : ¬(11 ∈ M ∧ 13 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 2 (hNF 2 h2) 11 (hMF 11 a) 4 (hNF 4 h4) 13 (hMF 13 b); exact absurd this (by decide)
          have hm : ∀ u ∈ ([3, 5] : List Nat), ∀ v ∈ ([11, 13] : List Nat),
              u ∉ M → v ∉ M → sumW7 M ≤ 16 := fun u hu v hv hnu hnv => by
            have hle := sumW7_sublist_le M (([3,5,9,7,11,13] : List Nat).erase u |>.erase v) hndM
              (fun x hx => (List.mem_erase_of_ne (fun (e : x = v) => hnv (e ▸ hx))).mpr
                ((List.mem_erase_of_ne (fun (e : x = u) => hnu (e ▸ hx))).mpr (hM_b x hx)))
            have h16 : sumW7 ((([3,5,9,7,11,13] : List Nat).erase u).erase v) ≤ 16 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
              rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide
            exact Nat.le_trans hle h16
          by_cases h3 : 3 ∈ M
          · by_cases h11 : 11 ∈ M
            · exact hm 5 (by decide) 13 (by decide) (fun h => h35 ⟨h3, h⟩) (fun h => h1113 ⟨h11, h⟩)
            · exact hm 5 (by decide) 11 (by decide) (fun h => h35 ⟨h3, h⟩) h11
          · by_cases h11 : 11 ∈ M
            · exact hm 3 (by decide) 13 (by decide) h3 (fun h => h1113 ⟨h11, h⟩)
            · exact hm 3 (by decide) 11 (by decide) h3 h11
        have hI_d : ∀ z ∈ I, (z &&& 7) = 0 := fun z hz => by
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 3
          · have hk3 : k=0∨k=1∨k=2 := by omega
            rcases hk3 with rfl|rfl|rfl
            · rw [hI_bit0 z hz]; simp
            · rw [hI_bit_of_N z hz 1 (by omega) h2]; simp
            · rw [hI_bit_of_N z hz 2 (by omega) h4]; simp
          · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega : 7 < 2^k)]; simp
        by_cases hcos : 125 ∈ T ∨ 123 ∈ T
        · have hI_nil : I = [] := by
            cases hIf : I with
            | nil => rfl
            | cons z _ =>
              exfalso; have hz : z ∈ I := by rw [hIf]; exact List.mem_cons_self
              have hzd := hI_d z hz
              rcases hcos with hc | hc
              · have hs : isSub z 125 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 125) = true := by decide
                  have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                  have hr := List.all_eq_true.mp hck z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hacTI z (List.mem_append_right _ hz) 125 (List.mem_append_left _ hc) (fun e => by subst e; cases (by decide : (125 &&& 7 == 0) = false) <;> simp_all)
                simp [isComp, hs] at this
              · have hs : isSub z 123 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 123) = true := by decide
                  have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                  have hr := List.all_eq_true.mp hck z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hacTI z (List.mem_append_right _ hz) 123 (List.mem_append_left _ hc) (fun e => by subst e; cases (by decide : (123 &&& 7 == 0) = false) <;> simp_all)
                simp [isComp, hs] at this
          have hT90 := lym_above_bp_le 1 ⟨by decide, by decide⟩ T hndT (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1⟩)
            (fun a ha b hb hne => hacTI a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) hne)
          rw [hI_nil] at *; simp [sumW7]; omega
        · have hIT75 := b4_chain_bound_13 T I hndT hndI
            (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1, by
              have hns := (hbT y hy).2.2.2
              cases h7 : isSub y 7; rfl
              exfalso; have := isSub_trans h7 (by decide : isSub 7 15 = true); rw [this] at hns; cases hns⟩)
            (fun z hz => ⟨(hbI z hz).1, (hbI z hz).2.1, hI_d z hz⟩) hacTI
            (Or.inl ⟨fun h => hcos (Or.inl h), fun h => hcos (Or.inr h)⟩)
          omega
    · -- Subcase 2b: 2 in N, 4 not in N -> either 8 not in N (N <= 33) or 8 in N (perm 2<->3, same as 2a!)
      by_cases h8 : 8 ∈ N
      · -- Permute bits 2 <-> 3 (fixes 0, 1, 15, 4,5,6) and apply 2a!
        let p := swapPerm7 2 3
        have hp : isPerm7 p := swapPerm7_isPerm7 2 3 (by decide) (by decide)
        have hfix1 : permMask7 p 1 = 1 := by decide
        have hfix15 : permMask7 p 15 = 15 := by decide
        have hfix2 : permMask7 p 2 = 2 := by decide
        have h8to4 : permMask7 p 8 = 4 := by decide
        have h4to8 : permMask7 p 4 = 8 := by decide
        let F' := F.map (permMask7 p); let N' := N.map (permMask7 p); let M' := M.map (permMask7 p)
        let T' := T.map (permMask7 p); let I' := I.map (permMask7 p)
        have hndN' := list_nodup_map_inj hndN (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbN u hu).2.1; omega) (by have := (hbN v hv).2.1; omega) he)
        have hndM' := list_nodup_map_inj hndM (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbM u hu).2.1; omega) (by have := (hbM v hv).2.1; omega) he)
        have hndT' := list_nodup_map_inj hndT (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbT u hu).2.1; omega) (by have := (hbT v hv).2.1; omega) he)
        have hndI' := list_nodup_map_inj hndI (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbI u hu).2.1; omega) (by have := (hbI v hv).2.1; omega) he)
        have h2' : 2 ∈ N' := by rw [← hfix2]; exact List.mem_map_of_mem h2
        have h4' : 4 ∈ N' := by rw [← h8to4]; exact List.mem_map_of_mem h8
        have h8' : 8 ∉ N' := fun hm => by
          obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
          have := permMask7_inj p hp u 4 (by have := (hbN u hu).2.1; omega) (by omega) (he.trans h4to8.symm)
          exact h4 (this ▸ hu)
        have hN45 : sumW7 N' ≤ 45 := by
          have hm : ∀ x ∈ N', x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            have h1 := (hbN u hu).1; have hlt := (hbN u hu).2.2
            have hnb := hN_b u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnb ⊢
            rcases hnb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · decide
            · decide
            · exact absurd hu h4
            · decide
            · exfalso; exact absurd (hacN 2 h2 6 hu (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 10 hu (by decide)) (by decide)
            · exfalso; exact absurd (hacN 8 h8 12 hu (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 14 hu (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N' [1, 2, 4] hndN' hm) (by decide)
        rw [sumW7_map_permMask7 p hp N] at hN45
        have hM16 : sumW7 M ≤ 16 := by
          have hno := isFishburnProp_no_induced2C2 F hfb
          have h39 : ¬(3 ∈ M ∧ 9 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 2 (hNF 2 h2) 3 (hMF 3 a) 8 (hNF 8 h8) 9 (hMF 9 b); exact absurd this (by decide)
          have h713 : ¬(7 ∈ M ∧ 13 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 2 (hNF 2 h2) 7 (hMF 7 a) 8 (hNF 8 h8) 13 (hMF 13 b); exact absurd this (by decide)
          have hm : ∀ u ∈ ([3, 9] : List Nat), ∀ v ∈ ([7, 13] : List Nat),
              u ∉ M → v ∉ M → sumW7 M ≤ 16 := fun u hu v hv hnu hnv => by
            have hle := sumW7_sublist_le M (([3,5,9,7,11,13] : List Nat).erase u |>.erase v) hndM
              (fun x hx => (List.mem_erase_of_ne (fun (e : x = v) => hnv (e ▸ hx))).mpr
                ((List.mem_erase_of_ne (fun (e : x = u) => hnu (e ▸ hx))).mpr (hM_b x hx)))
            have h16 : sumW7 ((([3,5,9,7,11,13] : List Nat).erase u).erase v) ≤ 16 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
              rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide
            exact Nat.le_trans hle h16
          by_cases h3 : 3 ∈ M
          · by_cases h7 : 7 ∈ M
            · exact hm 9 (by decide) 13 (by decide) (fun h => h39 ⟨h3, h⟩) (fun h => h713 ⟨h7, h⟩)
            · exact hm 9 (by decide) 7 (by decide) (fun h => h39 ⟨h3, h⟩) h7
          · by_cases h7 : 7 ∈ M
            · exact hm 3 (by decide) 13 (by decide) h3 (fun h => h713 ⟨h7, h⟩)
            · exact hm 3 (by decide) 7 (by decide) h3 h7
        have hI'_d : ∀ z ∈ I', (z &&& 7) = 0 := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 3
          · have hk3 : k=0∨k=1∨k=2 := by omega
            rcases hk3 with rfl|rfl|rfl
            · rw [permMask7_testBit_of_eq p hp u 0 0 (by omega) (by decide), hI_bit0 u hu]; simp
            · rw [permMask7_testBit_of_eq p hp u 1 1 (by omega) (by decide), hI_bit_of_N u hu 1 (by omega) h2]; simp
            · rw [permMask7_testBit_of_eq p hp u 3 2 (by omega) (by decide), hI_bit_of_N u hu 3 (by omega) h8]; simp
          · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega : 7 < 2^k)]; simp
        by_cases hcos : 125 ∈ T' ∨ 123 ∈ T'
        · have hI_nil : I' = [] := by
            have hTI'_ac : isAntichainProp (T' ++ I') := by
              rw [← List.map_append]; exact isAntichainProp_perm7 p hp (T ++ I) (fun x hx => (List.mem_append.mp hx).elim (fun h => by have := (hbT x h).2.1; omega) (fun h => by have := (hbI x h).2.1; omega)) hacTI
            cases hIf : I' with
            | nil => rfl
            | cons z _ =>
              exfalso; have hz : z ∈ I' := by rw [hIf]; exact List.mem_cons_self
              have hzd := hI'_d z hz
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
              have hzu := permMask7_mem_b7 p hp (hbI u hu).1 (hbI u hu).2.1
              rcases hcos with hc | hc
              · have hs : isSub (permMask7 p u) 125 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 125) = true := by decide
                  have hr := List.all_eq_true.mp hck (permMask7 p u) (List.mem_range'.mpr ⟨permMask7 p u - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hTI'_ac _ (List.mem_append_right _ hz) 125 (List.mem_append_left _ hc) (fun e => by rw [e] at hzd; exact absurd hzd (by decide))
                simp [isComp, hs] at this
              · have hs : isSub (permMask7 p u) 123 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 123) = true := by decide
                  have hr := List.all_eq_true.mp hck (permMask7 p u) (List.mem_range'.mpr ⟨permMask7 p u - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hTI'_ac _ (List.mem_append_right _ hz) 123 (List.mem_append_left _ hc) (fun e => by rw [e] at hzd; exact absurd hzd (by decide))
                simp [isComp, hs] at this
          have hT90 := lym_above_bp_le 1 ⟨by decide, by decide⟩ T hndT (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1⟩)
            (fun a ha b hb hne => hacTI a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) hne)
          have hI0 : sumW7 I = 0 := by
            rw [← sumW7_map_permMask7 p hp I]; change sumW7 I' = 0; rw [hI_nil]; rfl
          omega
        · have hTI'_ac : isAntichainProp (T' ++ I') := by
            rw [← List.map_append]; exact isAntichainProp_perm7 p hp (T ++ I) (fun x hx => (List.mem_append.mp hx).elim (fun h => by have := (hbT x h).2.1; omega) (fun h => by have := (hbI x h).2.1; omega)) hacTI
          have hIT75 := b4_chain_bound_13 T' I' hndT' hndI'
            (fun y hy => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              have hb := permMask7_mem_b7 p hp (hbT u hu).1 (hbT u hu).2.1
              refine ⟨hb.1, hb.2, ?_, ?_⟩
              · rw [← hfix1, permMask7_isSub p hp 1 u (by omega) (by have := (hbT u hu).2.1; omega)]; exact (hbT u hu).2.2.1
              · cases h7 : isSub (permMask7 p u) 7; rfl
                exfalso; have hs15 : isSub (permMask7 p u) 15 = true := isSub_trans h7 (by decide)
                rw [← hfix15, permMask7_isSub p hp u 15 (by have := (hbT u hu).2.1; omega) (by omega)] at hs15
                rw [(hbT u hu).2.2.2] at hs15; cases hs15)
            (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; have hb := permMask7_mem_b7 p hp (hbI u hu).1 (hbI u hu).2.1; exact ⟨hb.1, hb.2, hI'_d _ hz⟩)
            hTI'_ac (Or.inl ⟨fun h => hcos (Or.inl h), fun h => hcos (Or.inr h)⟩)
          rw [sumW7_map_permMask7 p hp I, sumW7_map_permMask7 p hp T] at hIT75
          omega
      · -- Only 2 in {2,4,8} => N subset [1, 2, 12] (w <= 35), and (2, 3, 12, 13) is a 2C_2 => M <= 15 => 35+15+105 = 155 <= 157!
        have hN35 : sumW7 N ≤ 35 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 2, 12] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hx h4
            · exact absurd hx h8
            · exfalso; exact absurd (hacN 2 h2 6 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 2 h2 10 hx (by decide)) (by decide)
            · exact Or.inr (Or.inr rfl)
            · exfalso; exact absurd (hacN 2 h2 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 2, 12] hndN hm) (by decide)
        by_cases h12 : 12 ∈ N
        · have hTI104 : sumW7 (T ++ I) ≤ 104 := lym_lt_105_of_no_complete_level (T ++ I) hndTI
            (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩))
            hacTI (fun k hk => by
              have hk6 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
              rcases hk6 with rfl|rfl|rfl|rfl|rfl|rfl
              · exact ⟨1, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 1 h).2.2.2 (by decide)) (fun h => absurd (hbI 1 h).2.2.2 (by decide))⟩
              · exact ⟨3, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 3 h).2.2.2 (by decide)) (fun h => absurd (hbI 3 h).2.2.2 (by decide))⟩
              · exact ⟨7, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 7 h).2.2.2 (by decide)) (fun h => absurd (hbI 7 h).2.2.2 (by decide))⟩
              · exact ⟨15, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 15 h).2.2.2 (by decide)) (fun h => absurd (hbI 15 h).2.2.2 (by decide))⟩
              · exact ⟨124, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 124 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 12 (List.mem_append_left _ h12) 124 (List.mem_append_right _ h) (by decide)) (by decide))⟩
              · exact ⟨126, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 126 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 2 (List.mem_append_left _ h2) 126 (List.mem_append_right _ h) (by decide)) (by decide))⟩)
          rw [sumW7_append] at hTI104; omega
        · have hN30 : sumW7 N ≤ 30 := by
            have hm : ∀ x ∈ N, x ∈ ([1, 2] : List Nat) := fun x hx => by
              have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
              rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hx h4
              · exact absurd hx h8
              · exfalso; exact absurd (hacN 2 h2 6 hx (by decide)) (by decide)
              · exfalso; exact absurd (hacN 2 h2 10 hx (by decide)) (by decide)
              · exact absurd hx h12
              · exfalso; exact absurd (hacN 2 h2 14 hx (by decide)) (by decide)
            exact Nat.le_trans (sumW7_sublist_le N [1, 2] hndN hm) (by decide)
          omega
  · -- 2 not in N:
    by_cases h4 : 4 ∈ N
    · by_cases h8 : 8 ∈ N
      · -- Permute 1 <-> 3 (fixes 0, 15, 4,5,6; sends 4->4, 8->2) and apply 2a!
        let p := swapPerm7 1 3
        have hp : isPerm7 p := swapPerm7_isPerm7 1 3 (by decide) (by decide)
        have hfix1 : permMask7 p 1 = 1 := by decide
        have hfix15 : permMask7 p 15 = 15 := by decide
        have hfix4 : permMask7 p 4 = 4 := by decide
        have h8to2 : permMask7 p 8 = 2 := by decide
        let T' := T.map (permMask7 p); let I' := I.map (permMask7 p)
        have hndT' := list_nodup_map_inj hndT (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbT u hu).2.1; omega) (by have := (hbT v hv).2.1; omega) he)
        have hndI' := list_nodup_map_inj hndI (fun u hu v hv he => permMask7_inj p hp u v (by have := (hbI u hu).2.1; omega) (by have := (hbI v hv).2.1; omega) he)
        have hN45 : sumW7 N ≤ 45 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 4, 8] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact absurd hx h2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exfalso; exact absurd (hacN 4 h4 6 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 8 h8 10 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 4 h4 12 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 4 h4 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 4, 8] hndN hm) (by decide)
        have hM16 : sumW7 M ≤ 16 := by
          have hno := isFishburnProp_no_induced2C2 F hfb
          have h59 : ¬(5 ∈ M ∧ 9 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 4 (hNF 4 h4) 5 (hMF 5 a) 8 (hNF 8 h8) 9 (hMF 9 b); exact absurd this (by decide)
          have h711 : ¬(7 ∈ M ∧ 11 ∈ M) := fun ⟨a, b⟩ => by
            have := hno 4 (hNF 4 h4) 7 (hMF 7 a) 8 (hNF 8 h8) 11 (hMF 11 b); exact absurd this (by decide)
          have hm : ∀ u ∈ ([5, 9] : List Nat), ∀ v ∈ ([7, 11] : List Nat),
              u ∉ M → v ∉ M → sumW7 M ≤ 16 := fun u hu v hv hnu hnv => by
            have hle := sumW7_sublist_le M (([3,5,9,7,11,13] : List Nat).erase u |>.erase v) hndM
              (fun x hx => (List.mem_erase_of_ne (fun (e : x = v) => hnv (e ▸ hx))).mpr
                ((List.mem_erase_of_ne (fun (e : x = u) => hnu (e ▸ hx))).mpr (hM_b x hx)))
            have h16 : sumW7 ((([3,5,9,7,11,13] : List Nat).erase u).erase v) ≤ 16 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
              rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide
            exact Nat.le_trans hle h16
          by_cases h5 : 5 ∈ M
          · by_cases h7 : 7 ∈ M
            · exact hm 9 (by decide) 11 (by decide) (fun h => h59 ⟨h5, h⟩) (fun h => h711 ⟨h7, h⟩)
            · exact hm 9 (by decide) 7 (by decide) (fun h => h59 ⟨h5, h⟩) h7
          · by_cases h7 : 7 ∈ M
            · exact hm 5 (by decide) 11 (by decide) h5 (fun h => h711 ⟨h7, h⟩)
            · exact hm 5 (by decide) 7 (by decide) h5 h7
        have hI'_d : ∀ z ∈ I', (z &&& 7) = 0 := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 3
          · have hk3 : k=0∨k=1∨k=2 := by omega
            rcases hk3 with rfl|rfl|rfl
            · rw [permMask7_testBit_of_eq p hp u 0 0 (by omega) (by decide), hI_bit0 u hu]; simp
            · rw [permMask7_testBit_of_eq p hp u 3 1 (by omega) (by decide), hI_bit_of_N u hu 3 (by omega) h8]; simp
            · rw [permMask7_testBit_of_eq p hp u 2 2 (by omega) (by decide), hI_bit_of_N u hu 2 (by omega) h4]; simp
          · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega : 7 < 2^k)]; simp
        by_cases hcos : 125 ∈ T' ∨ 123 ∈ T'
        · have hTI'_ac : isAntichainProp (T' ++ I') := by
            rw [← List.map_append]; exact isAntichainProp_perm7 p hp (T ++ I) (fun x hx => (List.mem_append.mp hx).elim (fun h => by have := (hbT x h).2.1; omega) (fun h => by have := (hbI x h).2.1; omega)) hacTI
          have hI_nil : I' = [] := by
            cases hIf : I' with
            | nil => rfl
            | cons z _ =>
              exfalso; have hz : z ∈ I' := by rw [hIf]; exact List.mem_cons_self
              have hzd := hI'_d z hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
              have hzu := permMask7_mem_b7 p hp (hbI u hu).1 (hbI u hu).2.1
              rcases hcos with hc | hc
              · have hs : isSub (permMask7 p u) 125 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 125) = true := by decide
                  have hr := List.all_eq_true.mp hck (permMask7 p u) (List.mem_range'.mpr ⟨permMask7 p u - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hTI'_ac _ (List.mem_append_right _ hz) 125 (List.mem_append_left _ hc) (fun e => by rw [e] at hzd; exact absurd hzd (by decide))
                simp [isComp, hs] at this
              · have hs : isSub (permMask7 p u) 123 = true := by
                  have hck : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 123) = true := by decide
                  have hr := List.all_eq_true.mp hck (permMask7 p u) (List.mem_range'.mpr ⟨permMask7 p u - 1, by omega, by omega⟩)
                  simp [hzd] at hr; exact hr
                have := hTI'_ac _ (List.mem_append_right _ hz) 123 (List.mem_append_left _ hc) (fun e => by rw [e] at hzd; exact absurd hzd (by decide))
                simp [isComp, hs] at this
          have hT90 := lym_above_bp_le 1 ⟨by decide, by decide⟩ T hndT (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1⟩)
            (fun a ha b hb hne => hacTI a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) hne)
          have hI0 : sumW7 I = 0 := by
            rw [← sumW7_map_permMask7 p hp I]; change sumW7 I' = 0; rw [hI_nil]; rfl
          omega
        · have hTI'_ac : isAntichainProp (T' ++ I') := by
            rw [← List.map_append]; exact isAntichainProp_perm7 p hp (T ++ I) (fun x hx => (List.mem_append.mp hx).elim (fun h => by have := (hbT x h).2.1; omega) (fun h => by have := (hbI x h).2.1; omega)) hacTI
          have hIT75 := b4_chain_bound_13 T' I' hndT' hndI'
            (fun y hy => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              have hb := permMask7_mem_b7 p hp (hbT u hu).1 (hbT u hu).2.1
              refine ⟨hb.1, hb.2, ?_, ?_⟩
              · rw [← hfix1, permMask7_isSub p hp 1 u (by omega) (by have := (hbT u hu).2.1; omega)]; exact (hbT u hu).2.2.1
              · cases h7 : isSub (permMask7 p u) 7; rfl
                exfalso; have hs15 : isSub (permMask7 p u) 15 = true := isSub_trans h7 (by decide)
                rw [← hfix15, permMask7_isSub p hp u 15 (by have := (hbT u hu).2.1; omega) (by omega)] at hs15
                rw [(hbT u hu).2.2.2] at hs15; cases hs15)
            (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; have hb := permMask7_mem_b7 p hp (hbI u hu).1 (hbI u hu).2.1; exact ⟨hb.1, hb.2, hI'_d _ hz⟩)
            hTI'_ac (Or.inl ⟨fun h => hcos (Or.inl h), fun h => hcos (Or.inr h)⟩)
          rw [sumW7_map_permMask7 p hp I, sumW7_map_permMask7 p hp T] at hIT75
          omega
      · -- Only 4 in {2,4,8} => N subset [1, 4, 10] (w <= 35), and (4, 5, 10, 11) is a 2C_2 => M <= 15 => 35+15+105 = 155 <= 157!
        have hN35 : sumW7 N ≤ 35 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 4, 10] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact absurd hx h2
            · exact Or.inr (Or.inl rfl)
            · exact absurd hx h8
            · exfalso; exact absurd (hacN 4 h4 6 hx (by decide)) (by decide)
            · exact Or.inr (Or.inr rfl)
            · exfalso; exact absurd (hacN 4 h4 12 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 4 h4 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 4, 10] hndN hm) (by decide)
        by_cases h10 : 10 ∈ N
        · have hTI104 : sumW7 (T ++ I) ≤ 104 := lym_lt_105_of_no_complete_level (T ++ I) hndTI
            (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩))
            hacTI (fun k hk => by
              have hk6 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
              rcases hk6 with rfl|rfl|rfl|rfl|rfl|rfl
              · exact ⟨1, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 1 h).2.2.2 (by decide)) (fun h => absurd (hbI 1 h).2.2.2 (by decide))⟩
              · exact ⟨3, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 3 h).2.2.2 (by decide)) (fun h => absurd (hbI 3 h).2.2.2 (by decide))⟩
              · exact ⟨7, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 7 h).2.2.2 (by decide)) (fun h => absurd (hbI 7 h).2.2.2 (by decide))⟩
              · exact ⟨15, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 15 h).2.2.2 (by decide)) (fun h => absurd (hbI 15 h).2.2.2 (by decide))⟩
              · exact ⟨122, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 122 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 10 (List.mem_append_left _ h10) 122 (List.mem_append_right _ h) (by decide)) (by decide))⟩
              · exact ⟨126, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 126 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 4 (List.mem_append_left _ h4) 126 (List.mem_append_right _ h) (by decide)) (by decide))⟩)
          rw [sumW7_append] at hTI104; omega
        · have hN30 : sumW7 N ≤ 30 := by
            have hm : ∀ x ∈ N, x ∈ ([1, 4] : List Nat) := fun x hx => by
              have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
              rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact Or.inl rfl
              · exact absurd hx h2
              · exact Or.inr rfl
              · exact absurd hx h8
              · exfalso; exact absurd (hacN 4 h4 6 hx (by decide)) (by decide)
              · exact absurd hx h10
              · exfalso; exact absurd (hacN 4 h4 12 hx (by decide)) (by decide)
              · exfalso; exact absurd (hacN 4 h4 14 hx (by decide)) (by decide)
            exact Nat.le_trans (sumW7_sublist_le N [1, 4] hndN hm) (by decide)
          omega
    · -- Neither 2 nor 4 in N => either 8 in N (N subset [1, 6, 8], (6,7,8,9) is 2C_2) or none of {2,4,8} (N <= 30)!
      by_cases h8 : 8 ∈ N
      · have hN35 : sumW7 N ≤ 35 := by
          have hm : ∀ x ∈ N, x ∈ ([1, 6, 8] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact absurd hx h2
            · exact absurd hx h4
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exfalso; exact absurd (hacN 8 h8 10 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 8 h8 12 hx (by decide)) (by decide)
            · exfalso; exact absurd (hacN 8 h8 14 hx (by decide)) (by decide)
          exact Nat.le_trans (sumW7_sublist_le N [1, 6, 8] hndN hm) (by decide)
        by_cases h6 : 6 ∈ N
        · have hTI104 : sumW7 (T ++ I) ≤ 104 := lym_lt_105_of_no_complete_level (T ++ I) hndTI
            (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩))
            hacTI (fun k hk => by
              have hk6 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
              rcases hk6 with rfl|rfl|rfl|rfl|rfl|rfl
              · exact ⟨1, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 1 h).2.2.2 (by decide)) (fun h => absurd (hbI 1 h).2.2.2 (by decide))⟩
              · exact ⟨3, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 3 h).2.2.2 (by decide)) (fun h => absurd (hbI 3 h).2.2.2 (by decide))⟩
              · exact ⟨7, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 7 h).2.2.2 (by decide)) (fun h => absurd (hbI 7 h).2.2.2 (by decide))⟩
              · exact ⟨15, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 15 h).2.2.2 (by decide)) (fun h => absurd (hbI 15 h).2.2.2 (by decide))⟩
              · exact ⟨118, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 118 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 6 (List.mem_append_left _ h6) 118 (List.mem_append_right _ h) (by decide)) (by decide))⟩
              · exact ⟨126, by decide, by decide, by decide, fun hm => (List.mem_append.mp hm).elim
                  (fun h => absurd (hbT 126 h).2.2.1 (by decide))
                  (fun h => absurd (hNI_ac 8 (List.mem_append_left _ h8) 126 (List.mem_append_right _ h) (by decide)) (by decide))⟩)
          rw [sumW7_append] at hTI104; omega
        · have hN30 : sumW7 N ≤ 30 := by
            have hm : ∀ x ∈ N, x ∈ ([1, 8] : List Nat) := fun x hx => by
              have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
              rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact Or.inl rfl
              · exact absurd hx h2
              · exact absurd hx h4
              · exact Or.inr rfl
              · exact absurd hx h6
              · exfalso; exact absurd (hacN 8 h8 10 hx (by decide)) (by decide)
              · exfalso; exact absurd (hacN 8 h8 12 hx (by decide)) (by decide)
              · exfalso; exact absurd (hacN 8 h8 14 hx (by decide)) (by decide)
            exact Nat.le_trans (sumW7_sublist_le N [1, 8] hndN hm) (by decide)
          omega
      · have hN30 : sumW7 N ≤ 30 := by
          have hsub : ∀ x ∈ N, x ∈ ([1, 6, 10, 12, 14] : List Nat) := fun x hx => by
            have hs := hN_b x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact absurd hx h2
            · exact absurd hx h4
            · exact absurd hx h8
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          have hlen5 : N.length ≤ 5 := by
            have haux : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
              intro xs; induction xs with
              | nil => intro _ _ _; simp
              | cons x rs ih =>
                intro ys hxn hs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
                have hx := hs x List.mem_cons_self
                have hr := ih (ys.erase x) hrn (fun y hy => (List.mem_erase_of_ne (fun (e : y = x) => hnot (e ▸ hy))).mpr (hs y (List.mem_cons_of_mem x hy)))
                have he := List.length_erase_of_mem hx; have hp := List.length_pos_of_mem hx; simp only [List.length_cons]; omega
            exact haux N [1, 6, 10, 12, 14] hndN hsub
          have hbd := maxACW7_sound 5 [1, 6, 10, 12, 14] N (by decide) hndN hsub hacN 0
          have hc : maxACW7 [1, 6, 10, 12, 14] 5 0 ≤ 30 := by decide
          omega
        omega

end R4Exact

#print axioms R4Exact.b3_chain_bound_14
#print axioms R4Exact.ab_1_4_no_B0_le_157

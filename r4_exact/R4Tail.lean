/-
  R4Tail.lean - Standalone zero-Mathlib Lean 4.37.1 closure of the final 3
  missing-endpoint subcases for canonical (a, b) with a + b <= 7 in B_7:
    1. `ab_1_3_general_le_157` (1 in N, any T)
    2. `ab_2_4_no_A0_le_157` (3 not in N)
    3. `ab_1_4_no_B0_le_157` (1 in N, 15 not in T)
  Uses exact 24-chain (B_4) and 6-chain (B_3) double-counting bounds.

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4MaxM

namespace R4Exact

-- ============================================================
-- 1. Exact B_4 (24-chain) and B_3 (6-chain) double counting
-- ============================================================

def perms3 : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def perms4 : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

def prefMask (p : List Nat) (k : Nat) : Nat :=
  (p.take k).foldl (fun acc b => acc ||| (1 <<< b)) 0

def comb4 (k : Nat) : Nat :=
  match k with | 1 => 4 | 2 => 6 | 3 => 4 | 4 => 1 | _ => 0

def comb3 (k : Nat) : Nat :=
  match k with | 1 => 3 | 2 => 3 | 3 => 1 | _ => 0

private theorem prefMask_sub (p : List Nat) {j k : Nat} (hjk : j ≤ k) :
    isSub (prefMask p j) (prefMask p k) = true := by
  have hchk : ∀ (ps : List Nat), ps ∈ perms4 ∨ ps ∈ perms3 →
      ∀ j0 ∈ [1,2,3,4], ∀ k0 ∈ [1,2,3,4], j0 ≤ k0 → isSub (prefMask ps j0) (prefMask ps k0) = true := by
    intro ps hps j0 hj k0 hk hle
    rcases hps with hp4 | hp3
    · have hc : perms4.all (fun q => [1,2,3,4].all (fun a => [1,2,3,4].all (fun b => !(decide (a ≤ b)) || isSub (prefMask q a) (prefMask q b)))) = true := by decide
      have r1 := List.all_eq_true.mp hc ps hp4
      have r2 := List.all_eq_true.mp r1 j0 hj
      have r3 := List.all_eq_true.mp r2 k0 hk
      simp [hle] at r3; exact r3
    · have hc : perms3.all (fun q => [1,2,3,4].all (fun a => [1,2,3,4].all (fun b => !(decide (a ≤ b)) || isSub (prefMask q a) (prefMask q b)))) = true := by decide
      have r1 := List.all_eq_true.mp hc ps hp3
      have r2 := List.all_eq_true.mp r1 j0 hj
      have r3 := List.all_eq_true.mp r2 k0 hk
      simp [hle] at r3; exact r3
  -- General fallback via induction on take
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
  unfold prefMask; rw [hsplit, List.foldl_append]
  exact htake ((p.drop j).take (k - j)) _

private theorem prefMask_b4_count (x : Nat) (hx : 1 ≤ x ∧ x ≤ 15) :
    (perms4.filter (fun p => prefMask p (popCount7 x) == x)).length * comb4 (popCount7 x) = 24 := by
  have hc : (List.range' 1 15).all (fun t =>
    decide ((perms4.filter (fun p => prefMask p (popCount7 t) == t)).length * comb4 (popCount7 t) = 24)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

private theorem prefMask_b3_count (x : Nat) (hx : 1 ≤ x ∧ x ≤ 7) :
    (perms3.filter (fun p => prefMask p (popCount7 x) == x)).length * comb3 (popCount7 x) = 6 := by
  have hc : (List.range' 1 7).all (fun t =>
    decide ((perms3.filter (fun p => prefMask p (popCount7 t) == t)).length * comb3 (popCount7 t) = 6)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

private theorem prefMask_b4_pc (p : List Nat) (hp : p ∈ perms4) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) :
    popCount7 (prefMask p k) = k ∧ 1 ≤ prefMask p k ∧ prefMask p k ≤ 15 := by
  have hc : perms4.all (fun q => [1,2,3,4].all (fun j =>
    decide (popCount7 (prefMask q j) = j ∧ 1 ≤ prefMask q j ∧ prefMask q j ≤ 15))) = true := by decide
  have r1 := List.all_eq_true.mp hc p hp
  have hm : k ∈ ([1,2,3,4] : List Nat) := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp r1 k hm)

private theorem prefMask_b3_pc (p : List Nat) (hp : p ∈ perms3) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 3) :
    popCount7 (prefMask p k) = k ∧ 1 ≤ prefMask p k ∧ prefMask p k ≤ 7 := by
  have hc : perms3.all (fun q => [1,2,3].all (fun j =>
    decide (popCount7 (prefMask q j) = j ∧ 1 ≤ prefMask q j ∧ prefMask q j ≤ 7))) = true := by decide
  have r1 := List.all_eq_true.mp hc p hp
  have hm : k ∈ ([1,2,3] : List Nat) := by
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp r1 k hm)

-- Helper: double-count sum over `perms` for a single antichain A in 1..15 (or 1..7)
def chainTerm (_ps : List (List Nat)) (comb : Nat → Nat) (off : Nat) (A : List Nat) (f : Nat → Nat) (p : List Nat) : Nat :=
  match [1,2,3,4].find? (fun k => A.any (fun x => f x == prefMask p k)) with
  | some k => w7 (off + k) * comb k
  | none => 0

private def w7k (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem sum_chain_single (ps : List (List Nat)) (M N : Nat) (comb : Nat → Nat) (off : Nat)
    (hcnt : ∀ x, 1 ≤ x ∧ x ≤ M → (ps.filter (fun p => prefMask p (popCount7 x) == x)).length * comb (popCount7 x) = N)
    (A : List Nat) (f : Nat → Nat)
    (hf_b : ∀ x ∈ A, 1 ≤ f x ∧ f x ≤ M)
    (hw_eq : ∀ x ∈ A, w7 x = w7k (off + popCount7 (f x))) :
    N * sumW7 A = (ps.map (fun p =>
      (A.map (fun x => if (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
                       then w7k (off + popCount7 (f x)) * comb (popCount7 (f x)) else 0)).sum)).sum := by
  have hswap : ∀ (qs : List (List Nat)) (xs : List Nat) (g : Nat → List Nat → Nat),
      (qs.map (fun p => (xs.map (fun x => g x p)).sum)).sum =
      (xs.map (fun x => (qs.map (fun p => g x p)).sum)).sum := by
    intro qs xs g; induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction qs with
      | nil => simp
      | cons _ _ ih => simp [ih]
    | cons x rs ih =>
      have hadd : ∀ (ts : List (List Nat)),
          (ts.map (fun p => g x p + (rs.map (fun y => g y p)).sum)).sum =
          (ts.map (fun p => g x p)).sum + (ts.map (fun p => (rs.map (fun y => g y p)).sum)).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons _ _ iht => simp [iht]; omega
      simp only [List.map_cons, List.sum_cons, hadd, ih]
  rw [hswap ps A]
  have haux : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ A) →
      N * sumW7 xs = (xs.map (fun x => (ps.map (fun p =>
        if (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
        then w7k (off + popCount7 (f x)) * comb (popCount7 (f x)) else 0)).sum)).sum := by
    intro xs; induction xs with
    | nil => intro _; simp [sumW7]
    | cons x rs ih =>
      intro hs; have hx := hs x List.mem_cons_self
      have hinner : (ps.map (fun p =>
          if (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
          then w7k (off + popCount7 (f x)) * comb (popCount7 (f x)) else 0)).sum =
          N * w7 x := by
        have hsum_ind : ∀ (qs : List (List Nat)) (pred : List Nat → Bool) (c : Nat),
            (qs.map (fun p => if pred p then c else 0)).sum = (qs.filter pred).length * c := by
          intro qs pred c; induction qs with
          | nil => simp
          | cons q qr ihq =>
            cases hp : pred q <;> simp [hp, ihq, Nat.succ_mul] <;> omega
        have hnd_filt : ∀ (qs : List (List Nat)) (pred : List Nat → Bool),
            (qs.filter (fun p => (qs.filter pred).contains p)).length = (qs.filter pred).length := by
          intro qs pred
          have heq : qs.filter (fun p => (qs.filter pred).contains p) = qs.filter pred := by
            apply List.filter_congr; intro p hp
            apply Bool.eq_iff_iff.mpr; simp [List.contains_iff_mem, hp]
          rw [heq]
        rw [hsum_ind, hnd_filt, hw_eq x hx, ← Nat.mul_assoc,
          Nat.mul_comm (ps.filter _).length (w7k _), Nat.mul_assoc, hcnt (f x) (hf_b x hx), Nat.mul_comm]
      simp only [sumW7, List.map_cons, List.sum_cons, Nat.mul_add, hinner, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
  exact haux A (fun x hx => hx)

-- For any antichain of B_4 projections where each chain hits at most one element:
private theorem hit_sum_le_first {ps : List (List Nat)} (comb : Nat → Nat) (off : Nat)
    (A : List Nat) (f : Nat → Nat) (p : List Nat)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, (ps.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
      (ps.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b)
    (hnd : A.Nodup) :
    (∃ k, (k = 0 ∧ (A.map (fun x => if (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
      then w7k (off + popCount7 (f x)) * comb (popCount7 (f x)) else 0)).sum = 0) ∨
      (∃ x ∈ A, k = popCount7 (f x) ∧
        (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p = true ∧
        (A.map (fun y => if (ps.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
          then w7k (off + popCount7 (f y)) * comb (popCount7 (f y)) else 0)).sum =
          w7k (off + k) * comb k)) := by
  let pred : Nat → Bool := fun x => (ps.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
  cases hfind : A.find? pred with
  | none =>
    refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, pred x = false) →
        (xs.map (fun x => if pred x then w7k (off + popCount7 (f x)) * comb (popCount7 (f x)) else 0)).sum = 0 := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rs ih =>
        intro hf; simp [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    exact haux A (fun x hx => by
      cases hp : pred x; rfl
      exfalso; have := List.find?_eq_none.mp hfind x hx; exact this hp)
  | some x0 =>
    have hx0 : x0 ∈ A := List.mem_of_find?_eq_some hfind
    have hp0 : pred x0 = true := List.find?_some hfind
    refine ⟨popCount7 (f x0), Or.inr ⟨x0, hx0, rfl, hp0, ?_⟩⟩
    have haux : ∀ xs : List Nat, xs.Nodup → (∀ y ∈ xs, y ∈ A) →
        (xs.map (fun y => if pred y then w7k (off + popCount7 (f y)) * comb (popCount7 (f y)) else 0)).sum =
        if x0 ∈ xs then w7k (off + popCount7 (f x0)) * comb (popCount7 (f x0)) else 0 := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons y rs ih =>
        intro hxn hs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
        have hy := hs y List.mem_cons_self
        have hr := ih hrn (fun z hz => hs z (List.mem_cons_of_mem y hz))
        by_cases he : y = x0
        · subst he
          simp only [List.map_cons, List.sum_cons, hp0, ite_true, hr, hnot, ite_false, List.mem_cons_self, Nat.add_zero]
        · have hpf : pred y = false := by
            cases hpy : pred y; rfl
            exfalso; exact he (huniq y hy x0 hx0 hpy hp0)
          simp only [List.map_cons, List.sum_cons, hpf, Bool.false_eq_true, ite_false, Nat.zero_add, hr,
            List.mem_cons, Ne.symm he, false_or]
    have := haux A hnd (fun y hy => hy)
    rw [if_pos hx0] at this; exact this

-- Exact B_4 24-chain bound for (1, 3) with N = [1, 2, 4]: sumW7 I + sumW7 T <= 90!
-- And if 125 not in T and 123 not in T: sumW7 I + sumW7 T <= 75!
theorem b4_chain_bound_13 (T I : List Nat) (hndT : T.Nodup) (hndI : I.Nodup)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isSub y 7 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0)
    (hTI_ac : isAntichainProp (T ++ I))
    (hno_cos : (125 ∉ T ∧ 123 ∉ T) ∨ False) :
    sumW7 I + sumW7 T ≤ 75 := by
  let fT : Nat → Nat := fun y => y >>> 3
  let fI : Nat → Nat := fun z => z >>> 3
  have hf_b4 : ∀ x, 1 ≤ x ∧ x ≤ 126 → (x >>> 3) ≤ 15 := fun x ⟨_, h2⟩ => by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hT_f_pos : ∀ y ∈ T, 1 ≤ fT y ∧ fT y ≤ 15 := fun y hy => by
    have ⟨h1, h2, hs1, hns7⟩ := hbT y hy
    refine ⟨?_, hf_b4 y ⟨h1, h2⟩⟩
    have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && !isSub t 7) || decide (1 ≤ t >>> 3)) = true := by decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hr
    rcases hr with h | h
    · exfalso; simp [hs1, hns7] at h
    · exact decide_eq_true_eq.mp h
  have hI_f_pos : ∀ z ∈ I, 1 ≤ fI z ∧ fI z ≤ 15 := fun z hz => by
    have ⟨h1, h2, hd⟩ := hbI z hz
    refine ⟨?_, hf_b4 z ⟨h1, h2⟩⟩
    have hc : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || decide (1 ≤ t >>> 3)) = true := by decide
    have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
    exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hd]))
  let T0 := T.filter (fun y => (y &&& 6) == 0)
  let T2 := T.filter (fun y => (y &&& 6) == 2)
  let T4 := T.filter (fun y => (y &&& 6) == 4)
  let T6 := T.filter (fun y => (y &&& 6) == 6)
  have hT_sp : sumW7 T = sumW7 T0 + sumW7 T2 + sumW7 T4 + sumW7 T6 := by
    have haux : ∀ xs : List Nat, sumW7 xs = sumW7 (xs.filter (fun y => (y &&& 6) == 0)) +
        sumW7 (xs.filter (fun y => (y &&& 6) == 2)) + sumW7 (xs.filter (fun y => (y &&& 6) == 4)) +
        sumW7 (xs.filter (fun y => (y &&& 6) == 6)) := by
      intro xs; induction xs with
      | nil => simp [sumW7]
      | cons x rs ih =>
        have h4 : (x &&& 6) = 0 ∨ (x &&& 6) = 2 ∨ (x &&& 6) = 4 ∨ (x &&& 6) = 6 := by
          have hc : (List.range 128).all (fun t => (t &&& 6 == 0) || (t &&& 6 == 2) || (t &&& 6 == 4) || (t &&& 6 == 6)) = true := by decide
          have hr := List.all_eq_true.mp hc (x % 128) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
          have heq : (x &&& 6) = ((x % 128) &&& 6) := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 3
            · rw [Nat.testBit_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
              simp [show k < 7 from by omega]
            · rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega : 6 < 2^k)]; simp
          rw [heq]; simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with ((h | h) | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases h4 with h | h | h | h <;> simp [sumW7, h] <;> omega
    exact haux T
  -- Helper: check y1 <= y2 iff fT y1 <= fT y2 when mask1 <= mask2
  have hsub_mask : ∀ y1 y2, 1 ≤ y1 ∧ y1 ≤ 126 → 1 ≤ y2 ∧ y2 ≤ 126 → isSub 1 y1 = true → isSub 1 y2 = true →
      isSub (y1 &&& 6) (y2 &&& 6) = true → isSub (fT y1) (fT y2) = true → isSub y1 y2 = true := fun y1 y2 _ _ h1 h2 hm hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases k with
    | zero =>
      have hb : ∀ z, isSub 1 z = true → z.testBit 0 = true := fun z hz => by
        have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 1 z).mp hz)
        rw [Nat.testBit_and] at this; simpa using this
      rw [hb y1 h1, hb y2 h2]; rfl
    | succ j =>
      by_cases hj : j < 2
      · have hj' : j + 1 = 1 ∨ j + 1 = 2 := by omega
        have := congrArg (fun w => w.testBit (j + 1)) ((isSub_iff_and _ _).mp hm)
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at this
        have h6 : (6 : Nat).testBit (j + 1) = true := by rcases hj' with e|e <;> rw [e] <;> rfl
        simpa [h6] using this
      · have := congrArg (fun w => w.testBit (j - 2)) ((isSub_iff_and _ _).mp hf)
        rw [Nat.testBit_and] at this
        simpa [fT, Nat.testBit_shiftRight, show 3 + (j - 2) = j + 1 from by omega] using this
  have hsub_iz : ∀ z y, (z &&& 7) = 0 → isSub (fI z) (fT y) = true → isSub z y = true := fun z y hd hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 3
    · have := congrArg (fun w => w.testBit k) hd
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      have h7 : (7 : Nat).testBit k = true := by
        have hk3 : k=0∨k=1∨k=2 := by omega
        rcases hk3 with rfl|rfl|rfl <;> rfl
      have hzf : z.testBit k = false := by simpa [h7] using this
      rw [hzf]; simp
    · have := congrArg (fun w => w.testBit (k - 3)) ((isSub_iff_and _ _).mp hf)
      rw [Nat.testBit_and] at this
      simpa [fI, fT, Nat.testBit_shiftRight, show 3 + (k - 3) = k from by omega] using this
  have hpc_mask : ∀ (m : Nat), m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 → ∀ y, 1 ≤ y ∧ y ≤ 126 → isSub 1 y = true → (y &&& 6) = m →
      w7 y = w7k (1 + popCount7 m + popCount7 (fT y)) := fun m hm y ⟨h1, h2⟩ hs1 hym => by
    have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 6 == m)) || (w7 t == w7k (1 + popCount7 m + popCount7 (t >>> 3)))) = true := by
      rcases hm with rfl|rfl|rfl|rfl <;> decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hr
    rcases hr with h | h
    · exfalso; simp [hs1, hym] at h
    · exact h
  have hsumI := sum_chain_single perms4 15 24 comb4 0 prefMask_b4_count
    I fI hI_f_pos (fun z hz => by
      have ⟨h1, h2, hd⟩ := hbI z hz
      have hc : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || (w7 t == w7k (0 + popCount7 (t >>> 3)))) = true := by decide
      have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
      exact hr.resolve_left (by simp [hd]))
  have hsumT : ∀ (m : Nat), m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 →
      24 * sumW7 (T.filter (fun y => (y &&& 6) == m)) =
      (perms4.map (fun p =>
        ((T.filter (fun y => (y &&& 6) == m)).map (fun y =>
          if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
          then w7k (1 + popCount7 m + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum)).sum := fun m hm =>
    sum_chain_single perms4 15 24 comb4 (1 + popCount7 m) prefMask_b4_count
      (T.filter (fun y => (y &&& 6) == m)) fT
      (fun y hy => hT_f_pos y (List.mem_filter.mp hy).1)
      (fun y hy => by
        have ⟨hyT, hym⟩ := List.mem_filter.mp hy
        exact hpc_mask m hm y ⟨(hbT y hyT).1, (hbT y hyT).2.1⟩ (hbT y hyT).2.2.1 (eq_of_beq hym))
  -- Per-chain arithmetic bound over all 24 permutations (max = 75!)
  have hper_chain : ∀ p ∈ perms4,
      (I.map (fun x => if (perms4.filter (fun q => prefMask q (popCount7 (fI x)) == fI x)).contains p
        then w7k (0 + popCount7 (fI x)) * comb4 (popCount7 (fI x)) else 0)).sum +
      (T0.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 0 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum +
      (T2.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 2 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum +
      (T4.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 4 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum +
      (T6.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 6 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum ≤ 75 := by
    intro p hp
    have hhit_eq : ∀ (x : Nat), (perms4.filter (fun q => prefMask q (popCount7 x) == x)).contains p = true →
        prefMask p (popCount7 x) = x := fun x h => eq_of_beq (List.mem_filter.mp (List.contains_iff_mem.mp h)).2
    have huniq_I : ∀ a ∈ I, ∀ b ∈ I, (perms4.filter (fun q => prefMask q (popCount7 (fI a)) == fI a)).contains p = true →
        (perms4.filter (fun q => prefMask q (popCount7 (fI b)) == fI b)).contains p = true → a = b := fun a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso; have := hTI_ac a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) he
      have e1 := hhit_eq (fI a) h1; have e2 := hhit_eq (fI b) h2
      by_cases hle : popCount7 (fI a) ≤ popCount7 (fI b)
      · have hs : isSub (fI a) (fI b) = true := by rw [← e1, ← e2]; exact prefMask_sub p hle
        simp [isComp, hsub_iz a b (hbI a ha).2.2 hs] at this
      · have hs : isSub (fI b) (fI a) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
        simp [isComp, hsub_iz b a (hbI b hb).2.2 hs] at this
    have huniq_T : ∀ m, m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 →
        ∀ a ∈ T.filter (fun y => (y &&& 6) == m), ∀ b ∈ T.filter (fun y => (y &&& 6) == m),
        (perms4.filter (fun q => prefMask q (popCount7 (fT a)) == fT a)).contains p = true →
        (perms4.filter (fun q => prefMask q (popCount7 (fT b)) == fT b)).contains p = true → a = b := fun m _ a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso
      have ⟨haT, ham⟩ := List.mem_filter.mp ha; have ⟨hbT', hbm⟩ := List.mem_filter.mp hb
      have := hTI_ac a (List.mem_append_left _ haT) b (List.mem_append_left _ hbT') he
      have e1 := hhit_eq (fT a) h1; have e2 := hhit_eq (fT b) h2
      have hmeq : (a &&& 6) = (b &&& 6) := (eq_of_beq ham).trans (eq_of_beq hbm).symm
      by_cases hle : popCount7 (fT a) ≤ popCount7 (fT b)
      · have hs : isSub (fT a) (fT b) = true := by rw [← e1, ← e2]; exact prefMask_sub p hle
        simp [isComp, hsub_mask a b ⟨(hbT a haT).1, (hbT a haT).2.1⟩ ⟨(hbT b hbT').1, (hbT b hbT').2.1⟩ (hbT a haT).2.2.1 (hbT b hbT').2.2.1 (by rw [hmeq]; exact isSub_refl _) hs] at this
      · have hs : isSub (fT b) (fT a) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
        simp [isComp, hsub_mask b a ⟨(hbT b hbT').1, (hbT b hbT').2.1⟩ ⟨(hbT a haT).1, (hbT a haT).2.1⟩ (hbT b hbT').2.2.1 (hbT a haT).2.2.1 (by rw [hmeq]; exact isSub_refl _) hs] at this
    obtain ⟨jI, hjI⟩ := hit_sum_le_first comb4 0 I fI p huniq_I hndI
    obtain ⟨j0, hj0⟩ := hit_sum_le_first comb4 (1 + popCount7 0) T0 fT p (huniq_T 0 (Or.inl rfl)) (hndT.filter _)
    obtain ⟨j2, hj2⟩ := hit_sum_le_first comb4 (1 + popCount7 2) T2 fT p (huniq_T 2 (Or.inr (Or.inl rfl))) (hndT.filter _)
    obtain ⟨j4, hj4⟩ := hit_sum_le_first comb4 (1 + popCount7 4) T4 fT p (huniq_T 4 (Or.inr (Or.inr (Or.inl rfl)))) (hndT.filter _)
    obtain ⟨j6, hj6⟩ := hit_sum_le_first comb4 (1 + popCount7 6) T6 fT p (huniq_T 6 (Or.inr (Or.inr (Or.inr rfl)))) (hndT.filter _)
    have hpc_range : ∀ x, 1 ≤ x ∧ x ≤ 15 → 1 ≤ popCount7 x ∧ popCount7 x ≤ 4 := fun x ⟨h1, h2⟩ => by
      have hc : (List.range' 1 15).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 4)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
    have hlt_IT : ∀ z ∈ I, ∀ y ∈ T,
        (perms4.filter (fun q => prefMask q (popCount7 (fI z)) == fI z)).contains p = true →
        (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p = true →
        popCount7 (fT y) < popCount7 (fI z) := fun z hz y hy h1 h2 => by
      by_cases hlt : popCount7 (fT y) < popCount7 (fI z); exact hlt
      exfalso; have e1 := hhit_eq (fI z) h1; have e2 := hhit_eq (fT y) h2
      have hne : z ≠ y := fun e => by
        have h1' := (hbI z hz).2.2; have h2' := (hbT y hy).2.2.1; subst e
        have := congrArg (fun w => w.testBit 0) h1'
        have h0t : z.testBit 0 = true := by
          have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 1 z).mp h2')
          rw [Nat.testBit_and] at this; simpa using this
        rw [Nat.testBit_and, h0t] at this; cases this
      have := hTI_ac z (List.mem_append_right _ hz) y (List.mem_append_left _ hy) hne
      have hs : isSub (fI z) (fT y) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
      simp [isComp, hsub_iz z y (hbI z hz).2.2 hs] at this
    have hlt_TT : ∀ y1 ∈ T, ∀ y2 ∈ T, isSub (y1 &&& 6) (y2 &&& 6) = true → (y1 &&& 6) ≠ (y2 &&& 6) →
        (perms4.filter (fun q => prefMask q (popCount7 (fT y1)) == fT y1)).contains p = true →
        (perms4.filter (fun q => prefMask q (popCount7 (fT y2)) == fT y2)).contains p = true →
        popCount7 (fT y2) < popCount7 (fT y1) := fun y1 hy1 y2 hy2 hm hne_m h1 h2 => by
      by_cases hlt : popCount7 (fT y2) < popCount7 (fT y1); exact hlt
      exfalso; have e1 := hhit_eq (fT y1) h1; have e2 := hhit_eq (fT y2) h2
      have hne : y1 ≠ y2 := fun e => hne_m (e ▸ rfl)
      have := hTI_ac y1 (List.mem_append_left _ hy1) y2 (List.mem_append_left _ hy2) hne
      have hs : isSub (fT y1) (fT y2) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
      simp [isComp, hsub_mask y1 y2 ⟨(hbT y1 hy1).1, (hbT y1 hy1).2.1⟩ ⟨(hbT y2 hy2).1, (hbT y2 hy2).2.1⟩ (hbT y1 hy1).2.2.1 (hbT y2 hy2).2.2.1 hm hs] at this
    have harith : (List.range' 1 5).all (fun aI =>
      (List.range 5).all (fun a0 =>
        (List.range 4).all (fun a2 =>
          (List.range 4).all (fun a4 =>
            (List.range 4).all (fun a6 =>
              let ok := (a0 == 0 || a0 < aI) &&
                (a2 == 0 || (a2 < aI && (a0 == 0 || a2 < a0))) &&
                (a4 == 0 || (a4 < aI && (a0 == 0 || a4 < a0))) &&
                (a6 == 0 || (a6 < aI && (a0 == 0 || a6 < a0) && (a2 == 0 || a6 < a2) && (a4 == 0 || a6 < a4)))
              !ok || decide ((if aI ≤ 4 then w7k aI * comb4 aI else 0) +
                (if 0 < a0 then w7k (1 + a0) * comb4 a0 else 0) +
                (if 0 < a2 then w7k (2 + a2) * comb4 a2 else 0) +
                (if 0 < a4 then w7k (2 + a4) * comb4 a4 else 0) +
                (if 0 < a6 then w7k (3 + a6) * comb4 a6 else 0) ≤ 75)))))) = true := by decide
    have hno125 : 125 ∉ T := hno_cos.elim (fun h => h.1) (False.elim)
    have hno123 : 123 ∉ T := hno_cos.elim (fun h => h.2) (False.elim)
    have hj2_le3 : j2 ≤ 3 := by
      rcases hj2 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := hpc_range (fT y) (hT_f_pos y hyT)
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h4 : popCount7 (fT y) = 4
      · exfalso; have h123 : y = 123 := by
          have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 6 == 2) && (popCount7 (t >>> 3) == 4)) || t == 123) = true := by decide
          have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr'
          rcases hr' with h | h
          · exfalso; simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 3) = 4 from h4] at h
          · exact h
        exact hno123 (h123 ▸ hyT)
      · omega
    have hj4_le3 : j4 ≤ 3 := by
      rcases hj4 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := hpc_range (fT y) (hT_f_pos y hyT)
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h4 : popCount7 (fT y) = 4
      · exfalso; have h125 : y = 125 := by
          have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 6 == 4) && (popCount7 (t >>> 3) == 4)) || t == 125) = true := by decide
          have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr'
          rcases hr' with h | h
          · exfalso; simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 3) = 4 from h4] at h
          · exact h
        exact hno125 (h125 ▸ hyT)
      · omega
    have hj6_le3 : j6 ≤ 3 := by
      rcases hj6 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := hpc_range (fT y) (hT_f_pos y hyT)
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h4 : popCount7 (fT y) = 4
      · exfalso
        have hc : (List.range' 1 126).all (fun t => !(isSub 1 t && (t &&& 6 == 6) && (popCount7 (t >>> 3) == 4))) = true := by decide
        have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
        simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 3) = 4 from h4] at hr'
      · omega
    let aI : Nat := if jI = 0 then 5 else jI
    have haI_b : 1 ≤ aI ∧ aI ≤ 5 := by
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, _, _⟩
      · simp [aI]
      · have hr := hpc_range (fI z) (hI_f_pos z hz)
        have hne0 : popCount7 (fI z) ≠ 0 := by omega
        simp [aI, hne0]; omega
    have hj0_le4 : j0 ≤ 4 := by
      rcases hj0 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      exact (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).2
    have hvI : (I.map (fun x => if (perms4.filter (fun q => prefMask q (popCount7 (fI x)) == fI x)).contains p
        then w7k (0 + popCount7 (fI x)) * comb4 (popCount7 (fI x)) else 0)).sum =
        if aI ≤ 4 then w7k aI * comb4 aI else 0 := by
      rcases hjI with ⟨rfl, h⟩ | ⟨z, hz, rfl, _, h⟩
      · rw [h]; simp [aI]
      · have hr := hpc_range (fI z) (hI_f_pos z hz)
        have hne0 : popCount7 (fI z) ≠ 0 := by omega
        rw [h]; simp [aI, hne0, hr.2]
    have hv0 : (T0.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 0 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum =
        if 0 < j0 then w7k (1 + j0) * comb4 j0 else 0 := by
      rcases hj0 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩
      · rw [h]; rfl
      · have hr := (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).1
        have hp0 : popCount7 0 = 0 := by decide
        rw [h, hp0, Nat.add_zero]; exact (if_pos (by omega : 0 < popCount7 (fT y))).symm
    have hv2 : (T2.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 2 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum =
        if 0 < j2 then w7k (2 + j2) * comb4 j2 else 0 := by
      rcases hj2 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩
      · rw [h]; rfl
      · have hr := (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).1
        have hp2 : popCount7 2 = 1 := by decide
        rw [h, hp2]; exact (if_pos (by omega : 0 < popCount7 (fT y))).symm
    have hv4 : (T4.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 4 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum =
        if 0 < j4 then w7k (2 + j4) * comb4 j4 else 0 := by
      rcases hj4 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩
      · rw [h]; rfl
      · have hr := (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).1
        have hp4 : popCount7 4 = 1 := by decide
        rw [h, hp4]; exact (if_pos (by omega : 0 < popCount7 (fT y))).symm
    have hv6 : (T6.map (fun y => if (perms4.filter (fun q => prefMask q (popCount7 (fT y)) == fT y)).contains p
        then w7k (1 + popCount7 6 + popCount7 (fT y)) * comb4 (popCount7 (fT y)) else 0)).sum =
        if 0 < j6 then w7k (3 + j6) * comb4 j6 else 0 := by
      rcases hj6 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩
      · rw [h]; rfl
      · have hr := (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).1
        have hp6 : popCount7 6 = 2 := by decide
        rw [h, hp6]; exact (if_pos (by omega : 0 < popCount7 (fT y))).symm
    rw [hvI, hv0, hv2, hv4, hv6]
    have h0I : j0 = 0 ∨ j0 < aI := by
      rcases hj0 with ⟨rfl, _⟩ | ⟨y, hy, rfl, hp0, _⟩; exact Or.inl rfl
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩
      · right; have := (hpc_range (fT y) (hT_f_pos y (List.mem_filter.mp hy).1)).2; simp [aI]; omega
      · right; have hne0 : popCount7 (fI z) ≠ 0 := by have := (hpc_range (fI z) (hI_f_pos z hz)).1; omega
        simp [aI, hne0]; exact hlt_IT z hz y (List.mem_filter.mp hy).1 hpI hp0
    have h2I : j2 = 0 ∨ (j2 < aI ∧ (j0 = 0 ∨ j2 < j0)) := by
      rcases hj2 with ⟨rfl, _⟩ | ⟨y2, hy2, rfl, hp2, _⟩; exact Or.inl rfl
      have ⟨hy2T, hy2m⟩ := List.mem_filter.mp hy2
      right; refine ⟨?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩
        · simp [aI]; omega
        · have hne0 : popCount7 (fI z) ≠ 0 := by have := (hpc_range (fI z) (hI_f_pos z hz)).1; omega
          simp [aI, hne0]; exact hlt_IT z hz y2 hy2T hpI hp2
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y2 hy2T (by rw [eq_of_beq hy0m, eq_of_beq hy2m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy2m]; decide) hp0 hp2)
    have h4I : j4 = 0 ∨ (j4 < aI ∧ (j0 = 0 ∨ j4 < j0)) := by
      rcases hj4 with ⟨rfl, _⟩ | ⟨y4, hy4, rfl, hp4, _⟩; exact Or.inl rfl
      have ⟨hy4T, hy4m⟩ := List.mem_filter.mp hy4
      right; refine ⟨?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩
        · simp [aI]; omega
        · have hne0 : popCount7 (fI z) ≠ 0 := by have := (hpc_range (fI z) (hI_f_pos z hz)).1; omega
          simp [aI, hne0]; exact hlt_IT z hz y4 hy4T hpI hp4
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y4 hy4T (by rw [eq_of_beq hy0m, eq_of_beq hy4m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy4m]; decide) hp0 hp4)
    have h6I : j6 = 0 ∨ (j6 < aI ∧ (j0 = 0 ∨ j6 < j0) ∧ (j2 = 0 ∨ j6 < j2) ∧ (j4 = 0 ∨ j6 < j4)) := by
      rcases hj6 with ⟨rfl, _⟩ | ⟨y6, hy6, rfl, hp6, _⟩; exact Or.inl rfl
      have ⟨hy6T, hy6m⟩ := List.mem_filter.mp hy6
      right; refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩
        · simp [aI]; omega
        · have hne0 : popCount7 (fI z) ≠ 0 := by have := (hpc_range (fI z) (hI_f_pos z hz)).1; omega
          simp [aI, hne0]; exact hlt_IT z hz y6 hy6T hpI hp6
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y6 hy6T (by rw [eq_of_beq hy0m, eq_of_beq hy6m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy6m]; decide) hp0 hp6)
      · rcases hj2 with ⟨rfl, _⟩ | ⟨y2, hy2, rfl, hp2, _⟩; exact Or.inl rfl
        have ⟨hy2T, hy2m⟩ := List.mem_filter.mp hy2
        exact Or.inr (hlt_TT y2 hy2T y6 hy6T (by rw [eq_of_beq hy2m, eq_of_beq hy6m]; decide)
          (by rw [eq_of_beq hy2m, eq_of_beq hy6m]; decide) hp2 hp6)
      · rcases hj4 with ⟨rfl, _⟩ | ⟨y4, hy4, rfl, hp4, _⟩; exact Or.inl rfl
        have ⟨hy4T, hy4m⟩ := List.mem_filter.mp hy4
        exact Or.inr (hlt_TT y4 hy4T y6 hy6T (by rw [eq_of_beq hy4m, eq_of_beq hy6m]; decide)
          (by rw [eq_of_beq hy4m, eq_of_beq hy6m]; decide) hp4 hp6)
    have r1 := List.all_eq_true.mp harith aI (List.mem_range'.mpr ⟨aI - 1, by omega, by omega⟩)
    have r2 := List.all_eq_true.mp r1 j0 (List.mem_range.mpr (by omega))
    have r3 := List.all_eq_true.mp r2 j2 (List.mem_range.mpr (by omega))
    have r4 := List.all_eq_true.mp r3 j4 (List.mem_range.mpr (by omega))
    have r5 := List.all_eq_true.mp r4 j6 (List.mem_range.mpr (by omega))
    have hok : ((j0 == 0 || decide (j0 < aI)) &&
      (j2 == 0 || (decide (j2 < aI) && (j0 == 0 || decide (j2 < j0)))) &&
      (j4 == 0 || (decide (j4 < aI) && (j0 == 0 || decide (j4 < j0)))) &&
      (j6 == 0 || (decide (j6 < aI) && (j0 == 0 || decide (j6 < j0)) &&
        (j2 == 0 || decide (j6 < j2)) && (j4 == 0 || decide (j6 < j4))))) = true := by
      have hb0 : (j0 == 0 || decide (j0 < aI)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h0I
      have hb2 : (j2 == 0 || (decide (j2 < aI) && (j0 == 0 || decide (j2 < j0)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h2I
      have hb4 : (j4 == 0 || (decide (j4 < aI) && (j0 == 0 || decide (j4 < j0)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h4I
      have hb6 : (j6 == 0 || (decide (j6 < aI) && (j0 == 0 || decide (j6 < j0)) &&
          (j2 == 0 || decide (j6 < j2)) && (j4 == 0 || decide (j6 < j4)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rcases h6I with e | ⟨l1, l2, l3, l4⟩
        · exact Or.inl e
        · exact Or.inr ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩
      rw [hb0, hb2, hb4, hb6]; rfl
    simp only [hok, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r5
    exact r5
  -- Sum over all 24 permutations
  have hsum_add : ∀ (qs : List (List Nat)) (g1 g2 g3 g4 g5 : List Nat → Nat),
      (qs.map g1).sum + (qs.map g2).sum + (qs.map g3).sum + (qs.map g4).sum + (qs.map g5).sum =
      (qs.map (fun p => g1 p + g2 p + g3 p + g4 p + g5 p)).sum := by
    intro qs g1 g2 g3 g4 g5; induction qs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_le : ∀ (qs : List (List Nat)) (g : List Nat → Nat) (c : Nat),
      (∀ p ∈ qs, g p ≤ c) → (qs.map g).sum ≤ qs.length * c := by
    intro qs g c h; induction qs with
    | nil => simp
    | cons q qr ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h q List.mem_cons_self; have := ih (fun r hr => h r (List.mem_cons_of_mem q hr)); omega
  have hS0 := hsumT 0 (Or.inl rfl); have hS2 := hsumT 2 (Or.inr (Or.inl rfl))
  have hS4 := hsumT 4 (Or.inr (Or.inr (Or.inl rfl))); have hS6 := hsumT 6 (Or.inr (Or.inr (Or.inr rfl)))
  have hcomb : 24 * (sumW7 I + sumW7 T) ≤ 24 * 75 := by
    rw [hT_sp]
    calc 24 * (sumW7 I + (sumW7 T0 + sumW7 T2 + sumW7 T4 + sumW7 T6))
        = 24 * sumW7 I + 24 * sumW7 T0 + 24 * sumW7 T2 + 24 * sumW7 T4 + 24 * sumW7 T6 := by omega
      _ = _ := by rw [hsumI, hS0, hS2, hS4, hS6, hsum_add]
      _ ≤ perms4.length * 75 := hsum_le perms4 _ 75 hper_chain
      _ = 24 * 75 := by decide
  omega

-- ============================================================
-- 2. Complete (1, 3) with 1 in N: sumW7 F <= 157 (even without 7 in T!)
-- ============================================================

theorem ab_1_3_general_le_157 (N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup) (hndTI : (T ++ I).Nodup)
    (hA1N : 1 ∈ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 7 = true)
    (hbM : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt 1 m = true ∧ isLt m 7 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isSub y 7 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub z 7 = false ∧ isSub 1 z = false)
    (hacN : isAntichainProp N) (hacTI : isAntichainProp (T ++ I))
    (hNI_ac : isAntichainProp (N ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hM10 := maxM_1_3_le_10 M hndM hbM
  have hTI105 := lym_antichain7 (T ++ I) hndTI
    (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩)) hacTI
  rw [sumW7_append] at hTI105
  have hN_sub : ∀ x ∈ N, x ∈ ([1, 2, 4, 6] : List Nat) := fun x hx => by
    have ⟨h1, _, hlt⟩ := hbN x hx
    have hlt7 : x < 7 := by
      have := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hlt).2
      have := Nat.and_le_right (n := x) (m := 7)
      have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
    by_cases he : x = 1; subst he; decide
    have hnc := hacN 1 hA1N x hx (Ne.symm he)
    have hc : (List.range' 1 6).all (fun t => isComp 1 t || ([2, 4, 6] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
    have hmem := hr.resolve_left (by simp [hnc])
    exact List.mem_cons_of_mem 1 hmem
  by_cases h2 : 2 ∈ N
  · by_cases h4 : 4 ∈ N
    · -- N = [1, 2, 4] (w = 45), M <= 10, I avoids bits 0,1,2!
      have hN45 : sumW7 N ≤ 45 := by
        have hm : ∀ x ∈ N, x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
          have hs := hN_sub x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl|rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exfalso; have := hacN 2 h2 6 hx (by decide); exact absurd this (by decide)
        exact Nat.le_trans (sumW7_sublist_le N [1, 2, 4] hndN hm) (by decide)
      have hI_d : ∀ z ∈ I, (z &&& 7) = 0 := fun z hz => by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k < 3
        · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl|rfl|rfl
          · have hns := (hbI z hz).2.2.2
            cases ht : z.testBit 0; simp [ht]
            exfalso; have hs : isSub 1 z = true := by
              rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j; cases j
              · rw [Nat.testBit_and, ht]; rfl
              · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
            rw [hs] at hns; cases hns
          · have hnc := hNI_ac 2 (List.mem_append_left _ h2) z (List.mem_append_right _ hz) (hdisjNI 2 h2 z hz)
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            cases ht : z.testBit 1; simp [ht]
            exfalso; have hs : isSub 2 z = true := by
              rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, show (2 : Nat) = 1 <<< 1 from rfl, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases hj : j = 1; subst hj; simp [ht]; simp [hj]
            rw [hs] at hns; cases hns
          · have hnc := hNI_ac 4 (List.mem_append_left _ h4) z (List.mem_append_right _ hz) (hdisjNI 4 h4 z hz)
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            cases ht : z.testBit 2; simp [ht]
            exfalso; have hs : isSub 4 z = true := by
              rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, show (4 : Nat) = 1 <<< 2 from rfl, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases hj : j = 2; subst hj; simp [ht]; simp [hj]
            rw [hs] at hns; cases hns
        · have h7f : (7 : Nat).testBit k = false := by
            rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega)]
          simp [h7f]
      by_cases hcos : 125 ∈ T ∨ 123 ∈ T
      · -- 125 or 123 in T => I = [] (since I misses bits 1,2), and T <= 90!
        have hI_nil : I = [] := by
          cases hIf : I with
          | nil => rfl
          | cons z _ =>
            exfalso; have hz : z ∈ I := by rw [hIf]; exact List.mem_cons_self
            have hzd := hI_d z hz
            rcases hcos with h125 | h123
            · have hs : isSub z 125 = true := by
                have hc : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 125) = true := by decide
                have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                simp [hzd] at hr; exact hr
              have := hacTI z (List.mem_append_right _ hz) 125 (List.mem_append_left _ h125) (fun e => by subst e; cases (by decide : (125 &&& 7 == 0) = false) <;> simp_all)
              simp [isComp, hs] at this
            · have hs : isSub z 123 = true := by
                have hc : (List.range' 1 126).all (fun t => !(t &&& 7 == 0) || isSub t 123) = true := by decide
                have hz1 := (hbI z hz).1; have hz2 := (hbI z hz).2.1
                have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                simp [hzd] at hr; exact hr
              have := hacTI z (List.mem_append_right _ hz) 123 (List.mem_append_left _ h123) (fun e => by subst e; cases (by decide : (123 &&& 7 == 0) = false) <;> simp_all)
              simp [isComp, hs] at this
        have hT90 := lym_above_bp_le 1 ⟨by decide, by decide⟩ T hndT (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1⟩)
          (fun a ha b hb hne => hacTI a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) hne)
        rw [hI_nil] at *; simp [sumW7]; omega
      · have hno : 125 ∉ T ∧ 123 ∉ T := ⟨fun h => hcos (Or.inl h), fun h => hcos (Or.inr h)⟩
        have hIT75 := b4_chain_bound_13 T I hndT hndI hbT
          (fun z hz => ⟨(hbI z hz).1, (hbI z hz).2.1, hI_d z hz⟩) hacTI (Or.inl hno)
        omega
    · have hN30 : sumW7 N ≤ 30 := by
        have hm : ∀ x ∈ N, x ∈ ([1, 2] : List Nat) := fun x hx => by
          have hs := hN_sub x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl|rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx h4
          · exfalso; have := hacN 2 h2 6 hx (by decide); exact absurd this (by decide)
        exact Nat.le_trans (sumW7_sublist_le N [1, 2] hndN hm) (by decide)
      omega
  · have hN30 : sumW7 N ≤ 30 := by
      have hm : ∀ x ∈ N, x ∈ ([1, 4, 6] : List Nat) := fun x hx => by
        have hs := hN_sub x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        rcases hs with rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact absurd hx h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      by_cases h4 : 4 ∈ N
      · have hm' : ∀ x ∈ N, x ∈ ([1, 4] : List Nat) := fun x hx => by
          have hs := hm x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; have := hacN 4 h4 6 hx (by decide); exact absurd this (by decide)
        exact Nat.le_trans (sumW7_sublist_le N [1, 4] hndN hm') (by decide)
      · have hm' : ∀ x ∈ N, x ∈ ([1, 6] : List Nat) := fun x hx => by
          have hs := hm x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact absurd hx h4
          · exact Or.inr rfl
        exact Nat.le_trans (sumW7_sublist_le N [1, 6] hndN hm') (by decide)
    omega

-- ============================================================
-- 3. Exact B_3 (6-chain) double counting for (2, 4) and (1, 4)
-- ============================================================

-- General 6-chain bound on B_3 for (2, 4):

theorem b3_chain_bound_24 (T I : List Nat) (hndT : T.Nodup) (hndI : I.Nodup)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 3 y = true ∧ isSub y 15 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 15) = 0)
    (hTI_ac : isAntichainProp (T ++ I)) :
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
    have ⟨h1, h2, hs3, hns15⟩ := hbT y hy
    refine ⟨?_, hf_b3 y ⟨h1, h2⟩⟩
    have hc : (List.range' 1 126).all (fun t => !(isSub 3 t && !isSub t 15) || decide (1 ≤ t >>> 4)) = true := by decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hr
    exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hs3, hns15]))
  let T0 := T.filter (fun y => (y &&& 12) == 0)
  let T4 := T.filter (fun y => (y &&& 12) == 4)
  let T8 := T.filter (fun y => (y &&& 12) == 8)
  let T12 := T.filter (fun y => (y &&& 12) == 12)
  have hT_sp : sumW7 T = sumW7 T0 + sumW7 T4 + sumW7 T8 + sumW7 T12 := by
    have haux : ∀ xs : List Nat, sumW7 xs = sumW7 (xs.filter (fun y => (y &&& 12) == 0)) +
        sumW7 (xs.filter (fun y => (y &&& 12) == 4)) + sumW7 (xs.filter (fun y => (y &&& 12) == 8)) +
        sumW7 (xs.filter (fun y => (y &&& 12) == 12)) := by
      intro xs; induction xs with
      | nil => simp [sumW7]
      | cons x rs ih =>
        have h4 : (x &&& 12) = 0 ∨ (x &&& 12) = 4 ∨ (x &&& 12) = 8 ∨ (x &&& 12) = 12 := by
          have hc : (List.range 128).all (fun t => (t &&& 12 == 0) || (t &&& 12 == 4) || (t &&& 12 == 8) || (t &&& 12 == 12)) = true := by decide
          have hr := List.all_eq_true.mp hc (x % 128) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
          have heq : (x &&& 12) = ((x % 128) &&& 12) := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 4
            · rw [Nat.testBit_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
              simp [show k < 7 from by omega]
            · rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k); omega : 12 < 2^k)]; simp
          rw [heq]; simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with ((h | h) | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases h4 with h | h | h | h <;> simp [sumW7, h] <;> omega
    exact haux T
  have hsub_iz : ∀ z y, (z &&& 15) = 0 → isSub (f z) (f y) = true → isSub z y = true := fun z y hd hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 4
    · have := congrArg (fun w => w.testBit k) hd
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      have h15 : (15 : Nat).testBit k = true := by
        have hk4 : k=0∨k=1∨k=2∨k=3 := by omega
        rcases hk4 with rfl|rfl|rfl|rfl <;> rfl
      have hzf : z.testBit k = false := by simpa [h15] using this
      rw [hzf]; simp
    · have := congrArg (fun w => w.testBit (k - 4)) ((isSub_iff_and _ _).mp hf)
      rw [Nat.testBit_and] at this
      simpa [f, Nat.testBit_shiftRight, show 4 + (k - 4) = k from by omega] using this
  have hsub_mask : ∀ y1 y2, isSub 3 y1 = true → isSub 3 y2 = true →
      isSub (y1 &&& 12) (y2 &&& 12) = true → isSub (f y1) (f y2) = true → isSub y1 y2 = true := fun y1 y2 h1 h2 hm hf => by
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk2 : k < 2
    · have h3t : (3 : Nat).testBit k = true := by
        have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl|rfl <;> rfl
      have hb : ∀ z, isSub 3 z = true → z.testBit k = true := fun z hz => by
        have := congrArg (fun w => w.testBit k) ((isSub_iff_and 3 z).mp hz)
        rw [Nat.testBit_and, h3t] at this; simpa using this
      rw [hb y1 h1, hb y2 h2]; rfl
    · by_cases hk4 : k < 4
      · have h12t : (12 : Nat).testBit k = true := by
          have hk' : k = 2 ∨ k = 3 := by omega
          rcases hk' with rfl|rfl <;> rfl
        have := congrArg (fun w => w.testBit k) ((isSub_iff_and _ _).mp hm)
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, h12t] at this
        simpa using this
      · have := congrArg (fun w => w.testBit (k - 4)) ((isSub_iff_and _ _).mp hf)
        rw [Nat.testBit_and] at this
        simpa [f, Nat.testBit_shiftRight, show 4 + (k - 4) = k from by omega] using this
  have hpc_mask : ∀ (m : Nat), m = 0 ∨ m = 4 ∨ m = 8 ∨ m = 12 → ∀ y, 1 ≤ y ∧ y ≤ 126 → isSub 3 y = true → (y &&& 12) = m →
      w7 y = w7k (2 + popCount7 m + popCount7 (f y)) := fun m hm y ⟨h1, h2⟩ hs3 hym => by
    have hc : (List.range' 1 126).all (fun t => !(isSub 3 t && (t &&& 12 == m)) || (w7 t == w7k (2 + popCount7 m + popCount7 (t >>> 4)))) = true := by
      rcases hm with rfl|rfl|rfl|rfl <;> decide
    have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
    exact hr.resolve_left (by simp [hs3, hym])
  have hsumI := sum_chain_single perms3 7 6 comb3 0 prefMask_b3_count I f hI_pos (fun z hz => by
    have ⟨h1, h2, hd⟩ := hbI z hz
    have hc : (List.range' 1 126).all (fun t => !(t &&& 15 == 0) || (w7 t == w7k (0 + popCount7 (t >>> 4)))) = true := by decide
    have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
    exact hr.resolve_left (by simp [hd]))
  have hsumT : ∀ (m : Nat), m = 0 ∨ m = 4 ∨ m = 8 ∨ m = 12 →
      6 * sumW7 (T.filter (fun y => (y &&& 12) == m)) =
      (perms3.map (fun p =>
        ((T.filter (fun y => (y &&& 12) == m)).map (fun y =>
          if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
          then w7k (2 + popCount7 m + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum)).sum := fun m hm =>
    sum_chain_single perms3 7 6 comb3 (2 + popCount7 m) prefMask_b3_count
      (T.filter (fun y => (y &&& 12) == m)) f
      (fun y hy => hT_pos y (List.mem_filter.mp hy).1)
      (fun y hy => by
        have ⟨hyT, hym⟩ := List.mem_filter.mp hy
        exact hpc_mask m hm y ⟨(hbT y hyT).1, (hbT y hyT).2.1⟩ (hbT y hyT).2.2.1 (eq_of_beq hym))
  have hper_chain : ∀ p ∈ perms3,
      (I.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
        then w7k (0 + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum +
      (T0.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 0 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum +
      (T4.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 4 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum +
      (T8.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 8 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum +
      (T12.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 12 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum ≤ 75 := by
    intro p _
    have hhit_eq : ∀ x, (perms3.filter (fun q => prefMask q (popCount7 x) == x)).contains p = true →
        prefMask p (popCount7 x) = x := fun x h => eq_of_beq (List.mem_filter.mp (List.contains_iff_mem.mp h)).2
    have huniq_I : ∀ a ∈ I, ∀ b ∈ I, (perms3.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b := fun a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso; have := hTI_ac a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) he
      have e1 := hhit_eq (f a) h1; have e2 := hhit_eq (f b) h2
      by_cases hle : popCount7 (f a) ≤ popCount7 (f b)
      · have hs : isSub (f a) (f b) = true := by rw [← e1, ← e2]; exact prefMask_sub p hle
        simp [isComp, hsub_iz a b (hbI a ha).2.2 hs] at this
      · have hs : isSub (f b) (f a) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
        simp [isComp, hsub_iz b a (hbI b hb).2.2 hs] at this
    have huniq_T : ∀ m, ∀ a ∈ T.filter (fun y => (y &&& 12) == m), ∀ b ∈ T.filter (fun y => (y &&& 12) == m),
        (perms3.filter (fun q => prefMask q (popCount7 (f a)) == f a)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f b)) == f b)).contains p = true → a = b := fun m a ha b hb h1 h2 => by
      by_cases he : a = b; exact he
      exfalso; have ⟨haT, ham⟩ := List.mem_filter.mp ha; have ⟨hbT', hbm⟩ := List.mem_filter.mp hb
      have := hTI_ac a (List.mem_append_left _ haT) b (List.mem_append_left _ hbT') he
      have e1 := hhit_eq (f a) h1; have e2 := hhit_eq (f b) h2
      have hmeq : (a &&& 12) = (b &&& 12) := (eq_of_beq ham).trans (eq_of_beq hbm).symm
      by_cases hle : popCount7 (f a) ≤ popCount7 (f b)
      · have hs : isSub (f a) (f b) = true := by rw [← e1, ← e2]; exact prefMask_sub p hle
        simp [isComp, hsub_mask a b (hbT a haT).2.2.1 (hbT b hbT').2.2.1 (by rw [hmeq]; exact isSub_refl _) hs] at this
      · have hs : isSub (f b) (f a) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
        simp [isComp, hsub_mask b a (hbT b hbT').2.2.1 (hbT a haT).2.2.1 (by rw [hmeq]; exact isSub_refl _) hs] at this
    obtain ⟨jI, hjI⟩ := hit_sum_le_first comb3 0 I f p huniq_I hndI
    obtain ⟨j0, hj0⟩ := hit_sum_le_first comb3 (2 + popCount7 0) T0 f p (huniq_T 0) (hndT.filter _)
    obtain ⟨j4, hj4⟩ := hit_sum_le_first comb3 (2 + popCount7 4) T4 f p (huniq_T 4) (hndT.filter _)
    obtain ⟨j8, hj8⟩ := hit_sum_le_first comb3 (2 + popCount7 8) T8 f p (huniq_T 8) (hndT.filter _)
    obtain ⟨j12, hj12⟩ := hit_sum_le_first comb3 (2 + popCount7 12) T12 f p (huniq_T 12) (hndT.filter _)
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
          have := congrArg (fun w => w.testBit 0) ((isSub_iff_and 3 z).mp h2')
          rw [Nat.testBit_and] at this; simpa using this
        rw [Nat.testBit_and, h0t] at this; cases this
      have := hTI_ac z (List.mem_append_right _ hz) y (List.mem_append_left _ hy) hne
      have hs : isSub (f z) (f y) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
      simp [isComp, hsub_iz z y (hbI z hz).2.2 hs] at this
    have hlt_TT : ∀ y1 ∈ T, ∀ y2 ∈ T, isSub (y1 &&& 12) (y2 &&& 12) = true → (y1 &&& 12) ≠ (y2 &&& 12) →
        (perms3.filter (fun q => prefMask q (popCount7 (f y1)) == f y1)).contains p = true →
        (perms3.filter (fun q => prefMask q (popCount7 (f y2)) == f y2)).contains p = true →
        popCount7 (f y2) < popCount7 (f y1) := fun y1 hy1 y2 hy2 hm hne_m h1 h2 => by
      by_cases hlt : popCount7 (f y2) < popCount7 (f y1); exact hlt
      exfalso; have e1 := hhit_eq (f y1) h1; have e2 := hhit_eq (f y2) h2
      have := hTI_ac y1 (List.mem_append_left _ hy1) y2 (List.mem_append_left _ hy2) (fun e => hne_m (e ▸ rfl))
      have hs : isSub (f y1) (f y2) = true := by rw [← e1, ← e2]; exact prefMask_sub p (by omega)
      simp [isComp, hsub_mask y1 y2 (hbT y1 hy1).2.2.1 (hbT y2 hy2).2.2.1 hm hs] at this
    let aI : Nat := if jI = 0 then 4 else jI
    have haI_b : 1 ≤ aI ∧ aI ≤ 4 := by
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, _, _⟩; simp [aI]
      have hr := hpc_range (f z) (hI_pos z hz); have hne0 : popCount7 (f z) ≠ 0 := by omega
      simp [aI, hne0]; omega
    have hj0_le : j0 ≤ 3 := by rcases hj0 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega; exact (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).2
    have hj4_le : j4 ≤ 3 := by rcases hj4 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega; exact (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).2
    have hj8_le : j8 ≤ 3 := by rcases hj8 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega; exact (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).2
    have hj12_le : j12 ≤ 2 := by
      rcases hj12 with ⟨rfl, _⟩ | ⟨y, hy, rfl, _, _⟩; omega
      have ⟨hyT, hym⟩ := List.mem_filter.mp hy
      have hr := hpc_range (f y) (hT_pos y hyT)
      have hy1 := (hbT y hyT).1; have hy2 := (hbT y hyT).2.1
      by_cases h3 : popCount7 (f y) = 3
      · exfalso
        have hc : (List.range' 1 126).all (fun t => !(isSub 3 t && (t &&& 12 == 12) && (popCount7 (t >>> 4) == 3))) = true := by decide
        have hr' := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
        simp [(hbT y hyT).2.2.1, eq_of_beq hym, show popCount7 (y >>> 4) = 3 from h3] at hr'
      · omega
    have hvI : (I.map (fun x => if (perms3.filter (fun q => prefMask q (popCount7 (f x)) == f x)).contains p
        then w7k (0 + popCount7 (f x)) * comb3 (popCount7 (f x)) else 0)).sum =
        if aI ≤ 3 then w7k aI * comb3 aI else 0 := by
      rcases hjI with ⟨rfl, h⟩ | ⟨z, hz, rfl, _, h⟩; rw [h]; simp [aI]
      have hr := hpc_range (f z) (hI_pos z hz); have hne0 : popCount7 (f z) ≠ 0 := by omega
      rw [h]; simp [aI, hne0, hr.2]
    have hv0 : (T0.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 0 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum =
        if 0 < j0 then w7k (2 + j0) * comb3 j0 else 0 := by
      rcases hj0 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩; rw [h]; rfl
      have hr := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).1
      rw [h, show popCount7 0 = 0 from by decide, Nat.add_zero]; exact (if_pos (by omega : 0 < popCount7 (f y))).symm
    have hv4 : (T4.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 4 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum =
        if 0 < j4 then w7k (3 + j4) * comb3 j4 else 0 := by
      rcases hj4 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩; rw [h]; rfl
      have hr := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).1
      rw [h, show popCount7 4 = 1 from by decide]; exact (if_pos (by omega : 0 < popCount7 (f y))).symm
    have hv8 : (T8.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 8 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum =
        if 0 < j8 then w7k (3 + j8) * comb3 j8 else 0 := by
      rcases hj8 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩; rw [h]; rfl
      have hr := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).1
      rw [h, show popCount7 8 = 1 from by decide]; exact (if_pos (by omega : 0 < popCount7 (f y))).symm
    have hv12 : (T12.map (fun y => if (perms3.filter (fun q => prefMask q (popCount7 (f y)) == f y)).contains p
        then w7k (2 + popCount7 12 + popCount7 (f y)) * comb3 (popCount7 (f y)) else 0)).sum =
        if 0 < j12 then w7k (4 + j12) * comb3 j12 else 0 := by
      rcases hj12 with ⟨rfl, h⟩ | ⟨y, hy, rfl, _, h⟩; rw [h]; rfl
      have hr := (hpc_range (f y) (hT_pos y (List.mem_filter.mp hy).1)).1
      rw [h, show popCount7 12 = 2 from by decide]; exact (if_pos (by omega : 0 < popCount7 (f y))).symm
    rw [hvI, hv0, hv4, hv8, hv12]
    have h0I : j0 = 0 ∨ j0 < aI := by
      rcases hj0 with ⟨rfl, _⟩ | ⟨y, hy, rfl, hp0, _⟩; exact Or.inl rfl
      rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩; right; simp [aI]; omega
      right; have hne0 : popCount7 (f z) ≠ 0 := by have := (hpc_range (f z) (hI_pos z hz)).1; omega
      simp [aI, hne0]; exact hlt_IT z hz y (List.mem_filter.mp hy).1 hpI hp0
    have h4I : j4 = 0 ∨ (j4 < aI ∧ (j0 = 0 ∨ j4 < j0)) := by
      rcases hj4 with ⟨rfl, _⟩ | ⟨y4, hy4, rfl, hp4, _⟩; exact Or.inl rfl
      have ⟨hy4T, hy4m⟩ := List.mem_filter.mp hy4
      right; refine ⟨?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩; simp [aI]; omega
        have hne0 : popCount7 (f z) ≠ 0 := by have := (hpc_range (f z) (hI_pos z hz)).1; omega
        simp [aI, hne0]; exact hlt_IT z hz y4 hy4T hpI hp4
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y4 hy4T (by rw [eq_of_beq hy0m, eq_of_beq hy4m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy4m]; decide) hp0 hp4)
    have h8I : j8 = 0 ∨ (j8 < aI ∧ (j0 = 0 ∨ j8 < j0)) := by
      rcases hj8 with ⟨rfl, _⟩ | ⟨y8, hy8, rfl, hp8, _⟩; exact Or.inl rfl
      have ⟨hy8T, hy8m⟩ := List.mem_filter.mp hy8
      right; refine ⟨?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩; simp [aI]; omega
        have hne0 : popCount7 (f z) ≠ 0 := by have := (hpc_range (f z) (hI_pos z hz)).1; omega
        simp [aI, hne0]; exact hlt_IT z hz y8 hy8T hpI hp8
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y8 hy8T (by rw [eq_of_beq hy0m, eq_of_beq hy8m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy8m]; decide) hp0 hp8)
    have h12I : j12 = 0 ∨ (j12 < aI ∧ (j0 = 0 ∨ j12 < j0) ∧ (j4 = 0 ∨ j12 < j4) ∧ (j8 = 0 ∨ j12 < j8)) := by
      rcases hj12 with ⟨rfl, _⟩ | ⟨y12, hy12, rfl, hp12, _⟩; exact Or.inl rfl
      have ⟨hy12T, hy12m⟩ := List.mem_filter.mp hy12
      right; refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hjI with ⟨rfl, _⟩ | ⟨z, hz, rfl, hpI, _⟩; simp [aI]; omega
        have hne0 : popCount7 (f z) ≠ 0 := by have := (hpc_range (f z) (hI_pos z hz)).1; omega
        simp [aI, hne0]; exact hlt_IT z hz y12 hy12T hpI hp12
      · rcases hj0 with ⟨rfl, _⟩ | ⟨y0, hy0, rfl, hp0, _⟩; exact Or.inl rfl
        have ⟨hy0T, hy0m⟩ := List.mem_filter.mp hy0
        exact Or.inr (hlt_TT y0 hy0T y12 hy12T (by rw [eq_of_beq hy0m, eq_of_beq hy12m]; decide)
          (by rw [eq_of_beq hy0m, eq_of_beq hy12m]; decide) hp0 hp12)
      · rcases hj4 with ⟨rfl, _⟩ | ⟨y4, hy4, rfl, hp4, _⟩; exact Or.inl rfl
        have ⟨hy4T, hy4m⟩ := List.mem_filter.mp hy4
        exact Or.inr (hlt_TT y4 hy4T y12 hy12T (by rw [eq_of_beq hy4m, eq_of_beq hy12m]; decide)
          (by rw [eq_of_beq hy4m, eq_of_beq hy12m]; decide) hp4 hp12)
      · rcases hj8 with ⟨rfl, _⟩ | ⟨y8, hy8, rfl, hp8, _⟩; exact Or.inl rfl
        have ⟨hy8T, hy8m⟩ := List.mem_filter.mp hy8
        exact Or.inr (hlt_TT y8 hy8T y12 hy12T (by rw [eq_of_beq hy8m, eq_of_beq hy12m]; decide)
          (by rw [eq_of_beq hy8m, eq_of_beq hy12m]; decide) hp8 hp12)
    have harith : (List.range' 1 4).all (fun a0 =>
      (List.range 4).all (fun b0 =>
        (List.range 4).all (fun b4 =>
          (List.range 4).all (fun b8 =>
            (List.range 3).all (fun b12 =>
              let ok := (b0 == 0 || b0 < a0) &&
                (b4 == 0 || (b4 < a0 && (b0 == 0 || b4 < b0))) &&
                (b8 == 0 || (b8 < a0 && (b0 == 0 || b8 < b0))) &&
                (b12 == 0 || (b12 < a0 && (b0 == 0 || b12 < b0) && (b4 == 0 || b12 < b4) && (b8 == 0 || b12 < b8)))
              !ok || decide ((if a0 ≤ 3 then w7k a0 * comb3 a0 else 0) +
                (if 0 < b0 then w7k (2 + b0) * comb3 b0 else 0) +
                (if 0 < b4 then w7k (3 + b4) * comb3 b4 else 0) +
                (if 0 < b8 then w7k (3 + b8) * comb3 b8 else 0) +
                (if 0 < b12 then w7k (4 + b12) * comb3 b12 else 0) ≤ 75)))))) = true := by decide
    have r1 := List.all_eq_true.mp harith aI (List.mem_range'.mpr ⟨aI - 1, by omega, by omega⟩)
    have r2 := List.all_eq_true.mp r1 j0 (List.mem_range.mpr (by omega))
    have r3 := List.all_eq_true.mp r2 j4 (List.mem_range.mpr (by omega))
    have r4 := List.all_eq_true.mp r3 j8 (List.mem_range.mpr (by omega))
    have r5 := List.all_eq_true.mp r4 j12 (List.mem_range.mpr (by omega))
    have hb0 : (j0 == 0 || decide (j0 < aI)) = true := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h0I
    have hb4 : (j4 == 0 || (decide (j4 < aI) && (j0 == 0 || decide (j4 < j0)))) = true := by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h4I
    have hb8 : (j8 == 0 || (decide (j8 < aI) && (j0 == 0 || decide (j8 < j0)))) = true := by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h8I
    have hb12 : (j12 == 0 || (decide (j12 < aI) && (j0 == 0 || decide (j12 < j0)) && (j4 == 0 || decide (j12 < j4)) && (j8 == 0 || decide (j12 < j8)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases h12I with e | ⟨l1, l2, l3, l4⟩; exact Or.inl e; exact Or.inr ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩
    have hok : ((j0 == 0 || decide (j0 < aI)) &&
      (j4 == 0 || (decide (j4 < aI) && (j0 == 0 || decide (j4 < j0)))) &&
      (j8 == 0 || (decide (j8 < aI) && (j0 == 0 || decide (j8 < j0)))) &&
      (j12 == 0 || (decide (j12 < aI) && (j0 == 0 || decide (j12 < j0)) &&
        (j4 == 0 || decide (j12 < j4)) && (j8 == 0 || decide (j12 < j8))))) = true := by
      rw [hb0, hb4, hb8, hb12]; rfl
    simp only [hok, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r5; exact r5
  have hsum_add : ∀ (qs : List (List Nat)) (g1 g2 g3 g4 g5 : List Nat → Nat),
      (qs.map g1).sum + (qs.map g2).sum + (qs.map g3).sum + (qs.map g4).sum + (qs.map g5).sum =
      (qs.map (fun p => g1 p + g2 p + g3 p + g4 p + g5 p)).sum := by
    intro qs g1 g2 g3 g4 g5; induction qs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  have hsum_le : ∀ (qs : List (List Nat)) (g : List Nat → Nat) (c : Nat),
      (∀ p ∈ qs, g p ≤ c) → (qs.map g).sum ≤ qs.length * c := by
    intro qs g c h; induction qs with
    | nil => simp
    | cons q qr ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h q List.mem_cons_self; have := ih (fun r hr => h r (List.mem_cons_of_mem q hr)); omega
  have hS0 := hsumT 0 (Or.inl rfl); have hS4 := hsumT 4 (Or.inr (Or.inl rfl))
  have hS8 := hsumT 8 (Or.inr (Or.inr (Or.inl rfl))); have hS12 := hsumT 12 (Or.inr (Or.inr (Or.inr rfl)))
  have hcomb : 6 * (sumW7 I + sumW7 T) ≤ 6 * 75 := by
    rw [hT_sp]
    calc 6 * (sumW7 I + (sumW7 T0 + sumW7 T4 + sumW7 T8 + sumW7 T12))
        = 6 * sumW7 I + 6 * sumW7 T0 + 6 * sumW7 T4 + 6 * sumW7 T8 + 6 * sumW7 T12 := by omega
      _ = _ := by rw [hsumI, hS0, hS4, hS8, hS12, hsum_add]
      _ ≤ perms3.length * 75 := hsum_le perms3 _ 75 hper_chain
      _ = 6 * 75 := by decide
  omega

-- ============================================================
-- 4. Complete (2, 4) with 3 not in N: sumW7 F <= 157!
-- ============================================================

theorem ab_2_4_no_A0_le_157 (N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup) (hndTI : (T ++ I).Nodup)
    (hno3 : 3 ∉ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 15 = true)
    (hbM : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt 3 m = true ∧ isLt m 15 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 3 y = true ∧ isSub y 15 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub z 15 = false ∧ isSub 3 z = false)
    (hacN : isAntichainProp N) (hacTI : isAntichainProp (T ++ I))
    (hNI_ac : isAntichainProp (N ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hM6 := maxM_2_4_le_6 M hndM hbM
  have hTI105 := lym_antichain7 (T ++ I) hndTI
    (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (fun h => ⟨(hbI z h).1, (hbI z h).2.1⟩)) hacTI
  rw [sumW7_append] at hTI105
  -- Either all 4 singletons {1,2,4,8} are in N (so N=[1,2,4,8], I+T<=75 by b3_chain_bound_24),
  -- or at least one singleton is missing from N (so sumW7 N <= 45, 45+6+105 = 156 <= 157)!
  by_cases hall : 1 ∈ N ∧ 2 ∈ N ∧ 4 ∈ N ∧ 8 ∈ N
  · have hN60 : sumW7 N ≤ 60 := by
      have hm : ∀ x ∈ N, x ∈ ([1, 2, 4, 8] : List Nat) := fun x hx => by
        have ⟨h1, _, hlt⟩ := hbN x hx
        have hlt15 : x < 15 := by
          have := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hlt).2
          have := Nat.and_le_right (n := x) (m := 15)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
        have hc : (List.range' 1 14).all (fun t =>
          ([1,2,4,8] : List Nat).contains t || isComp 1 t || isComp 2 t || isComp 4 t || isComp 8 t) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
        rcases hr with (((h | h) | h) | h) | h
        · exact h
        · by_cases he : x = 1; subst he; decide
          exfalso; have := hacN 1 hall.1 x hx (Ne.symm he); rw [this] at h; cases h
        · by_cases he : x = 2; subst he; decide
          exfalso; have := hacN 2 hall.2.1 x hx (Ne.symm he); rw [this] at h; cases h
        · by_cases he : x = 4; subst he; decide
          exfalso; have := hacN 4 hall.2.2.1 x hx (Ne.symm he); rw [this] at h; cases h
        · by_cases he : x = 8; subst he; decide
          exfalso; have := hacN 8 hall.2.2.2 x hx (Ne.symm he); rw [this] at h; cases h
      exact Nat.le_trans (sumW7_sublist_le N [1, 2, 4, 8] hndN hm) (by decide)
    have hI_d : ∀ z ∈ I, (z &&& 15) = 0 := fun z hz => by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k < 4
      · have hbit_miss : ∀ b, b < 4 → (1 <<< b) ∈ N → z.testBit b = false := fun b _ hmem => by
          have hnc := hNI_ac (1 <<< b) (List.mem_append_left _ hmem) z (List.mem_append_right _ hz) (hdisjNI _ hmem z hz)
          have hns := (Bool.or_eq_false_iff.mp hnc).1
          cases ht : z.testBit b; rfl
          exfalso; have hs : isSub (1 <<< b) z = true := by
            rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hj : j = b; subst hj; simp [ht]; simp [hj]
          rw [hs] at hns; cases hns
        have hk4 : k=0∨k=1∨k=2∨k=3 := by omega
        rcases hk4 with rfl|rfl|rfl|rfl
        · rw [hbit_miss 0 (by omega) hall.1]; simp
        · rw [hbit_miss 1 (by omega) hall.2.1]; simp
        · rw [hbit_miss 2 (by omega) hall.2.2.1]; simp
        · rw [hbit_miss 3 (by omega) hall.2.2.2]; simp
      · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k); omega : 15 < 2^k)]; simp
    have hIT75 := b3_chain_bound_24 T I hndT hndI hbT
      (fun z hz => ⟨(hbI z hz).1, (hbI z hz).2.1, hI_d z hz⟩) hacTI
    omega
  · -- At least one singleton in {1,2,4,8} missing => max weight of N (antichain in B_4 \ {3,s}) <= 45!
    -- Wait: direct LYM on N \ singletons gives 15*s + lymCap (4-s) 0 2 (4-s) <= 45!
    have hN45 : sumW7 N ≤ 45 := by
      have hsp_fn : ∀ (xs : List Nat) (p : Nat → Bool),
          sumW7 (xs.filter p) + sumW7 (xs.filter (fun x => !p x)) = sumW7 xs := by
        intro xs p; induction xs with
        | nil => simp [sumW7]
        | cons x rs ih => cases hp : p x <;> simp [sumW7, hp] <;> omega
      have hlen_sub : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
        intro xs; induction xs with
        | nil => intro _ _ _; simp
        | cons x rs ih =>
          intro ys hxn hs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
          have hx := hs x List.mem_cons_self
          have hr := ih (ys.erase x) hrn (fun y hy =>
            (List.mem_erase_of_ne (fun (e : y = x) => hnot (e ▸ hy))).mpr (hs y (List.mem_cons_of_mem x hy)))
          have he := List.length_erase_of_mem hx; have hp := List.length_pos_of_mem hx
          simp only [List.length_cons]; omega
      let S := N.filter (fun x => popCount7 x == 1)
      let R := N.filter (fun x => popCount7 x != 1)
      have hN_sp : sumW7 N = 15 * S.length + sumW7 R := by
        have hsp := hsp_fn N (fun x => popCount7 x == 1)
        have hfr : N.filter (fun x => !(popCount7 x == 1)) = R := by apply List.filter_congr; intro x _; simp [bne]
        rw [hfr] at hsp
        have hSw : sumW7 S = 15 * S.length := by
          have haux : ∀ xs : List Nat, (∀ x ∈ xs, popCount7 x = 1) → sumW7 xs = 15 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons x rs ih =>
              intro hx; have hpc := hx x List.mem_cons_self
              simp only [sumW7, w7, hpc, ih (fun w hw => hx w (List.mem_cons_of_mem x hw)), List.length_cons, Nat.mul_add, Nat.mul_one]; omega
          exact haux S (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
        change sumW7 S + sumW7 R = sumW7 N at hsp; omega
      have hS_sub : ∀ x ∈ S, x ∈ ([1,2,4,8] : List Nat) := fun x hx => by
        have ⟨h1, _, hlt⟩ := hbN x (List.mem_filter.mp hx).1
        have hlt15 : x < 15 := by
          have := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hlt).2
          have := Nat.and_le_right (n := x) (m := 15)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
        have hpc := eq_of_beq (List.mem_filter.mp hx).2
        have hc : (List.range' 1 14).all (fun t => !(popCount7 t == 1) || ([1,2,4,8] : List Nat).contains t) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
        exact hr.resolve_left (by simp [hpc])
      have hS_le3 : S.length ≤ 3 := by
        have hndS : S.Nodup := hndN.filter _
        have hle4 := hlen_sub S [1,2,4,8] hndS hS_sub
        change S.length ≤ 4 at hle4
        by_cases h4 : S.length = 4
        · exfalso; apply hall
          have hmem : ∀ s0 ∈ ([1,2,4,8] : List Nat), s0 ∈ S := fun s0 hs0 => by
            by_cases hm : s0 ∈ S; exact hm
            exfalso
            have hle3 := hlen_sub S (([1,2,4,8] : List Nat).erase s0) hndS
              (fun x hx => (List.mem_erase_of_ne (fun (e : x = s0) => hm (e ▸ hx))).mpr (hS_sub x hx))
            have hlen3 : (([1,2,4,8] : List Nat).erase s0).length = 3 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0; rcases hs0 with rfl|rfl|rfl|rfl <;> decide
            omega
          exact ⟨(List.mem_filter.mp (hmem 1 (by decide))).1, (List.mem_filter.mp (hmem 2 (by decide))).1,
                 (List.mem_filter.mp (hmem 4 (by decide))).1, (List.mem_filter.mp (hmem 8 (by decide))).1⟩
        · omega
      have hR_le : sumW7 R ≤ 45 - 15 * S.length := by
        have hR_b : ∀ x ∈ R, x ∈ ([5,6,7,9,10,11,12,13,14] : List Nat) := fun x hx => by
          have ⟨hxN, hne1⟩ := List.mem_filter.mp hx
          have ⟨h1, _, hlt⟩ := hbN x hxN
          have hlt15 : x < 15 := by
            have := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hlt).2
            have := Nat.and_le_right (n := x) (m := 15)
            have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
          have hne3 : x ≠ 3 := fun e => hno3 (e ▸ hxN)
          have hnp := bne_iff_ne.mp hne1
          have hc : (List.range' 1 14).all (fun t => (popCount7 t == 1) || (t == 3) || ([5,6,7,9,10,11,12,13,14] : List Nat).contains t) = true := by decide
          have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
          simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hr
          rcases hr with (h | h) | h
          · exact absurd h hnp
          · exact absurd h hne3
          · exact h
        -- Check over all 15 proper subsets of {0,1,2,3} via bitmask m in 0..14!
        let mS : Nat := (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 2 else 0) + (if 4 ∈ S then 4 else 0) + (if 8 ∈ S then 8 else 0)
        have hmS_lt15 : mS < 15 := by
          have hnot4 : ¬(1 ∈ S ∧ 2 ∈ S ∧ 4 ∈ S ∧ 8 ∈ S) := fun ⟨h1, h2, h4, h8⟩ =>
            hall ⟨(List.mem_filter.mp h1).1, (List.mem_filter.mp h2).1, (List.mem_filter.mp h4).1, (List.mem_filter.mp h8).1⟩
          by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> by_cases h4 : 4 ∈ S <;> by_cases h8 : 8 ∈ S <;>
            simp [mS, h1, h2, h4, h8] at hnot4 ⊢
        have hmS_pc : popCount7 mS = S.length := by
          have hcnt : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ([1,2,4,8] : List Nat)) →
              xs.length = (if 1 ∈ xs then 1 else 0) + (if 2 ∈ xs then 1 else 0) + (if 4 ∈ xs then 1 else 0) + (if 8 ∈ xs then 1 else 0) := fun xs hnd hxs => by
            let f := ([1,2,4,8] : List Nat).filter (fun u => xs.contains u)
            have h1 := hlen_sub f xs ((by decide : ([1,2,4,8] : List Nat).Nodup).filter _) (fun u hu => List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
            have h2 := hlen_sub xs f hnd (fun u hu => List.mem_filter.mpr ⟨hxs u hu, List.contains_iff_mem.mpr hu⟩)
            have heq : f.length = (if 1 ∈ xs then 1 else 0) + (if 2 ∈ xs then 1 else 0) + (if 4 ∈ xs then 1 else 0) + (if 8 ∈ xs then 1 else 0) := by
              show (([1,2,4,8] : List Nat).filter (fun u => xs.contains u)).length = _
              by_cases c1 : 1 ∈ xs <;> by_cases c2 : 2 ∈ xs <;> by_cases c4 : 4 ∈ xs <;> by_cases c8 : 8 ∈ xs <;>
                simp [List.filter_cons, List.contains_iff_mem, c1, c2, c4, c8]
            omega
          have hlen_S := hcnt S (hndN.filter _) hS_sub
          by_cases c1 : 1 ∈ S <;> by_cases c2 : 2 ∈ S <;> by_cases c4 : 4 ∈ S <;> by_cases c8 : 8 ∈ S <;>
            simp [mS, c1, c2, c4, c8] at hlen_S ⊢ <;> (try rw [hlen_S]) <;> decide
        have hR_filt : ∀ x ∈ R, x ∈ ([5,6,7,9,10,11,12,13,14] : List Nat).filter (fun t => (t &&& mS) == 0) := fun x hx => by
          refine List.mem_filter.mpr ⟨hR_b x hx, ?_⟩
          have ⟨hxN, hne1⟩ := List.mem_filter.mp hx
          have hbit_no : ∀ u ∈ ([1,2,4,8] : List Nat), u ∈ S → (x &&& u) = 0 := fun u hu huS => by
            have huN := (List.mem_filter.mp huS).1
            have hne : u ≠ x := fun e => (bne_iff_ne.mp hne1) (e ▸ eq_of_beq (List.mem_filter.mp huS).2)
            have hnc := hacN u huN x hxN hne
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            have hne_u : (u &&& x) ≠ u := fun e => by
              have : isSub u x = true := (isSub_iff_and u x).mpr e
              rw [this] at hns; cases hns
            have hxb := hR_b x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hxb
            rcases hu with rfl|rfl|rfl|rfl <;> rcases hxb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              (first | decide | (exfalso; exact hne_u (by decide)))
          have h1b : (x &&& (if 1 ∈ S then 1 else 0)) = 0 := by by_cases h : 1 ∈ S; simpa [h] using hbit_no 1 (by decide) h; simp [h]
          have h2b : (x &&& (if 2 ∈ S then 2 else 0)) = 0 := by by_cases h : 2 ∈ S; simpa [h] using hbit_no 2 (by decide) h; simp [h]
          have h4b : (x &&& (if 4 ∈ S then 4 else 0)) = 0 := by by_cases h : 4 ∈ S; simpa [h] using hbit_no 4 (by decide) h; simp [h]
          have h8b : (x &&& (if 8 ∈ S then 8 else 0)) = 0 := by by_cases h : 8 ∈ S; simpa [h] using hbit_no 8 (by decide) h; simp [h]
          have hdisj : ∀ a b c d : Nat, a ≤ 1 → (b = 0 ∨ b = 2) → (c = 0 ∨ c = 4) → (d = 0 ∨ d = 8) →
              (x &&& a) = 0 → (x &&& b) = 0 → (x &&& c) = 0 → (x &&& d) = 0 → (x &&& (a + b + c + d)) = 0 := by
            intro a b c d ha hb hc hd e1 e2 e3 e4
            apply Nat.eq_of_testBit_eq; intro k
            have hxa : (x.testBit k && a.testBit k) = false := by simpa [Nat.testBit_and] using congrArg (fun w => w.testBit k) e1
            have hxb' : (x.testBit k && b.testBit k) = false := by simpa [Nat.testBit_and] using congrArg (fun w => w.testBit k) e2
            have hxc : (x.testBit k && c.testBit k) = false := by simpa [Nat.testBit_and] using congrArg (fun w => w.testBit k) e3
            have hxd : (x.testBit k && d.testBit k) = false := by simpa [Nat.testBit_and] using congrArg (fun w => w.testBit k) e4
            rw [Nat.testBit_and, Nat.zero_testBit]
            cases hxk : x.testBit k; simp
            have ha0 : a.testBit k = false := by simpa [hxk] using hxa
            have hb0 : b.testBit k = false := by simpa [hxk] using hxb'
            have hc0 : c.testBit k = false := by simpa [hxk] using hxc
            have hd0 : d.testBit k = false := by simpa [hxk] using hxd
            by_cases hk4 : k < 4
            · have hk4' : k=0∨k=1∨k=2∨k=3 := by omega
              have ha' : a = 0 ∨ a = 1 := by omega
              rcases ha' with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
                rcases hk4' with rfl|rfl|rfl|rfl <;> (first | rfl | (exfalso; revert ha0 hb0 hc0 hd0; decide))
            · have hsum_lt : a + b + c + d < 16 := by omega
              have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
              simp [Nat.testBit_lt_two_pow (by omega : a + b + c + d < 2^k)]
          exact beq_iff_eq.mpr (hdisj _ _ _ _ (by by_cases h : 1 ∈ S <;> simp [h]) (by by_cases h : 2 ∈ S <;> simp [h])
            (by by_cases h : 4 ∈ S <;> simp [h]) (by by_cases h : 8 ∈ S <;> simp [h]) h1b h2b h4b h8b)
        have hchk : (List.range 15).all (fun m =>
          decide (maxACW7 (([5,6,7,9,10,11,12,13,14] : List Nat).filter (fun t => (t &&& m) == 0)) 9 0 ≤ 45 - 15 * popCount7 m)) = true := by decide
        have hcap := decide_eq_true_eq.mp (List.all_eq_true.mp hchk mS (List.mem_range.mpr hmS_lt15))
        rw [hmS_pc] at hcap
        have hbd := maxACW7_sound 9 _ R (by exact List.length_filter_le _ _) (hndN.filter _) hR_filt
          (fun a ha b hb hne => hacN a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne) 0
        simp only [Nat.zero_add] at hbd
        exact Nat.le_trans hbd hcap
      omega
    omega

end R4Exact

#print axioms R4Exact.ab_1_3_general_le_157
#print axioms R4Exact.b3_chain_bound_24
#print axioms R4Exact.ab_2_4_no_A0_le_157

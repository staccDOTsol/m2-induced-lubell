/-
  R4MaxM16.lean - Complete unconditional zero-Mathlib Lean 4.37.1 proof of:
    `maxM_1_6_le_47`: every induced-2C_2-free (Fishburn) family M in
    ({1}, [6]) (isomorphic to B_5 = 1..30 with weights wm = [0,5,3,3,5,0])
    has sumW7 M <= 47 (4 units above true max 43, zero orbit tables!).

  All cases close by elementary LYM bounds on B_5 (max antichain = 30):
    - Height 1: <= 30 <= 47
    - Cut-vertex B1 in F (|B1| in {1,2,3}):
        |B1|=1: 0 + 5 + 30 = 35 <= 47
        |B1|=2: 10 + 3 + 30 = 43 <= 47
        |B1|=3: 15 + 3 + 25 = 43 <= 47 (since L has w <= 15 and R u I avoids [3])
    - Equal separator A1 = B1 (s in {1..4}):
        s <= 2: 10 + 30 = 40 <= 47
        s >= 3: 30 + 10 = 40 <= 47
    - Non-cut interval A1 < B1 (1 <= a < b <= 4):
        (1,2): 10 + 0 + 30 = 40 <= 47
        (2,3): 15 + 0 + 30 = 45 <= 47
        (3,4): 30 + 0 + 10 = 40 <= 47
        (1,3): 30 + 6 + 3 = 39 <= 47 (B1=[3] in T => T={7}, w=3)
        (2,4): 30 + 6 + 10 = 46 <= 47
        (1,4): 30 + 12 + 5 = 47 <= 47 (B1=[4] in T => T={15}, w=5; maxM_1_4_b5 <= 12)

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4MaxM
import R4Sym

namespace R4Exact

-- ============================================================
-- B_5 domain (1..30), popCount5, weights wm = [0, 5, 3, 3, 5, 0]
-- ============================================================

def popCount5 (x : Nat) : Nat :=
  (if x &&& 1 != 0 then 1 else 0) +
  (if x &&& 2 != 0 then 1 else 0) +
  (if x &&& 4 != 0 then 1 else 0) +
  (if x &&& 8 != 0 then 1 else 0) +
  (if x &&& 16 != 0 then 1 else 0)

def wm (x : Nat) : Nat :=
  match popCount5 x with
  | 1 => 5
  | 2 => 3
  | 3 => 3
  | 4 => 5
  | _ => 0

def sumWm (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => wm x + sumWm rest

private def wmk (k : Nat) : Nat :=
  match k with | 1 => 5 | 2 => 3 | 3 => 3 | 4 => 5 | _ => 0

private theorem sumWm_append (xs ys : List Nat) : sumWm (xs ++ ys) = sumWm xs + sumWm ys := by
  induction xs with
  | nil => simp [sumWm]
  | cons x rest ih => simp [sumWm, ih, Nat.add_assoc]

private theorem sumWm_sublist_le (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : sumWm xs ≤ sumWm ys := by
  have hrm : ∀ (zs : List Nat) (a : Nat), a ∈ zs → sumWm zs = wm a + sumWm (zs.erase a) := by
    intro zs; induction zs with
    | nil => intro _ h; cases h
    | cons z rest ih =>
      intro a ha
      by_cases hza : z = a
      · subst hza; simp [sumWm, List.erase_cons_head]
      · have hne : (z == a) = false := beq_false_of_ne hza
        have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hza)
        simp only [sumWm, List.erase_cons, hne, Bool.false_eq_true, ite_false, ih a ha']; omega
  induction xs generalizing ys with
  | nil => simp [sumWm]
  | cons x rest ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hnot := (List.nodup_cons.mp hnd).1
    have hx := hsub x List.mem_cons_self
    have hih := ih (ys.erase x) hnd' (fun z hz =>
      (List.mem_erase_of_ne (fun (e : z = x) => hnot (e ▸ hz))).mpr (hsub z (List.mem_cons_of_mem x hz)))
    rw [hrm ys x hx]; simp only [sumWm]; omega

-- ============================================================
-- LYM antichain bounds on B_5 (total max = 30) and subcubes B_q (max = 5 * q)
-- ============================================================

private theorem popCount_5_eq (x : Nat) (hx : x < 32) :
    M2ExactRamsey.popCount 5 x = popCount5 x := by
  have hc : (List.range 32).all (fun t => M2ExactRamsey.popCount 5 t == popCount5 t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

theorem lym_antichain_b5 (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 30) (hac : isAntichainProp A) :
    sumWm A ≤ 30 := by
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hc := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hc
  have hlym := M2ExactRamsey.lym_ineq 5 A hnd (fun x hx => by have := (hsub x hx).2; show x < 32; omega) hA_ac
  have hsum : 4 * sumWm A ≤ (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 x) *
      M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 x))).sum := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 30) →
        4 * sumWm xs ≤ (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 x) *
          M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumWm]
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        have hchk : (List.range' 1 30).all (fun t =>
          decide (4 * wm t ≤ M2ExactRamsey.fact (popCount5 t) * M2ExactRamsey.fact (5 - popCount5 t))) = true := by decide
        have hst := decide_eq_true_eq.mp (List.all_eq_true.mp hchk x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
        simp only [sumWm, List.map_cons, List.sum_cons, Nat.mul_add]
        rw [popCount_5_eq x (by omega)]
        exact Nat.add_le_add hst hr
    exact haux A hsub
  have hf5 : M2ExactRamsey.fact 5 = 120 := rfl
  omega

private theorem lym_b5_sub_le (q : Nat) (hq : 1 ≤ q ∧ q ≤ 4)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x < (1 <<< q) ∧ x ≤ 30) (hac : isAntichainProp A) :
    sumWm A ≤ 5 * q := by
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hc := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hc
  have hlym := M2ExactRamsey.lym_ineq q A hnd (fun x hx => (hsub x hx).2.1) hA_ac
  have hstep_all : (List.range' 1 4).all (fun q0 => (List.range' 1 q0).all (fun k0 =>
      decide (M2ExactRamsey.fact q0 * wmk k0 ≤ (5 * q0) * (M2ExactRamsey.fact k0 * M2ExactRamsey.fact (q0 - k0))))) = true := by
    decide
  have hsum : M2ExactRamsey.fact q * sumWm A ≤
      (5 * q) * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount q x) *
        M2ExactRamsey.fact (q - M2ExactRamsey.popCount q x))).sum := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x < (1 <<< q) ∧ x ≤ 30) →
        M2ExactRamsey.fact q * sumWm xs ≤
        (5 * q) * (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount q x) *
          M2ExactRamsey.fact (q - M2ExactRamsey.popCount q x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumWm]
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        have hpc_eq : M2ExactRamsey.popCount q x = popCount5 x := by
          have hc : ∀ (q0 : Nat), 1 ≤ q0 ∧ q0 ≤ 4 →
              (List.range (1 <<< q0)).all (fun t => M2ExactRamsey.popCount q0 t == popCount5 t) = true := by
            intro q0 hq0
            have : q0 = 1 ∨ q0 = 2 ∨ q0 = 3 ∨ q0 = 4 := by omega
            rcases this with rfl|rfl|rfl|rfl <;> decide
          exact beq_iff_eq.mp (List.all_eq_true.mp (hc q hq) x (List.mem_range.mpr hxb.2.1))
        have hpc_bnd : 1 ≤ popCount5 x ∧ popCount5 x ≤ q := by
          have hc : ∀ (q0 : Nat), 1 ≤ q0 ∧ q0 ≤ 4 →
              (List.range' 1 (1 <<< q0 - 1)).all (fun t => decide (1 ≤ popCount5 t ∧ popCount5 t ≤ q0)) = true := by
            intro q0 hq0
            have : q0 = 1 ∨ q0 = 2 ∨ q0 = 3 ∨ q0 = 4 := by omega
            rcases this with rfl|rfl|rfl|rfl <;> decide
          exact decide_eq_true_eq.mp (List.all_eq_true.mp (hc q hq) x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
        have hst : M2ExactRamsey.fact q * wm x ≤ (5 * q) * (M2ExactRamsey.fact (popCount5 x) * M2ExactRamsey.fact (q - popCount5 x)) := by
          have := List.all_eq_true.mp (List.all_eq_true.mp hstep_all q (List.mem_range'.mpr ⟨q - 1, by omega, by omega⟩))
            (popCount5 x) (List.mem_range'.mpr ⟨popCount5 x - 1, by omega, by omega⟩)
          exact decide_eq_true_eq.mp this
        simp only [sumWm, List.map_cons, List.sum_cons, Nat.mul_add]
        rw [hpc_eq]
        exact Nat.add_le_add hst hr
    exact haux A hsub
  have hcomb : M2ExactRamsey.fact q * sumWm A ≤ M2ExactRamsey.fact q * (5 * q) := by
    rw [Nat.mul_comm (M2ExactRamsey.fact q) (5 * q)]
    exact Nat.le_trans hsum (Nat.mul_le_mul_left _ hlym)
  have hfpos : 0 < M2ExactRamsey.fact q := by
    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left hcomb hfpos

-- ============================================================
-- B_5 exact interval bound for (1, 4): 6 elements, max = 12 (by decide)
-- ============================================================

private def maxFB_b5 (pool chosen : List Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match pool with
    | [] => acc
    | x :: rest =>
      let b1 := maxFB_b5 rest chosen f acc
      if has2C2 chosen x then b1
      else Nat.max b1 (maxFB_b5 rest (x :: chosen) f (acc + wm x))

private theorem has2C2_false_b5 (F : List Nat) (hfb : isFishburnProp F)
    (chosen : List Nat) (x : Nat) (hch : ∀ y ∈ chosen, y ∈ F) (hx : x ∈ F) :
    has2C2 chosen x = false := by
  have hno := isFishburnProp_no_induced2C2 F hfb
  cases h : has2C2 chosen x
  · rfl
  · exfalso
    simp only [has2C2, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨a, ha, b, hb, hc_or⟩ := h
    rcases hc_or with (⟨hab, c, hc, ⟨hnac, hnbc⟩, hxc_or⟩ | ⟨⟨⟨hax, hnab⟩, hnxb⟩, c, hc, ⟨hbc, hnac⟩, hnxc⟩) | ⟨⟨⟨hxa, hnxb⟩, hnab⟩, c, hc, ⟨hbc, hnxc⟩, hnac⟩
    · rcases hxc_or with ⟨⟨hcx, hnax⟩, hnbx⟩ | ⟨⟨hxc, hnax⟩, hnbx⟩
      · have := hno a (hch a ha) b (hch b hb) c (hch c hc) x hx
        simp [isInduced2C2, hab, hcx, hnac, hnax, hnbc, hnbx] at this
      · have := hno a (hch a ha) b (hch b hb) x hx c (hch c hc)
        simp [isInduced2C2, hab, hxc, hnax, hnac, hnbx, hnbc] at this
    · have := hno a (hch a ha) x hx b (hch b hb) c (hch c hc)
      simp [isInduced2C2, hax, hbc, hnab, hnac, hnxb, hnxc] at this
    · have := hno x hx a (hch a ha) b (hch b hb) c (hch c hc)
      simp [isInduced2C2, hxa, hbc, hnxb, hnxc, hnab, hnac] at this

private theorem maxFB_b5_sound (fuel : Nat) (pool M chosen : List Nat) (hlen : pool.length ≤ fuel)
    (hnd : M.Nodup) (hsub : ∀ x ∈ M, x ∈ pool) (hfb : isFishburnProp (M ++ chosen)) :
    ∀ acc : Nat, acc + sumWm M ≤ maxFB_b5 pool chosen fuel acc := by
  induction fuel generalizing pool M chosen with
  | zero =>
    intro acc
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have : M = [] := by cases M with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    subst this; simp [maxFB_b5, sumWm]
  | succ f ih =>
    intro acc
    cases pool with
    | nil =>
      have : M = [] := by cases M with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
      subst this; simp [maxFB_b5, sumWm]
    | cons x rest =>
      simp only [maxFB_b5]
      have hr_len : rest.length ≤ f := by simp only [List.length_cons] at hlen; omega
      by_cases hxM : x ∈ M
      · have hnot2 := has2C2_false_b5 (M ++ chosen) hfb chosen x (fun y hy => List.mem_append_right _ hy) (List.mem_append_left _ hxM)
        simp only [hnot2, Bool.false_eq_true, ite_false]
        have hM'_sub : ∀ z ∈ M.erase x, z ∈ rest := fun z hz => by
          have hz_ne := (List.Nodup.mem_erase_iff hnd).mp hz |>.1
          have hz_M := (List.Nodup.mem_erase_iff hnd).mp hz |>.2
          rcases List.mem_cons.mp (hsub z hz_M) with rfl | h; exact absurd rfl hz_ne; exact h
        have hfb' : isFishburnProp (M.erase x ++ (x :: chosen)) := by
          have hmem : ∀ y, y ∈ M.erase x ++ (x :: chosen) → y ∈ M ++ chosen := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact List.mem_append_left _ (List.mem_of_mem_erase h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact List.mem_append_left _ hxM
              · exact List.mem_append_right _ h3
          intro a ha b hb
          rcases hfb a (hmem a ha) b (hmem b hb) with hl | hr
          · left; intro y hy; exact hl y (hmem y hy)
          · right; intro y hy; exact hr y (hmem y hy)
        have hsum_er : sumWm M = wm x + sumWm (M.erase x) := by
          have hrem : ∀ (zs : List Nat), x ∈ zs → sumWm zs = wm x + sumWm (zs.erase x) := by
            intro zs; induction zs with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro h
              by_cases hzx : z = x
              · subst hzx; simp [sumWm, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have h' : x ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm hzx)
                simp only [sumWm, List.erase_cons, hne, Bool.false_eq_true, ite_false, ihz h']; omega
          exact hrem M hxM
        have hih := ih rest (M.erase x) (x :: chosen) hr_len (hnd.erase x) hM'_sub hfb' (acc + wm x)
        have hle : acc + sumWm M ≤ maxFB_b5 rest (x :: chosen) f (acc + wm x) := by omega
        exact Nat.le_trans hle (Nat.le_max_right _ _)
      · have hih := ih rest M chosen hr_len hnd (fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with rfl | h; exact absurd hz hxM; exact h) hfb acc
        split; exact hih; exact Nat.le_trans hih (Nat.le_max_left _ _)

private theorem maxFB_b5_1_4_cert : maxFB_b5 [3, 5, 9, 7, 11, 13] [] 6 0 ≤ 12 := by decide

-- ============================================================
-- Complement invariance on B_5 (compMask5 x = 31 ^^^ x)
-- ============================================================

def compMask5 (x : Nat) : Nat := 31 ^^^ x

theorem wm_comp5 (x : Nat) (hx : x ≤ 31) : wm (compMask5 x) = wm x := by
  have hc : (List.range 32).all (fun t => wm (compMask5 t) == wm t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by omega)))

theorem sumWm_map_comp5 (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 31) :
    sumWm (xs.map compMask5) = sumWm xs := by
  induction xs with
  | nil => simp [sumWm]
  | cons x rest ih =>
    simp only [List.map_cons, sumWm, wm_comp5 x (h x List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem b5_comp_sub_rev (a b : Nat) (ha : a ≤ 31) (hb : b ≤ 31) :
    isSub (compMask5 a) (compMask5 b) = isSub b a := by
  have hc : (List.range 32).all (fun a0 => (List.range 32).all (fun b0 =>
    isSub (compMask5 a0) (compMask5 b0) == isSub b0 a0)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega)))

-- ============================================================
-- Main theorem: every Fishburn family F in B_5 has sumWm F <= 47!
-- ============================================================

private theorem lym_b5_above_le (p : Nat) (hp : 1 ≤ p ∧ p ≤ 4)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 30 ∧ isSub ((1 <<< p) - 1) x = true)
    (hac : isAntichainProp A) : sumWm A ≤ 5 * (5 - p) := by
  let f : Nat → Nat := fun x => compMask5 x >>> p
  have hf_lt : ∀ x, 1 ≤ x ∧ x ≤ 30 ∧ isSub ((1 <<< p) - 1) x = true →
      1 ≤ f x ∧ f x < (1 <<< (5 - p)) ∧ f x ≤ 30 := by
    intro x ⟨hx1, hx2, hsb⟩
    have hc : ∀ p0, 1 ≤ p0 ∧ p0 ≤ 4 →
        (List.range 31).all (fun t => if t != 0 && isSub ((1 <<< p0) - 1) t then
          decide (1 ≤ compMask5 t >>> p0 ∧ compMask5 t >>> p0 < (1 <<< (5 - p0)) ∧ compMask5 t >>> p0 ≤ 30) else true) = true := by
      intro p0 hp0; have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    simpa [f, show x ≠ 0 from by omega, hsb] using List.all_eq_true.mp (hc p hp) x (List.mem_range.mpr (by omega))
  have hwf : ∀ x, 1 ≤ x ∧ x ≤ 30 ∧ isSub ((1 <<< p) - 1) x = true → wm (f x) = wm x := by
    intro x ⟨hx1, hx2, hsb⟩
    have hc : ∀ p0, 1 ≤ p0 ∧ p0 ≤ 4 →
        (List.range 31).all (fun t => if t != 0 && isSub ((1 <<< p0) - 1) t then wm (compMask5 t >>> p0) == wm t else true) = true := by
      intro p0 hp0; have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    simpa [f, show x ≠ 0 from by omega, hsb] using List.all_eq_true.mp (hc p hp) x (List.mem_range.mpr (by omega))
  have hsum_f : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 30 ∧ isSub ((1 <<< p) - 1) x = true) →
      sumWm (xs.map f) = sumWm xs := by
    intro xs; induction xs with
    | nil => intro _; simp [sumWm]
    | cons x rest ih => simp only [List.map_cons, sumWm]; intro hs; rw [hwf x (hs x List.mem_cons_self), ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
  have hfinj : ∀ a b, 1 ≤ a ∧ a ≤ 30 ∧ isSub ((1 <<< p) - 1) a = true → 1 ≤ b ∧ b ≤ 30 ∧ isSub ((1 <<< p) - 1) b = true →
      f a = f b → a = b := by
    intro a b ha hb he
    have hc : ∀ p0, 1 ≤ p0 ∧ p0 ≤ 4 →
        (List.range 31).all (fun a0 => (List.range 31).all (fun b0 =>
          if a0 != 0 && b0 != 0 && isSub ((1 <<< p0) - 1) a0 && isSub ((1 <<< p0) - 1) b0 && (compMask5 a0 >>> p0 == compMask5 b0 >>> p0) then a0 == b0 else true)) = true := by
      intro p0 hp0; have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    have hres := List.all_eq_true.mp (List.all_eq_true.mp (hc p hp) a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
    simpa [f, show a ≠ 0 from by omega, show b ≠ 0 from by omega, ha.2.2, hb.2.2, he] using hres
  have hfsub : ∀ a b, 1 ≤ a ∧ a ≤ 30 ∧ isSub ((1 <<< p) - 1) a = true → 1 ≤ b ∧ b ≤ 30 ∧ isSub ((1 <<< p) - 1) b = true →
      isSub (f a) (f b) = isSub b a := by
    intro a b ha hb
    have hc : ∀ p0, 1 ≤ p0 ∧ p0 ≤ 4 →
        (List.range 31).all (fun a0 => (List.range 31).all (fun b0 =>
          if a0 != 0 && b0 != 0 && isSub ((1 <<< p0) - 1) a0 && isSub ((1 <<< p0) - 1) b0 then
            isSub (compMask5 a0 >>> p0) (compMask5 b0 >>> p0) == isSub b0 a0
          else true)) = true := by
      intro p0 hp0; have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    have hres := List.all_eq_true.mp (List.all_eq_true.mp (hc p hp) a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
    simpa [f, show a ≠ 0 from by omega, show b ≠ 0 from by omega, ha.2.2, hb.2.2] using hres
  have hnd_c : (A.map f).Nodup := by
    induction A with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2 (fun y hy => hsub y (List.mem_cons_of_mem x hy)) (fun a ha b hb hne => hac a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne)⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact (List.nodup_cons.mp hnd).1 ((hfinj y x (hsub y (List.mem_cons_of_mem x hy)) (hsub x List.mem_cons_self) he) ▸ hy)
  have hac_c : isAntichainProp (A.map f) := fun a ha b hb hne => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have h := hac u hu v hv (fun e => hne (e ▸ rfl))
    simp only [isComp, hfsub u v (hsub u hu) (hsub v hv), hfsub v u (hsub v hv) (hsub u hu), Bool.or_comm]
    exact h
  rw [← hsum_f A hsub]
  exact lym_b5_sub_le (5 - p) ⟨by omega, by omega⟩ (A.map f) hnd_c
    (fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hf_lt x (hsub x hx)) hac_c

-- ============================================================
-- B_5 maxACW checker (for cut-vertex B1 = 7: max = 25)
-- ============================================================

private def maxACW_b5 (pool : List Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match pool with
    | [] => acc
    | x :: rest =>
      Nat.max (maxACW_b5 rest f acc)
              (maxACW_b5 (rest.filter (fun y => !isComp x y)) f (acc + wm x))

private theorem maxACW_b5_sound (fuel : Nat) (pool A : List Nat) (hlen : pool.length ≤ fuel)
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ pool) (hac : isAntichainProp A) :
    ∀ acc : Nat, acc + sumWm A ≤ maxACW_b5 pool fuel acc := by
  induction fuel generalizing pool A with
  | zero =>
    intro acc
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have : A = [] := by cases A with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    subst this; simp [maxACW_b5, sumWm]
  | succ f ih =>
    intro acc
    cases pool with
    | nil =>
      have : A = [] := by cases A with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
      subst this; simp [maxACW_b5, sumWm]
    | cons x rest =>
      simp only [maxACW_b5]
      have hr_len : rest.length ≤ f := by simp only [List.length_cons] at hlen; omega
      by_cases hxA : x ∈ A
      · have hfilt_len : (rest.filter (fun y => !isComp x y)).length ≤ f :=
          Nat.le_trans (List.length_filter_le _ _) hr_len
        have hA'_sub : ∀ z ∈ A.erase x, z ∈ rest.filter (fun y => !isComp x y) := fun z hz => by
          have hz_ne := (List.Nodup.mem_erase_iff hnd).mp hz |>.1
          have hz_A := (List.Nodup.mem_erase_iff hnd).mp hz |>.2
          have hz_r : z ∈ rest := by
            rcases List.mem_cons.mp (hsub z hz_A) with rfl | h; exact absurd rfl hz_ne; exact h
          exact List.mem_filter.mpr ⟨hz_r, by simp [hac x hxA z hz_A (Ne.symm hz_ne)]⟩
        have hsum_er : sumWm A = wm x + sumWm (A.erase x) := by
          have hrem : ∀ (zs : List Nat), x ∈ zs → sumWm zs = wm x + sumWm (zs.erase x) := by
            intro zs; induction zs with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro h
              by_cases hzx : z = x
              · subst hzx; simp [sumWm, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have h' : x ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm hzx)
                simp only [sumWm, List.erase_cons, hne, Bool.false_eq_true, ite_false, ihz h']; omega
          exact hrem A hxA
        have hih := ih (rest.filter (fun y => !isComp x y)) (A.erase x) hfilt_len (hnd.erase x) hA'_sub
          (fun a ha b hb hne => hac a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hne) (acc + wm x)
        have hle : acc + sumWm A ≤ maxACW_b5 (rest.filter (fun y => !isComp x y)) f (acc + wm x) := by omega
        exact Nat.le_trans hle (Nat.le_max_right _ _)
      · have hih := ih rest A hr_len hnd (fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with rfl | h; exact absurd hz hxA; exact h) hac acc
        exact Nat.le_trans hih (Nat.le_max_left _ _)

private theorem b5_cutB7_RI_cert :
    maxACW_b5 (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter
      (fun z => !isSub z 7 && (z == 15 || !isComp z 15))) 16 0 ≤ 25 := by decide

-- ============================================================
-- B_5 cut-vertex theorem: B1 in F with strict upper => sumWm F <= 47
-- ============================================================

private theorem b5_perm_mem (p : Nat → Nat) (hp : isPerm7 p) (hp5 : p 5 = 5) (hp6 : p 6 = 6)
    (x : Nat) (hx : 1 ≤ x ∧ x ≤ 30) : 1 ≤ permMask7 p x ∧ permMask7 p x ≤ 30 := by
  have h1 := permMask7_mem_b7 p hp hx.1 (by omega)
  have hlt32 : permMask7 p x < 32 := by
    have htb : ∀ k, 5 ≤ k → (permMask7 p x).testBit k = false := fun k hk => by
      by_cases hk7 : k < 7
      · have hk56 : k = 5 ∨ k = 6 := by omega
        rcases hk56 with rfl | rfl
        · rw [← hp5, permMask7_testBit_at p hp x 5 (by decide)]
          exact Nat.testBit_lt_two_pow (by omega : x < 2 ^ 5)
        · rw [← hp6, permMask7_testBit_at p hp x 6 (by decide)]
          exact Nat.testBit_lt_two_pow (by omega : x < 2 ^ 6)
      · exact permMask7_testBit_ge p hp x k (by omega)
    apply Classical.byContradiction; intro hge
    have hlt128 := permMask7_lt_128 p hp x
    have hc : (List.range' 32 96).all (fun t => t.testBit 5 || t.testBit 6) = true := by decide
    have hm := List.all_eq_true.mp hc (permMask7 p x) (List.mem_range'.mpr ⟨permMask7 p x - 32, by omega, by omega⟩)
    rcases Bool.or_eq_true _ _ |>.mp hm with h5 | h6
    · have := htb 5 (by decide); rw [h5] at this; cases this
    · have := htb 6 (by decide); rw [h6] at this; cases this
  have hne31 : permMask7 p x ≠ 31 := fun he => by
    have hp31 : permMask7 p 31 = 31 := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 5
      · have hpk : ∃ j, j < 5 ∧ p j = k := by
          apply Classical.byContradiction; intro hn
          have hsurj : ∃ j, j < 7 ∧ p j = k := by
            let img := ([0,1,2,3,4,5,6] : List Nat).map p
            have hnd7 : img.Nodup := map_nodup_of_inj (by decide : ([0,1,2,3,4,5,6] : List Nat).Nodup)
              (fun a ha b hb h => hp.2 a b (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega)
                (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega) h)
            have hsub7 : ∀ z ∈ img, z ∈ ([0,1,2,3,4,5,6] : List Nat) := fun z hz => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
              have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
              have := hp.1 j hj7; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            have hmem_k : k ∈ img := by
              apply Classical.byContradiction; intro hnk
              have hsub6 : ∀ z ∈ img, z ∈ ([0,1,2,3,4,5,6] : List Nat).erase k := fun z hz =>
                (List.mem_erase_of_ne (fun (e : z = k) => hnk (e ▸ hz))).mpr (hsub7 z hz)
              have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length := by
                intro xs; induction xs with
                | nil => intro _ _ _; simp
                | cons a rs ih =>
                  intro ys hnd' hs
                  have h1 := hs a List.mem_cons_self
                  have hr := ih (ys.erase a) (List.nodup_cons.mp hnd').2 (fun z hz =>
                    (List.mem_erase_of_ne (fun (e : z = a) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem a hz)))
                  have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
                  simp only [List.length_cons] at *; omega
              have hl := hlen_le img (([0,1,2,3,4,5,6] : List Nat).erase k) hnd7 hsub6
              have her := List.length_erase_of_mem (show k ∈ ([0,1,2,3,4,5,6] : List Nat) by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
              have : img.length = 7 := by simp [img]
              have h7 : ([0,1,2,3,4,5,6] : List Nat).length = 7 := rfl; omega
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem_k
            exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega, rfl⟩
          obtain ⟨j, hj7, hjp⟩ := hsurj
          by_cases hj5 : j < 5
          · exact hn ⟨j, hj5, hjp⟩
          · have : j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl <;> omega
        obtain ⟨j, hj5, rfl⟩ := hpk
        rw [permMask7_testBit_at p hp 31 j (by omega)]
        have hpj_b : (31 : Nat).testBit (p j) = true := by change (2 ^ 5 - 1).testBit (p j) = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        have hj_b : (31 : Nat).testBit j = true := by change (2 ^ 5 - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj5
        rw [hpj_b, hj_b]
      · by_cases hk7 : k < 7
        · have : k = 5 ∨ k = 6 := by omega
          rcases this with rfl | rfl
          · rw [show (5 : Nat) = p 5 from hp5.symm, permMask7_testBit_at p hp 31 5 (by decide)]
            rw [hp5]
          · rw [show (6 : Nat) = p 6 from hp6.symm, permMask7_testBit_at p hp 31 6 (by decide)]
            rw [hp6]
        · rw [permMask7_testBit_ge p hp 31 k (by omega)]
          have hpow7 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 7) hpow7)).symm
    have hxe := permMask7_inj p hp x 31 (by omega) (by decide) (he.trans hp31.symm)
    omega
  exact ⟨h1.1, by omega⟩

private theorem b5_sumWm_perm (p : Nat → Nat) (hp : isPerm7 p) (hp5 : p 5 = 5) (hp6 : p 6 = 6)
    (xs : List Nat) (hsub : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 30) :
    sumWm (xs.map (permMask7 p)) = sumWm xs := by
  have hpc5_7 : ∀ m, m ≤ 31 → popCount5 m = popCount7 m := fun m hm => by
    have hc : (List.range 32).all (fun t => popCount5 t == popCount7 t) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hc m (List.mem_range.mpr (by omega)))
  induction xs with
  | nil => simp [sumWm]
  | cons x rest ih =>
    have hx := hsub x List.mem_cons_self
    have hpx := b5_perm_mem p hp hp5 hp6 x hx
    have hweq : wm (permMask7 p x) = wm x := by
      simp only [wm, hpc5_7 _ (by omega : permMask7 p x ≤ 31), hpc5_7 _ (by omega : x ≤ 31), permMask7_popCount7 p hp x]
    simp only [List.map_cons, sumWm, hweq, ih (fun y hy => hsub y (List.mem_cons_of_mem x hy))]

private theorem b5_cutB_le_47 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 30) (hfb : isFishburnProp F)
    (B1 : Nat) (hB1 : 1 ≤ B1 ∧ B1 ≤ 30) (hup : ∃ y ∈ F, isLt B1 y = true)
    (hnm : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x B1 = true) : sumWm F ≤ 47 := by
  -- Map B1 -> (1 <<< b) - 1 via canonPerm7 B1 y (fixes 5, 6 since B1, y < 32? Use a direct p5!)
  have hsplit_cut : ∀ (G : List Nat) (Bk : Nat),
      G.Nodup → (∀ x ∈ G, 1 ≤ x ∧ x ≤ 30) → isFishburnProp G →
      (∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isSub x Bk = true) →
      sumWm G ≤ wm Bk + sumWm (G.filter (fun x => isLt x Bk)) + sumWm (G.filter (fun z => !isSub z Bk)) := by
    intro G Bk hndG _ _ _
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        sumWm xs ≤ (if Bk ∈ xs then wm Bk else 0) +
          sumWm (xs.filter (fun x => isLt x Bk)) + sumWm (xs.filter (fun z => !isSub z Bk)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumWm]
      | cons x rest ih =>
        intro hnd'
        have hr := ih (List.nodup_cons.mp hnd').2
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hxB : x = Bk
        · subst hxB
          simp only [sumWm, List.filter_cons, show isLt x x = false from by simp [isLt],
            show (!isSub x x) = false from by simp [isSub_refl], Bool.false_eq_true, ite_false,
            List.mem_cons_self, ite_true] at hr ⊢
          simp only [hnot, ite_false, Nat.zero_add] at hr; omega
        · have hm : (Bk ∈ x :: rest) ↔ (Bk ∈ rest) := by simp [Ne.symm hxB]
          by_cases hs : isSub x Bk = true
          · have hlt : isLt x Bk = true := by simp [isLt, hxB, hs]
            simp only [sumWm, List.filter_cons, hlt, hs, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
          · have hsf : isSub x Bk = false := by cases h : isSub x Bk; rfl; exact absurd h hs
            have hltf : isLt x Bk = false := by simp [isLt, hsf]
            simp only [sumWm, List.filter_cons, hltf, hsf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
    have := hgen G hndG; split at this <;> omega
  have hRI_ac_of : ∀ (G : List Nat) (Bk : Nat),
      (∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isSub x Bk = true) →
      isAntichainProp (G.filter (fun z => !isSub z Bk)) := fun G Bk hnmG a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a Bk = false := by simpa using ha'.2
    have hnb : isSub b Bk = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have := hnmG b hb'.1 ⟨a, ha'.1, by simp [isLt, hne.symm, h2]⟩; rw [hnb] at this; cases this
    · exfalso; have := hnmG a ha'.1 ⟨b, hb'.1, by simp [isLt, hne, h1]⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  -- Build a permutation of {0..4} fixing {5,6} that maps B1 to (1 <<< popCount5 B1) - 1!
  let gB := ([0, 1, 2, 3, 4] : List Nat).filter (fun k => B1.testBit k)
  let gO := ([0, 1, 2, 3, 4] : List Nat).filter (fun k => !B1.testBit k)
  let ord : List Nat := gB ++ gO ++ [5, 6]
  have hord_nd : ord.Nodup := by
    have hnd5 : ([0, 1, 2, 3, 4] : List Nat).Nodup := by decide
    have hd1 : ∀ x ∈ gB, ∀ y ∈ gO, x ≠ y := fun x hx y hy e => by
      subst e; have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2; simp [h1] at h2
    have hd2 : ∀ x ∈ gB ++ gO, ∀ y ∈ ([5, 6] : List Nat), x ≠ y := fun x hx y hy e => by
      subst e
      have hx5 : x < 5 := by
        rcases List.mem_append.mp hx with h1 | h2
        · have := (List.mem_filter.mp h1).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
        · have := (List.mem_filter.mp h2).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega
    exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd5.filter _, hnd5.filter _, hd1⟩, by decide, hd2⟩
  have hord_mem : ∀ k < 7, k ∈ ord := fun k hk => by
    by_cases hk5 : k < 5
    · have hk' : k ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      cases hkb : B1.testBit k
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hk', by simp [hkb]⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hk', hkb⟩))
    · have : k = 5 ∨ k = 6 := by omega
      rcases this with rfl|rfl <;> exact List.mem_append_right _ (by simp)
  have hlen_le_gen : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons x rest ih =>
      intro ys hnd' hs
      have h1 := hs x List.mem_cons_self
      have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
        (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
      have he := List.length_erase_of_mem h1
      have hpos := List.length_pos_of_mem h1
      simp only [List.length_cons] at *; omega
  have hord_len : ord.length = 7 := by
    have h1 := hlen_le_gen ord [0,1,2,3,4,5,6] hord_nd (fun x hx => by
      have := hlen_le_gen; rcases List.mem_append.mp hx with h1|h2
      · rcases List.mem_append.mp h1 with ha|hb
        · have := (List.mem_filter.mp ha).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
        · have := (List.mem_filter.mp hb).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢; omega)
    have h2 := hlen_le_gen [0,1,2,3,4,5,6] ord (by decide) (fun k hk => hord_mem k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega))
    have h7 : ([0,1,2,3,4,5,6] : List Nat).length = 7 := rfl; omega
  let p : Nat → Nat := fun k => ord.idxOf k
  have hp : isPerm7 p := ⟨
    fun k hk => by rw [← hord_len]; exact List.idxOf_lt_length_of_mem (hord_mem k hk),
    fun x y hx hy he => by
      have hx' := List.idxOf_lt_length_of_mem (hord_mem x hx)
      have hy' := List.idxOf_lt_length_of_mem (hord_mem y hy)
      rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']; congr 1⟩
  have hlen_gBgO : (gB ++ gO).length = 5 := by
    have h : ord.length = (gB ++ gO).length + 2 := by simp [ord, List.length_append]; omega
    omega
  have hp5 : p 5 = 5 := by
    have h5 : ord[5]'(by omega) = 5 := by
      simp only [ord, List.getElem_append_right (show (gB ++ gO).length ≤ 5 by omega), show 5 - (gB ++ gO).length = 0 from by omega]; rfl
    have hidx : ord.idxOf (ord[5]'(by omega)) = 5 := List.Nodup.idxOf_getElem hord_nd 5 (by omega)
    show ord.idxOf 5 = 5; rwa [h5] at hidx
  have hp6 : p 6 = 6 := by
    have h6 : ord[6]'(by omega) = 6 := by
      simp only [ord, List.getElem_append_right (show (gB ++ gO).length ≤ 6 by omega), show 6 - (gB ++ gO).length = 1 from by omega]; rfl
    have hidx : ord.idxOf (ord[6]'(by omega)) = 6 := List.Nodup.idxOf_getElem hord_nd 6 (by omega)
    show ord.idxOf 6 = 6; rwa [h6] at hidx
  have hpc5_len : gB.length = popCount5 B1 := by
    have hc : (List.range 32).all (fun t => (([0,1,2,3,4] : List Nat).filter (fun k => t.testBit k)).length == popCount5 t) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hc B1 (List.mem_range.mpr (by omega)))
  have hidx_app : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs → (xs ++ ys).idxOf x = xs.idxOf x := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a rest ih =>
      intro ys x hx; simp only [List.cons_append, List.idxOf_cons]
      by_cases hax : a = x; subst hax; simp
      simp only [beq_false_of_ne hax, Bool.false_eq_true, ite_false]
      exact congrArg (· + 1) (ih ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm hax)))
  have hmapB : permMask7 p B1 = (1 <<< popCount5 B1) - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hpow : ((1 <<< popCount5 B1) - 1).testBit k = decide (k < popCount5 B1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    rw [hpow]
    by_cases hk : k < 7
    · have hor_lt : ord[k]'(by omega) < 7 := by
        have hm := List.getElem_mem (show k < ord.length by omega)
        rcases List.mem_append.mp hm with h1|h2
        · rcases List.mem_append.mp h1 with ha|hb
          · have := (List.mem_filter.mp ha).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
          · have := (List.mem_filter.mp hb).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega
      have hpk : p (ord[k]'(by omega)) = k := List.Nodup.idxOf_getElem hord_nd k (by omega)
      rw [← hpk, permMask7_testBit_at p hp B1 _ hor_lt, hpk]
      by_cases hkb : k < popCount5 B1
      · simp only [hkb, decide_true]
        have hm : ord[k]'(by omega) ∈ gB := by
          have hk_gBgO : k < (gB ++ gO).length := by rw [← hpc5_len] at hkb; simp only [List.length_append]; omega
          have hk_gB : k < gB.length := by rw [hpc5_len]; exact hkb
          have : ord[k]'(by omega) = gB[k]'hk_gB := by
            have h1 : k < (gB ++ gO ++ [5, 6]).length := by simp only [ord] at hord_len; omega
            show (gB ++ gO ++ [5, 6])[k]'h1 = gB[k]'hk_gB
            rw [List.getElem_append_left hk_gBgO, List.getElem_append_left hk_gB]
          rw [this]; exact List.getElem_mem hk_gB
        exact (List.mem_filter.mp hm).2
      · simp only [hkb, decide_false]
        cases htb : B1.testBit (ord[k]'(by omega))
        · rfl
        · exfalso
          have hlt5 : ord[k]'(by omega) < 5 := Classical.byContradiction fun hge => by
            have hpow5 : 2 ^ 5 ≤ 2 ^ ord[k]'(by omega) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
            have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show B1 < 2 ^ 5 by omega) hpow5)
            rw [this] at htb; cases htb
          have hm : ord[k]'(by omega) ∈ gB := List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, htb⟩
          have hi := List.idxOf_lt_length_of_mem hm
          have heq : ord.idxOf (ord[k]'(by omega)) = gB.idxOf (ord[k]'(by omega)) := by
            show (gB ++ gO ++ [5, 6]).idxOf _ = gB.idxOf _
            rw [hidx_app (gB ++ gO) [5, 6] _ (List.mem_append_left _ hm), hidx_app gB gO _ hm]
          have hkp : k = p (ord[k]'(by omega)) := hpk.symm
          have : k = gB.idxOf (ord[k]'(by omega)) := hkp.trans heq
          omega
    · rw [permMask7_testBit_ge p hp B1 k (by omega)]
      have hpc5 : popCount5 B1 ≤ 5 := by
        have hc : (List.range 32).all (fun t => decide (popCount5 t ≤ 5)) = true := by decide
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hc B1 (List.mem_range.mpr (by omega)))
      simp [show ¬(k < popCount5 B1) from by omega]
  let G := F.map (permMask7 p)
  let Bk := (1 <<< popCount5 B1) - 1
  have hGnd : G.Nodup := map_nodup_of_inj hnd (fun a ha b hb he => permMask7_inj p hp a b (by have := (hsub a ha).2; omega) (by have := (hsub b hb).2; omega) he)
  have hGsub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 30 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact b5_perm_mem p hp hp5 hp6 u (hsub u hu)
  have hGfb : isFishburnProp G := isFishburnProp_perm7 p hp F (fun x hx => by have := (hsub x hx).2; omega) hfb
  have hGnm : ∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isSub x Bk = true := fun x hx ⟨w, hw, hlt⟩ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    rw [permMask7_isLt p hp u t (by have := (hsub u hu).2; omega) (by have := (hsub t ht).2; omega)] at hlt
    rw [show Bk = permMask7 p B1 from hmapB.symm, permMask7_isSub p hp u B1 (by have := (hsub u hu).2; omega) (by omega)]
    exact hnm u hu ⟨t, ht, hlt⟩
  have hGup : ∃ y ∈ G, isLt Bk y = true := by
    obtain ⟨y, hyF, hlt⟩ := hup
    exact ⟨permMask7 p y, List.mem_map.mpr ⟨y, hyF, rfl⟩,
      by rw [show Bk = permMask7 p B1 from hmapB.symm, permMask7_isLt p hp B1 y (by omega) (by have := (hsub y hyF).2; omega)]; exact hlt⟩
  have hsp := hsplit_cut G Bk hGnd hGsub hGfb hGnm
  have hRI_ac := hRI_ac_of G Bk hGnm
  have hpc_bnd : popCount5 B1 = 1 ∨ popCount5 B1 = 2 ∨ popCount5 B1 = 3 ∨ popCount5 B1 = 4 := by
    have hc : (List.range 31).all (fun t => if t == 0 then true else decide (1 ≤ popCount5 t ∧ popCount5 t ≤ 4)) = true := by decide
    have := List.all_eq_true.mp hc B1 (List.mem_range.mpr (by omega))
    have : 1 ≤ popCount5 B1 ∧ popCount5 B1 ≤ 4 := by simpa [show B1 ≠ 0 from by omega] using this
    omega
  rw [← b5_sumWm_perm p hp hp5 hp6 F hsub]
  rcases hpc_bnd with hk1 | hk2 | hk3 | hk4
  · -- |Bk| = 1 (Bk = 1): L = [], wm 1 = 5, RI <= 30 => 35 <= 47!
    have hL0 : sumWm (G.filter (fun x => isLt x Bk)) = 0 := by
      have : G.filter (fun x => isLt x Bk) = [] := by
        cases h : G.filter (fun x => isLt x Bk) with
        | nil => rfl
        | cons x xs =>
          have hx := List.mem_filter.mp (h ▸ List.mem_cons_self)
          have hxb := (hGsub x hx.1).1
          have hlt := hx.2; simp only [Bk, hk1] at hlt
          have hand := (isSub_iff_and x 1).mp (Bool.and_eq_true _ _ |>.mp hlt).2
          have hle := Nat.and_le_right (n := x) (m := 1)
          have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
      rw [this]; simp [sumWm]
    have hRI := lym_antichain_b5 (G.filter (fun z => !isSub z Bk)) (hGnd.filter _) (fun z hz => hGsub z (List.mem_filter.mp hz).1) hRI_ac
    have hwm1 : wm Bk = 5 := by rw [show Bk = 1 from by simp [Bk, hk1]]; decide
    have hBk1 : Bk = 1 := by simp [Bk, hk1]
    have hsum := b5_sumWm_perm p hp hp5 hp6 F hsub
    change sumWm G ≤ 47; omega
  · -- |Bk| = 2 (Bk = 3): L <= 10, wm 3 = 3, RI <= 30 => 43 <= 47!
    have hL10 : sumWm (G.filter (fun x => isLt x Bk)) ≤ 10 :=
      lym_b5_sub_le 2 ⟨by decide, by decide⟩ _ (hGnd.filter _) (fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hGsub x hx'.1
        have hlt := hx'.2; simp only [Bk, hk2] at hlt
        have hand := (isSub_iff_and x 3).mp (Bool.and_eq_true _ _ |>.mp hlt).2
        have hle := Nat.and_le_right (n := x) (m := 3)
        have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
        exact ⟨hxb.1, by show x < 4; omega, hxb.2⟩)
        (fun a ha b hb hne => by
          have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
          have ha3 : a = 1 ∨ a = 2 := by
            have h1 := (hGsub a ha'.1).1; have hl := ha'.2; simp only [Bk, hk2] at hl
            have hand := (isSub_iff_and a 3).mp (Bool.and_eq_true _ _ |>.mp hl).2
            have hle := Nat.and_le_right (n := a) (m := 3)
            have hne3 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
            omega
          have hb3 : b = 1 ∨ b = 2 := by
            have h1 := (hGsub b hb'.1).1; have hl := hb'.2; simp only [Bk, hk2] at hl
            have hand := (isSub_iff_and b 3).mp (Bool.and_eq_true _ _ |>.mp hl).2
            have hle := Nat.and_le_right (n := b) (m := 3)
            have hne3 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
            omega
          rcases ha3 with rfl|rfl <;> rcases hb3 with rfl|rfl <;> first | exact absurd rfl hne | decide)
    have hRI := lym_antichain_b5 (G.filter (fun z => !isSub z Bk)) (hGnd.filter _) (fun z hz => hGsub z (List.mem_filter.mp hz).1) hRI_ac
    have hwm3 : wm Bk = 3 := by rw [show Bk = 3 from by simp [Bk, hk2]]; decide
    have hsum := b5_sumWm_perm p hp hp5 hp6 F hsub
    change sumWm G ≤ 47; omega
  · -- |Bk| = 3 (Bk = 7): L <= 18, wm 7 = 3, RI <= 25 (via swap 3 <-> 4 if 15 not in G) => 46 <= 47!
    have hL15 : sumWm (G.filter (fun x => isLt x Bk)) ≤ 18 := by
      have hmemL : ∀ x ∈ G.filter (fun x => isLt x Bk), x ∈ ([1, 2, 4, 3, 5, 6] : List Nat) := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hGsub x hx'.1
        have hl := hx'.2; simp only [Bk, hk3] at hl
        have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 7)
        have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hmax_b3 : maxFB_b5 [1, 2, 4, 3, 5, 6] [] 6 0 ≤ 18 := by decide
      have hfbL : isFishburnProp (G.filter (fun x => isLt x Bk) ++ []) := by
        rw [List.append_nil]
        intro a ha b hb
        rcases hGfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl|hr
        · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
        · right; intro y hy; exact hr y (List.mem_filter.mp hy).1
      have hs := maxFB_b5_sound 6 [1, 2, 4, 3, 5, 6] (G.filter (fun x => isLt x Bk)) [] (by decide) (hGnd.filter _) hmemL hfbL 0
      simp only [Nat.zero_add] at hs
      exact Nat.le_trans hs hmax_b3
    have hRI25_of_15 : ∀ (H : List Nat), H.Nodup → (∀ x ∈ H, 1 ≤ x ∧ x ≤ 30) →
        (∀ x ∈ H, (∃ y ∈ H, isLt x y = true) → isSub x 7 = true) → 15 ∈ H →
        sumWm (H.filter (fun z => !isSub z 7)) ≤ 25 := fun H hndH hsubH hnmH h15 => by
      have hacH := hRI_ac_of H 7 hnmH
      have hmemRI : ∀ z ∈ H.filter (fun z => !isSub z 7),
          z ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter
            (fun z => !isSub z 7 && (z == 15 || !isComp z 15)) := fun z hz => by
        have hz' := List.mem_filter.mp hz; have hzb := hsubH z hz'.1
        refine List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
        have hok : (z == 15 || !isComp z 15) = true := by
          by_cases he : z = 15; simp [he]
          simp [hacH z hz 15 (List.mem_filter.mpr ⟨h15, by decide⟩) he]
        simp [hz'.2, hok]
      have hs := maxACW_b5_sound 16 _ (H.filter (fun z => !isSub z 7)) (by decide) (hndH.filter _) hmemRI hacH 0
      simp only [Nat.zero_add] at hs
      exact Nat.le_trans hs b5_cutB7_RI_cert
    have hwm7 : wm Bk = 3 := by rw [show Bk = 7 from by simp [Bk, hk3]]; decide
    by_cases h15 : 15 ∈ G
    · have hRI25 := hRI25_of_15 G hGnd hGsub (by simpa [Bk, hk3] using hGnm) h15
      have hBk7 : Bk = 7 := by simp [Bk, hk3]
      rw [hBk7] at hsp hL15 hwm7; change sumWm G ≤ 47; omega
    · obtain ⟨y, hyG, hygt⟩ := hGup
      have hBk7 : Bk = 7 := by simp [Bk, hk3]
      rw [hBk7] at hygt
      have hy23 : y = 23 := by
        have hyb := hGsub y hyG
        have hc : (List.range 31).all (fun t => if isLt 7 t then t == 15 || t == 23 else true) = true := by decide
        have hr := List.all_eq_true.mp hc y (List.mem_range.mpr (by omega))
        simp only [hygt, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
        rcases hr with rfl | rfl; exact absurd hyG h15; rfl
      let q := swapPerm7 3 4
      have hq : isPerm7 q := swapPerm7_isPerm7 3 4 (by decide) (by decide)
      have hq5 : q 5 = 5 := by decide
      have hq6 : q 6 = 6 := by decide
      let H := G.map (permMask7 q)
      have hHnd : H.Nodup := map_nodup_of_inj hGnd (fun a ha b hb he => permMask7_inj q hq a b (by have := (hGsub a ha).2; omega) (by have := (hGsub b hb).2; omega) he)
      have hHsub : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 30 := fun x hx => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact b5_perm_mem q hq hq5 hq6 u (hGsub u hu)
      have hHfb : isFishburnProp H := isFishburnProp_perm7 q hq G (fun x hx => by have := (hGsub x hx).2; omega) hGfb
      have hHnm : ∀ x ∈ H, (∃ z ∈ H, isLt x z = true) → isSub x 7 = true := fun x hx ⟨w, hw, hlt⟩ => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        rw [permMask7_isLt q hq u t (by have := (hGsub u hu).2; omega) (by have := (hGsub t ht).2; omega)] at hlt
        rw [show (7 : Nat) = permMask7 q 7 from by decide, permMask7_isSub q hq u 7 (by have := (hGsub u hu).2; omega) (by decide)]
        rw [← hBk7]; exact hGnm u hu ⟨t, ht, hlt⟩
      have h15H : 15 ∈ H := List.mem_map.mpr ⟨23, hy23 ▸ hyG, by decide⟩
      have hHsp := hsplit_cut H 7 hHnd hHsub hHfb hHnm
      have hHRI := hRI25_of_15 H hHnd hHsub hHnm h15H
      have hHL : sumWm (H.filter (fun x => isLt x 7)) ≤ 18 := by
        have hmemL : ∀ x ∈ H.filter (fun x => isLt x 7), x ∈ ([1, 2, 4, 3, 5, 6] : List Nat) := fun x hx => by
          have hx' := List.mem_filter.mp hx; have hxb := hHsub x hx'.1; have hl := hx'.2
          have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hl).2
          have hle := Nat.and_le_right (n := x) (m := 7)
          have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hmax_b3 : maxFB_b5 [1, 2, 4, 3, 5, 6] [] 6 0 ≤ 18 := by decide
        have hfbL : isFishburnProp (H.filter (fun x => isLt x 7) ++ []) := by
          rw [List.append_nil]
          intro a ha b hb
          rcases hHfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl|hr
          · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
          · right; intro y hy; exact hr y (List.mem_filter.mp hy).1
        have hs := maxFB_b5_sound 6 [1, 2, 4, 3, 5, 6] (H.filter (fun x => isLt x 7)) [] (by decide) (hHnd.filter _) hmemL hfbL 0
        simp only [Nat.zero_add] at hs
        exact Nat.le_trans hs hmax_b3
      have hwm7' : wm 7 = 3 := by decide
      rw [← b5_sumWm_perm q hq hq5 hq6 G hGsub]
      change sumWm H ≤ 47; omega
  · -- |Bk| = 4 (Bk = 15): impossible since strict_up(15) = [] in B_5!
    exfalso; obtain ⟨y, hyG, hlt⟩ := hGup
    have hBk15 : Bk = 15 := by simp [Bk, hk4]
    rw [hBk15] at hlt
    have hyb := (hGsub y hyG).2
    have hc : (List.range 31).all (fun t => !isLt 15 t) = true := by decide
    have := List.all_eq_true.mp hc y (List.mem_range.mpr (by omega)); simp [hlt] at this

theorem b5_fishburn_le_47 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 30) (hfb : isFishburnProp F) : sumWm F ≤ 47 := by
  have hb32 : ∀ x ∈ F, x < 32 := fun x hx => by have := (hsub x hx).2; omega
  by_cases hchain : ∃ x ∈ F, ∃ y ∈ F, isLt x y = true
  · -- Pick min nonempty upset x1 and min nonempty downset y1
    have hminU : ∃ x1 ∈ F, (∃ y ∈ F, isLt x1 y = true) ∧
        ∀ c ∈ F, (∃ y ∈ F, isLt c y = true) → ∀ y ∈ F, isLt x1 y = true → isLt c y = true := by
      let cands := F.filter (fun x => F.any (fun y => isLt x y))
      have hc_ne : cands ≠ [] := fun he => by
        obtain ⟨x, hx, y, hy, hlt⟩ := hchain
        have : x ∈ cands := List.mem_filter.mpr ⟨hx, List.any_eq_true.mpr ⟨y, hy, hlt⟩⟩
        rw [he] at this; cases this
      have hmin_l : ∀ (xs : List Nat), xs ≠ [] → (∀ x ∈ xs, x ∈ F) →
          ∃ m ∈ xs, ∀ c ∈ xs, ∀ y ∈ F, isLt m y = true → isLt c y = true := by
        intro xs; induction xs with
        | nil => intro h; exact absurd rfl h
        | cons x rest ih =>
          intro _ hs
          cases rest with
          | nil => exact ⟨x, List.mem_cons_self, fun c hc => by rcases List.mem_cons.mp hc with rfl|h'; exact fun _ _ h => h; cases h'⟩
          | cons r rs =>
            obtain ⟨m, hm, hmin⟩ := ih (by simp) (fun z hz => hs z (List.mem_cons_of_mem x hz))
            rcases hfb x (hs x List.mem_cons_self) m (hs m (List.mem_cons_of_mem x hm)) with hl | hr
            · refine ⟨x, List.mem_cons_self, fun c hc y hy hlt => ?_⟩
              rcases List.mem_cons.mp hc with rfl | hc'; exact hlt; exact hmin c hc' y hy (hl y hy hlt)
            · refine ⟨m, List.mem_cons_of_mem x hm, fun c hc y hy hlt => ?_⟩
              rcases List.mem_cons.mp hc with rfl | hc'; exact hr y hy hlt; exact hmin c hc' y hy hlt
      obtain ⟨x1, hx1c, hx1m⟩ := hmin_l cands hc_ne (fun x hx => (List.mem_filter.mp hx).1)
      have hx1' := List.mem_filter.mp hx1c
      exact ⟨x1, hx1'.1, List.any_eq_true.mp hx1'.2, fun c hc hcu => hx1m c (List.mem_filter.mpr ⟨hc, List.any_eq_true.mpr hcu⟩)⟩
    have hminD : ∃ y1 ∈ F, (∃ x ∈ F, isLt x y1 = true) ∧
        ∀ d ∈ F, (∃ x ∈ F, isLt x d = true) → ∀ x ∈ F, isLt x y1 = true → isLt x d = true := by
      let cands := F.filter (fun y => F.any (fun x => isLt x y))
      have hc_ne : cands ≠ [] := fun he => by
        obtain ⟨x, hx, y, hy, hlt⟩ := hchain
        have : y ∈ cands := List.mem_filter.mpr ⟨hy, List.any_eq_true.mpr ⟨x, hx, hlt⟩⟩
        rw [he] at this; cases this
      have hcomp_fb : ∀ a ∈ F, ∀ b ∈ F,
          (∀ x ∈ F, isLt x a = true → isLt x b = true) ∨ (∀ x ∈ F, isLt x b = true → isLt x a = true) :=
        fun a ha b hb => by
          apply Classical.byContradiction; intro hno
          have h1 : ∃ x ∈ F, isLt x a = true ∧ isLt x b = false := by
            apply Classical.byContradiction; intro hn
            exact hno (Or.inl fun x hx hxa => by cases hxb : isLt x b; exact absurd ⟨x, hx, hxa, hxb⟩ hn; rfl)
          have h2 : ∃ y ∈ F, isLt y b = true ∧ isLt y a = false := by
            apply Classical.byContradiction; intro hn
            exact hno (Or.inr fun y hy hyb => by cases hya : isLt y a; exact absurd ⟨y, hy, hyb, hya⟩ hn; rfl)
          obtain ⟨x, hx, hxa, hxb⟩ := h1; obtain ⟨y, hy, hyb, hya⟩ := h2
          rcases hfb x hx y hy with hl | hr
          · have := hl a ha hxa; rw [hya] at this; cases this
          · have := hr b hb hyb; rw [hxb] at this; cases this
      have hmin_l : ∀ (xs : List Nat), xs ≠ [] → (∀ y ∈ xs, y ∈ F) →
          ∃ m ∈ xs, ∀ d ∈ xs, ∀ x ∈ F, isLt x m = true → isLt x d = true := by
        intro xs; induction xs with
        | nil => intro h; exact absurd rfl h
        | cons y rest ih =>
          intro _ hs
          cases rest with
          | nil => exact ⟨y, List.mem_cons_self, fun d hd => by rcases List.mem_cons.mp hd with rfl|h'; exact fun _ _ h => h; cases h'⟩
          | cons r rs =>
            obtain ⟨m, hm, hmin⟩ := ih (by simp) (fun z hz => hs z (List.mem_cons_of_mem y hz))
            rcases hcomp_fb y (hs y List.mem_cons_self) m (hs m (List.mem_cons_of_mem y hm)) with hl | hr
            · refine ⟨y, List.mem_cons_self, fun d hd x hx hlt => ?_⟩
              rcases List.mem_cons.mp hd with rfl | hd'; exact hlt; exact hmin d hd' x hx (hl x hx hlt)
            · refine ⟨m, List.mem_cons_of_mem y hm, fun d hd x hx hlt => ?_⟩
              rcases List.mem_cons.mp hd with rfl | hd'; exact hr x hx hlt; exact hmin d hd' x hx hlt
      obtain ⟨y1, hy1c, hy1m⟩ := hmin_l cands hc_ne (fun y hy => (List.mem_filter.mp hy).1)
      have hy1' := List.mem_filter.mp hy1c
      exact ⟨y1, hy1'.1, List.any_eq_true.mp hy1'.2, fun d hd hdu => hy1m d (List.mem_filter.mpr ⟨hd, List.any_eq_true.mpr hdu⟩)⟩
    obtain ⟨x1, hx1F, ⟨y0, hy0F, hlt0⟩, hx1_min⟩ := hminU
    obtain ⟨y1, hy1F, ⟨x0, hx0F, hltD0⟩, hy1_min⟩ := hminD
    let U1 := F.filter (fun y => isLt x1 y)
    let D1 := F.filter (fun x => isLt x y1)
    let B1 := U1.foldl (fun a y => a &&& y) 31
    let A1 := D1.foldl (fun a x => a ||| x) 0
    have hU1_ne : U1 ≠ [] := fun he => by have : y0 ∈ U1 := List.mem_filter.mpr ⟨hy0F, hlt0⟩; rw [he] at this; cases this
    have hB1_props : (∀ y ∈ U1, isSub B1 y = true) ∧ (∀ z, (∀ y ∈ U1, isSub z y = true) → isSub z B1 = true) := by
      have hgen : ∀ (xs : List Nat) (acc : Nat),
          (∀ y ∈ xs, isSub (xs.foldl (fun a y => a &&& y) acc) y = true) ∧
          isSub (xs.foldl (fun a y => a &&& y) acc) acc = true ∧
          (∀ z, isSub z acc = true → (∀ y ∈ xs, isSub z y = true) → isSub z (xs.foldl (fun a y => a &&& y) acc) = true) := by
        intro xs; induction xs with
        | nil => intro acc; exact ⟨by simp, isSub_refl acc, fun _ hz _ => hz⟩
        | cons y ys ih =>
          intro acc; obtain ⟨h1, h2, h3⟩ := ih (acc &&& y)
          refine ⟨fun w hw => ?_, isSub_trans h2 (by rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; cases acc.testBit k <;> cases y.testBit k <;> rfl), fun z hza hz => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact isSub_trans h2 (by rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; cases acc.testBit k <;> cases w.testBit k <;> rfl)
            · exact h1 w hw'
          · exact h3 z (by rw [isSub_iff_and] at hza ⊢; have hzy := (isSub_iff_and z y).mp (hz y List.mem_cons_self); rw [← Nat.and_assoc, hza, hzy]) (fun w hw => hz w (List.mem_cons_of_mem y hw))
      have h31 : ∀ z, z < 32 → isSub z 31 = true := fun z hz => List.all_eq_true.mp (by decide : (List.range 32).all (fun t => isSub t 31) = true) z (List.mem_range.mpr hz)
      refine ⟨(hgen U1 31).1, fun z hz => ?_⟩
      have hzy := hz y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩)
      have hz32 : z < 32 := by have := (isSub_iff_and z y0).mp hzy; have := Nat.and_le_right (n := z) (m := y0); have := (hsub y0 hy0F).2; omega
      exact (hgen U1 31).2.2 z (h31 z hz32) hz
    have hA1_props : (∀ x ∈ D1, isSub x A1 = true) ∧ (∀ z, (∀ x ∈ D1, isSub x z = true) → isSub A1 z = true) := by
      have hgen : ∀ (xs : List Nat) (acc : Nat),
          (∀ x ∈ xs, isSub x (xs.foldl (fun a x => a ||| x) acc) = true) ∧
          isSub acc (xs.foldl (fun a x => a ||| x) acc) = true ∧
          (∀ z, isSub acc z = true → (∀ x ∈ xs, isSub x z = true) → isSub (xs.foldl (fun a x => a ||| x) acc) z = true) := by
        intro xs; induction xs with
        | nil => intro acc; exact ⟨by simp, isSub_refl acc, fun _ hz _ => hz⟩
        | cons x rest ih =>
          intro acc; obtain ⟨h1, h2, h3⟩ := ih (acc ||| x)
          refine ⟨fun w hw => ?_, isSub_trans (by rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_or]; cases acc.testBit k <;> simp) h2, fun z haz hz => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact isSub_trans (by rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_or]; cases w.testBit k <;> simp) h2
            · exact h1 w hw'
          · exact h3 z (by rw [isSub_iff_and] at haz ⊢; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_or]; have hxz := (isSub_iff_and x z).mp (hz x List.mem_cons_self); have h1' := congrArg (fun t => t.testBit k) haz; have h2' := congrArg (fun t => t.testBit k) hxz; rw [Nat.testBit_and] at h1' h2'; cases ha : acc.testBit k <;> cases hx : x.testBit k <;> cases hzk : z.testBit k <;> simp_all) (fun w hw => hz w (List.mem_cons_of_mem x hw))
      exact ⟨(hgen D1 0).1, fun z hz => (hgen D1 0).2.2 z (by simp [isSub]) hz⟩
    have hnm_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x B1 = true := fun x hx hxu =>
      hB1_props.2 x (fun y hy => (Bool.and_eq_true _ _ |>.mp (hx1_min x hx hxu y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)).2)
    have hnn_sub : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isSub A1 y = true := fun y hy hyu =>
      hA1_props.2 y (fun x hx => (Bool.and_eq_true _ _ |>.mp (hy1_min y hy hyu x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)).2)
    have hAB_sub : isSub A1 B1 = true := hA1_props.2 B1 (fun x hx => hnm_sub x (List.mem_filter.mp hx).1 ⟨y1, hy1F, (List.mem_filter.mp hx).2⟩)
    have hle_sub : ∀ a b, isSub a b = true → a ≤ b := fun a b h => by have := (isSub_iff_and a b).mp h; have := Nat.and_le_right (n := a) (m := b); omega
    have hA1_b5 : 1 ≤ A1 ∧ A1 ≤ 30 := by
      have h1 := hle_sub x0 A1 (hA1_props.1 x0 (List.mem_filter.mpr ⟨hx0F, hltD0⟩))
      have h2 := hle_sub A1 B1 hAB_sub
      have h3 := hle_sub B1 y0 (hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩))
      have := hsub x0 hx0F; have := hsub y0 hy0F; omega
    have hB1_b5 : 1 ≤ B1 ∧ B1 ≤ 30 := by
      have h2 := hle_sub A1 B1 hAB_sub
      have h3 := hle_sub B1 y0 (hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩))
      have := hsub y0 hy0F; omega
    -- Cut-vertex dispatch!
    by_cases hcutB : ∃ y ∈ F, isLt B1 y = true
    · exact b5_cutB_le_47 F hnd hsub hfb B1 hB1_b5 hcutB hnm_sub
    · by_cases hcutA : ∃ x ∈ F, isLt x A1 = true
      · have hcomp_mem : ∀ x, 1 ≤ x ∧ x ≤ 30 → 1 ≤ compMask5 x ∧ compMask5 x ≤ 30 := fun x hx => by
          have hc : (List.range 31).all (fun t => if t == 0 then true else decide (1 ≤ compMask5 t ∧ compMask5 t ≤ 30)) = true := by decide
          simpa [show x ≠ 0 from by omega] using List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
        have hcomp_invol : ∀ x, x ≤ 31 → compMask5 (compMask5 x) = x := fun x hx => by
          have hc : (List.range 32).all (fun t => compMask5 (compMask5 t) == t) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by omega)))
        have hc_nd : (F.map compMask5).Nodup := map_nodup_of_inj hnd (fun a ha b hb he => by
          have := congrArg compMask5 he; rwa [hcomp_invol a (by have := (hsub a ha).2; omega), hcomp_invol b (by have := (hsub b hb).2; omega)] at this)
        have hlt_rev : ∀ a b, a ≤ 31 → b ≤ 31 → isLt (compMask5 a) (compMask5 b) = isLt b a := fun a b ha hb => by
          simp only [isLt, b5_comp_sub_rev a b ha hb]
          by_cases he : a = b; subst he; simp
          have hne : compMask5 a ≠ compMask5 b := fun h => he (by have := congrArg compMask5 h; rwa [hcomp_invol a ha, hcomp_invol b hb] at this)
          simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr (Ne.symm he)]
        have hc_fb : isFishburnProp (F.map compMask5) := fun a ha b hb => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          apply Classical.byContradiction; intro hno
          have h1 : ∃ w ∈ F, isLt w u = true ∧ isLt w v = false := by
            apply Classical.byContradiction; intro hn
            exact hno (Or.inl fun z hz hzu => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              rw [hlt_rev u w (by have := (hsub u hu).2; omega) (by have := (hsub w hw).2; omega)] at hzu
              rw [hlt_rev v w (by have := (hsub v hv).2; omega) (by have := (hsub w hw).2; omega)]
              cases hwv : isLt w v; exact absurd ⟨w, hw, hzu, hwv⟩ hn; rfl)
          have h2 : ∃ t ∈ F, isLt t v = true ∧ isLt t u = false := by
            apply Classical.byContradiction; intro hn
            exact hno (Or.inr fun z hz hzv => by
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
              rw [hlt_rev v t (by have := (hsub v hv).2; omega) (by have := (hsub t ht).2; omega)] at hzv
              rw [hlt_rev u t (by have := (hsub u hu).2; omega) (by have := (hsub t ht).2; omega)]
              cases htu : isLt t u; exact absurd ⟨t, ht, hzv, htu⟩ hn; rfl)
          obtain ⟨w, hw, hwu, hwv⟩ := h1; obtain ⟨t, ht, htv, htu⟩ := h2
          rcases hfb w hw t ht with hl | hr
          · have := hl u hu hwu; rw [htu] at this; cases this
          · have := hr v hv htv; rw [hwv] at this; cases this
        obtain ⟨x, hxF, hxlt⟩ := hcutA
        rw [← sumWm_map_comp5 F (fun z hz => by have := (hsub z hz).2; omega)]
        exact b5_cutB_le_47 (F.map compMask5) hc_nd (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hcomp_mem u (hsub u hu))
          hc_fb (compMask5 A1) (hcomp_mem A1 hA1_b5)
          ⟨compMask5 x, List.mem_map.mpr ⟨x, hxF, rfl⟩, by rw [hlt_rev A1 x (by omega) (by have := (hsub x hxF).2; omega)]; exact hxlt⟩
          (fun z hz ⟨w, hw, hzw⟩ => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            rw [hlt_rev u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega)] at hzw
            rw [b5_comp_sub_rev u A1 (by have := (hsub u hu).2; omega) (by omega)]
            exact hnn_sub u hu ⟨v, hv, hzw⟩)
      · -- Non-cut case: A1 < B1 strictly (if A1 = B1, x0 <= A1 = B1 <= y0 forces x0 = y0)
        have hAB_ne : A1 ≠ B1 := fun he => by
          have hx0A := hA1_props.1 x0 (List.mem_filter.mpr ⟨hx0F, hltD0⟩)
          have hx1B := hnm_sub x1 hx1F ⟨y0, hy0F, hlt0⟩
          have hBy0 := hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩)
          have hx1_eq : x1 = A1 := Classical.byContradiction fun hne => hcutA ⟨x1, hx1F, by simp [isLt, hne, he ▸ hx1B]⟩
          have hy0_eq : y0 = B1 := Classical.byContradiction fun hne => hcutB ⟨y0, hy0F, by simp [isLt, Ne.symm hne, hBy0]⟩
          have : isLt y0 y0 = true := by rw [show x1 = y0 from hx1_eq.trans (he.trans hy0_eq.symm)] at hlt0; exact hlt0
          simp [isLt] at this
        have hAB_lt : isLt A1 B1 = true := by simp [isLt, hAB_ne, hAB_sub]
        have hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true := fun x hx hxu =>
          Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (fun e => hcutB (e ▸ hxu)), hnm_sub x hx hxu⟩
        have hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true := fun y hy hyu =>
          Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (fun e => hcutA (e ▸ hyu)), hnn_sub y hy hyu⟩
        let gA := ([0, 1, 2, 3, 4] : List Nat).filter (fun k => A1.testBit k)
        let gB := ([0, 1, 2, 3, 4] : List Nat).filter (fun k => !A1.testBit k && B1.testBit k)
        let gO := ([0, 1, 2, 3, 4] : List Nat).filter (fun k => !B1.testBit k)
        let ord : List Nat := gA ++ gB ++ gO ++ [5, 6]
        have hord_nd : ord.Nodup := by
          have hnd5 : ([0, 1, 2, 3, 4] : List Nat).Nodup := by decide
          have hdAB : ∀ x ∈ gA, ∀ y ∈ gB, x ≠ y := fun x hx y hy e => by
            subst e; have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2; simp [h1] at h2
          have hdO : ∀ x ∈ gA ++ gB, ∀ y ∈ gO, x ≠ y := fun x hx y hy e => by
            subst e; have h2 := (List.mem_filter.mp hy).2
            rcases List.mem_append.mp hx with ha | hb
            · have h1 := (List.mem_filter.mp ha).2
              have hB1 : B1.testBit x = true := by
                have hAsub := (isSub_iff_and A1 B1).mp hAB_sub
                have hAsub' := congrArg (fun t => t.testBit x) hAsub; rw [Nat.testBit_and, h1, Bool.true_and] at hAsub'; exact hAsub'
              simp [hB1] at h2
            · have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb).2).2; simp [h1] at h2
          have hd56 : ∀ x ∈ gA ++ gB ++ gO, ∀ y ∈ ([5, 6] : List Nat), x ≠ y := fun x hx y hy e => by
            subst e
            have hx5 : x < 5 := by
              rcases List.mem_append.mp hx with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · have := (List.mem_filter.mp h1).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
                · have := (List.mem_filter.mp h2).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
              · have := (List.mem_filter.mp h3).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega
          exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd5.filter _, hnd5.filter _, hdAB⟩, hnd5.filter _, hdO⟩, by decide, hd56⟩
        have hord_mem : ∀ k < 7, k ∈ ord := fun k hk => by
          by_cases hk5 : k < 5
          · have hk' : k ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            cases ha : A1.testBit k
            · cases hb : B1.testBit k
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hk', by simp [hb]⟩))
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hk', by simp [ha, hb]⟩)))
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hk', ha⟩)))
          · have : k = 5 ∨ k = 6 := by omega
            rcases this with rfl|rfl <;> exact List.mem_append_right _ (by simp)
        have hlen_le_gen : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons x rest ih =>
            intro ys hnd' hs
            have h1 := hs x List.mem_cons_self
            have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
            have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
            simp only [List.length_cons] at *; omega
        have hord_len : ord.length = 7 := by
          have h1 := hlen_le_gen ord [0,1,2,3,4,5,6] hord_nd (fun x hx => by
            rcases List.mem_append.mp hx with h123 | h4
            · rcases List.mem_append.mp h123 with h12 | h3
              · rcases List.mem_append.mp h12 with ha | hb
                · have := (List.mem_filter.mp ha).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
                · have := (List.mem_filter.mp hb).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
              · have := (List.mem_filter.mp h3).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; omega)
          have h2 := hlen_le_gen [0,1,2,3,4,5,6] ord (by decide) (fun k hk => hord_mem k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega))
          have h7 : ([0,1,2,3,4,5,6] : List Nat).length = 7 := rfl; omega
        let p : Nat → Nat := fun k => ord.idxOf k
        have hp : isPerm7 p := ⟨
          fun k hk => by rw [← hord_len]; exact List.idxOf_lt_length_of_mem (hord_mem k hk),
          fun x y hx hy he => by
            have hx' := List.idxOf_lt_length_of_mem (hord_mem x hx)
            have hy' := List.idxOf_lt_length_of_mem (hord_mem y hy)
            rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']; congr 1⟩
        have hlen_prefix : (gA ++ gB ++ gO).length = 5 := by
          have h : ord.length = (gA ++ gB ++ gO).length + 2 := by show ((gA ++ gB ++ gO) ++ [5, 6]).length = _; rw [List.length_append]; rfl
          omega
        have hp5 : p 5 = 5 := by
          have h5 : ord[5]'(by omega) = 5 := by
            simp only [ord, List.getElem_append_right (show (gA ++ gB ++ gO).length ≤ 5 by omega), show 5 - (gA ++ gB ++ gO).length = 0 from by omega]; rfl
          have hidx : ord.idxOf (ord[5]'(by omega)) = 5 := List.Nodup.idxOf_getElem hord_nd 5 (by omega)
          show ord.idxOf 5 = 5; rwa [h5] at hidx
        have hp6 : p 6 = 6 := by
          have h6 : ord[6]'(by omega) = 6 := by
            simp only [ord, List.getElem_append_right (show (gA ++ gB ++ gO).length ≤ 6 by omega), show 6 - (gA ++ gB ++ gO).length = 1 from by omega]; rfl
          have hidx : ord.idxOf (ord[6]'(by omega)) = 6 := List.Nodup.idxOf_getElem hord_nd 6 (by omega)
          show ord.idxOf 6 = 6; rwa [h6] at hidx
        have hidx_app : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs → (xs ++ ys).idxOf x = xs.idxOf x := by
          intro xs; induction xs with
          | nil => intro _ _ h; cases h
          | cons a rest ih =>
            intro ys x hx; simp only [List.cons_append, List.idxOf_cons]
            by_cases hax : a = x; subst hax; simp
            simp only [beq_false_of_ne hax, Bool.false_eq_true, ite_false]
            exact congrArg (· + 1) (ih ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm hax)))
        have hord_lt7 : ∀ (k : Nat) (hk : k < ord.length), ord[k]'hk < 7 := fun k hk => by
          have hm := List.getElem_mem hk
          rcases List.mem_append.mp hm with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with ha | hb
              · have := (List.mem_filter.mp ha).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
              · have := (List.mem_filter.mp hb).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
            · have := (List.mem_filter.mp h3).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; omega
        let a := gA.length
        let b := (gA ++ gB).length
        have hmapA : permMask7 p A1 = (1 <<< a) - 1 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          by_cases hk : k < 7
          · have hpk : p (ord[k]'(by omega)) = k := List.Nodup.idxOf_getElem hord_nd k (by omega)
            rw [← hpk, permMask7_testBit_at p hp A1 _ (hord_lt7 k (by omega)), hpk]
            by_cases hka : k < a
            · simp only [hka, decide_true]
              have hk1 : k < (gA ++ gB ++ gO).length := by have hlen5 := hlen_prefix; simp only [List.length_append] at hlen5; omega
              have hk2 : k < (gA ++ gB).length := by rw [List.length_append]; omega
              have : ord[k]'(by omega) = gA[k]'hka := by
                have hk_o : k < (gA ++ gB ++ gO ++ [5, 6]).length := by show k < ord.length; omega
                show (gA ++ gB ++ gO ++ [5, 6])[k]'hk_o = gA[k]'hka
                rw [List.getElem_append_left hk1, List.getElem_append_left hk2, List.getElem_append_left hka]
              rw [this]; exact (List.mem_filter.mp (List.getElem_mem hka)).2
            · simp only [hka, decide_false]
              cases htb : A1.testBit (ord[k]'(by omega))
              · rfl
              · exfalso
                have hlt5 : ord[k]'(by omega) < 5 := Classical.byContradiction fun hge => by
                  have hge' : 5 ≤ ord[k]'(by omega) := by omega
                  have hpow5 : 2 ^ 5 ≤ 2 ^ ord[k]'(by omega) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
                  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show A1 < 2 ^ 5 by change A1 < 32; omega) hpow5)
                  rw [this] at htb; cases htb
                have hm : ord[k]'(by omega) ∈ gA := List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, htb⟩
                have hi := List.idxOf_lt_length_of_mem hm
                have heq : ord.idxOf (ord[k]'(by omega)) = gA.idxOf (ord[k]'(by omega)) := by
                  show (gA ++ gB ++ gO ++ [5, 6]).idxOf _ = gA.idxOf _
                  rw [hidx_app _ [5, 6] _ (List.mem_append_left _ (List.mem_append_left _ hm)),
                      hidx_app _ gO _ (List.mem_append_left _ hm), hidx_app gA gB _ hm]
                have : k = gA.idxOf (ord[k]'(by omega)) := hpk.symm.trans heq
                omega
          · rw [permMask7_testBit_ge p hp A1 k (by omega)]
            have ha5 : a ≤ 5 := by have := hlen_prefix; simp [a, List.length_append] at this ⊢; omega
            simp [show ¬(k < a) from by omega]
        have hmapB : permMask7 p B1 = (1 <<< b) - 1 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          by_cases hk : k < 7
          · have hpk : p (ord[k]'(by omega)) = k := List.Nodup.idxOf_getElem hord_nd k (by omega)
            rw [← hpk, permMask7_testBit_at p hp B1 _ (hord_lt7 k (by omega)), hpk]
            by_cases hkb : k < b
            · simp only [hkb, decide_true]
              have hk1 : k < (gA ++ gB ++ gO).length := by have hlen5 := hlen_prefix; simp only [List.length_append] at hlen5 ⊢; simp only [b, List.length_append] at hkb; omega
              have : ord[k]'(by omega) = (gA ++ gB)[k]'hkb := by
                have hk_o : k < (gA ++ gB ++ gO ++ [5, 6]).length := by show k < ord.length; omega
                show (gA ++ gB ++ gO ++ [5, 6])[k]'hk_o = (gA ++ gB)[k]'hkb
                rw [List.getElem_append_left hk1, List.getElem_append_left hkb]
              have hm := List.getElem_mem hkb; rw [← this] at hm
              rcases List.mem_append.mp hm with hma | hmb
              · have h1 := (List.mem_filter.mp hma).2
                have hAsub := (isSub_iff_and A1 B1).mp hAB_sub
                have hbt := congrArg (fun t => t.testBit (ord[k]'(by omega))) hAsub; rw [Nat.testBit_and, h1, Bool.true_and] at hbt; exact hbt
              · exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmb).2).2
            · simp only [hkb, decide_false]
              cases htb : B1.testBit (ord[k]'(by omega))
              · rfl
              · exfalso
                have hlt5 : ord[k]'(by omega) < 5 := Classical.byContradiction fun hge => by
                  have hpow5 : 2 ^ 5 ≤ 2 ^ ord[k]'(by omega) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
                  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show B1 < 2 ^ 5 by change B1 < 32; omega) hpow5)
                  rw [this] at htb; cases htb
                have hm : ord[k]'(by omega) ∈ gA ++ gB := by
                  cases ha : A1.testBit (ord[k]'(by omega))
                  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by simp [ha, htb]⟩)
                  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ha⟩)
                have hi := List.idxOf_lt_length_of_mem hm
                have heq : ord.idxOf (ord[k]'(by omega)) = (gA ++ gB).idxOf (ord[k]'(by omega)) := by
                  show (gA ++ gB ++ gO ++ [5, 6]).idxOf _ = (gA ++ gB).idxOf _
                  rw [hidx_app _ [5, 6] _ (List.mem_append_left _ hm), hidx_app _ gO _ hm]
                have : k = (gA ++ gB).idxOf (ord[k]'(by omega)) := hpk.symm.trans heq
                omega
          · rw [permMask7_testBit_ge p hp B1 k (by omega)]
            have hb5 : b ≤ 5 := by have := hlen_prefix; simp [b, List.length_append] at this ⊢; omega
            simp [show ¬(k < b) from by omega]
        let G := F.map (permMask7 p)
        let Ap := (1 <<< a) - 1
        let Bp := (1 <<< b) - 1
        have hGnd : G.Nodup := map_nodup_of_inj hnd (fun u hu v hv he => permMask7_inj p hp u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega) he)
        have hGsub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 30 := fun x hx => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact b5_perm_mem p hp hp5 hp6 u (hsub u hu)
        have hGfb : isFishburnProp G := isFishburnProp_perm7 p hp F (fun x hx => by have := (hsub x hx).2; omega) hfb
        have hGnm : ∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isLt x Bp = true := fun x hx ⟨w, hw, hlt⟩ => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          rw [permMask7_isLt p hp u t (by have := (hsub u hu).2; omega) (by have := (hsub t ht).2; omega)] at hlt
          rw [show Bp = permMask7 p B1 from hmapB.symm, permMask7_isLt p hp u B1 (by have := (hsub u hu).2; omega) (by omega)]
          exact hnonmax_lt u hu ⟨t, ht, hlt⟩
        have hGnn : ∀ y ∈ G, (∃ x ∈ G, isLt x y = true) → isLt Ap y = true := fun y hy ⟨w, hw, hlt⟩ => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          rw [permMask7_isLt p hp t u (by have := (hsub t ht).2; omega) (by have := (hsub u hu).2; omega)] at hlt
          rw [show Ap = permMask7 p A1 from hmapA.symm, permMask7_isLt p hp A1 u (by omega) (by have := (hsub u hu).2; omega)]
          exact hnonmin_gt u hu ⟨t, ht, hlt⟩
        have hApBp : isLt Ap Bp = true := by
          rw [show Ap = permMask7 p A1 from hmapA.symm, show Bp = permMask7 p B1 from hmapB.symm,
              permMask7_isLt p hp A1 B1 (by omega) (by omega)]; exact hAB_lt
        have hab_pos : 1 ≤ a ∧ a < b ∧ b ≤ 4 := by
          have ha_pc : a = popCount5 A1 := by
            have hc : (List.range 32).all (fun t => (([0,1,2,3,4] : List Nat).filter (fun k => t.testBit k)).length == popCount5 t) = true := by decide
            exact beq_iff_eq.mp (List.all_eq_true.mp hc A1 (List.mem_range.mpr (by omega)))
          have hb_pc : b = popCount5 B1 := by
            have hc : (List.range 32).all (fun t => (([0,1,2,3,4] : List Nat).filter (fun k => t.testBit k)).length == popCount5 t) = true := by decide
            have hlen_eq : (gA ++ gB).length = (([0,1,2,3,4] : List Nat).filter (fun k => B1.testBit k)).length := by
              have hnd_ab : (gA ++ gB).Nodup := (List.nodup_append.mp (List.nodup_append.mp hord_nd).1).1
              have hnd_f : (([0,1,2,3,4] : List Nat).filter (fun k => B1.testBit k)).Nodup := (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _
              have h1 := hlen_le_gen (gA ++ gB) _ hnd_ab (fun k hk => by
                rcases List.mem_append.mp hk with hma | hmb
                · have hAsub := (isSub_iff_and A1 B1).mp hAB_sub
                  have hbt := congrArg (fun t => t.testBit k) hAsub; rw [Nat.testBit_and, (List.mem_filter.mp hma).2, Bool.true_and] at hbt
                  exact List.mem_filter.mpr ⟨(List.mem_filter.mp hma).1, hbt⟩
                · exact List.mem_filter.mpr ⟨(List.mem_filter.mp hmb).1, (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmb).2).2⟩)
              have h2 := hlen_le_gen _ (gA ++ gB) hnd_f (fun k hk => by
                have hk' := List.mem_filter.mp hk
                cases ha : A1.testBit k
                · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hk'.1, by simp [ha, hk'.2]⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hk'.1, ha⟩))
              exact Nat.le_antisymm h1 h2
            exact hlen_eq.trans (beq_iff_eq.mp (List.all_eq_true.mp hc B1 (List.mem_range.mpr (by omega))))
          have h1 : 1 ≤ popCount5 A1 := by
            have hc : (List.range' 1 30).all (fun t => decide (1 ≤ popCount5 t)) = true := by decide
            exact decide_eq_true_eq.mp (List.all_eq_true.mp hc A1 (List.mem_range'.mpr ⟨A1 - 1, by omega, by omega⟩))
          have h2 : popCount5 B1 ≤ 4 := by
            have hc : (List.range' 1 30).all (fun t => decide (popCount5 t ≤ 4)) = true := by decide
            exact decide_eq_true_eq.mp (List.all_eq_true.mp hc B1 (List.mem_range'.mpr ⟨B1 - 1, by omega, by omega⟩))
          have hlt_ab : a < b := by
            have hsubAB' := (isSub_iff_and Ap Bp).mp (Bool.and_eq_true _ _ |>.mp hApBp).2
            have hle := Nat.and_le_right (n := Ap) (m := Bp)
            have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hApBp).1
            have hAp_lt_Bp : Ap < Bp := by rw [hsubAB'] at hle; omega
            by_cases hge : b ≤ a
            · have hle_p : 1 <<< b ≤ 1 <<< a := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]; exact Nat.pow_le_pow_right Nat.zero_lt_two hge
              have : Bp ≤ Ap := by simp only [Ap, Bp]; omega
              omega
            · omega
          omega
        let N := G.filter (fun x => isLt x Bp && !isLt Ap x)
        let M := G.filter (fun x => isLt Ap x && isLt x Bp)
        let T := G.filter (fun y => isLt Ap y && !isLt y Bp)
        let I := G.filter (fun z => !isSub z Bp && !isSub Ap z)
        have hpart : sumWm G ≤ sumWm N + sumWm M + sumWm T + sumWm I := by
          have haux : ∀ (xs : List Nat),
              sumWm xs ≤ sumWm (xs.filter (fun x => isLt x Bp && !isLt Ap x)) +
                         sumWm (xs.filter (fun x => isLt Ap x && isLt x Bp)) +
                         sumWm (xs.filter (fun y => isLt Ap y && !isLt y Bp)) +
                         sumWm (xs.filter (fun z => !isSub z Bp && !isSub Ap z)) := by
            intro xs; induction xs with
            | nil => simp [sumWm]
            | cons x rest ih =>
              simp only [sumWm, List.filter_cons]
              by_cases h1 : isLt x Bp = true
              · by_cases h2 : isLt Ap x = true
                · simp only [h1, h2, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, sumWm]
                  by_cases h4 : (!isSub x Bp && !isSub Ap x) = true <;> simp only [h4, Bool.false_eq_true, ite_true, ite_false, sumWm] <;> omega
                · have h2f : isLt Ap x = false := by cases h : isLt Ap x; rfl; exact absurd h h2
                  simp only [h1, h2f, Bool.not_false, Bool.and_self, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, sumWm]
                  by_cases h4 : (!isSub x Bp && !isSub Ap x) = true <;> simp only [h4, Bool.false_eq_true, ite_true, ite_false, sumWm] <;> omega
              · have h1f : isLt x Bp = false := by cases h : isLt x Bp; rfl; exact absurd h h1
                by_cases h2 : isLt Ap x = true
                · simp only [h1f, h2, Bool.not_false, Bool.and_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, sumWm]
                  by_cases h4 : (!isSub x Bp && !isSub Ap x) = true <;> simp only [h4, Bool.false_eq_true, ite_true, ite_false, sumWm] <;> omega
                · have h2f : isLt Ap x = false := by cases h : isLt Ap x; rfl; exact absurd h h2
                  have hxb : isSub x Bp = false := by
                    cases hs : isSub x Bp; rfl
                    exfalso; by_cases he : x = Bp
                    · subst he; rw [hApBp] at h2f; cases h2f
                    · have : isLt x Bp = true := by simp [isLt, he, hs]
                      rw [h1f] at this; cases this
                  have hax : isSub Ap x = false := by
                    cases hs : isSub Ap x; rfl
                    exfalso; by_cases he : Ap = x
                    · subst he; rw [hApBp] at h1f; cases h1f
                    · have : isLt Ap x = true := by simp [isLt, he, hs]
                      rw [h2f] at this; cases this
                  simp only [h1f, h2f, hxb, hax, Bool.not_false, Bool.and_self, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, sumWm]
                  omega
          exact haux G
        have hNI_ac : isAntichainProp (N ++ I) := fun x hx y hy hne => by
          have hxG : x ∈ G := by rcases List.mem_append.mp hx with h|h <;> exact (List.mem_filter.mp h).1
          have hyG : y ∈ G := by rcases List.mem_append.mp hy with h|h <;> exact (List.mem_filter.mp h).1
          have hxN : isLt Ap x = false := by
            rcases List.mem_append.mp hx with h|h
            · simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
            · have hs : isSub Ap x = false := by simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
              simp [isLt, hs]
          have hyN : isLt Ap y = false := by
            rcases List.mem_append.mp hy with h|h
            · simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
            · have hs : isSub Ap y = false := by simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
              simp [isLt, hs]
          cases h1 : isSub x y <;> cases h2 : isSub y x
          · simp [isComp, h1, h2]
          · exfalso; have := hGnn x hxG ⟨y, hyG, by simp [isLt, hne.symm, h2]⟩; rw [hxN] at this; cases this
          · exfalso; have := hGnn y hyG ⟨x, hxG, by simp [isLt, hne, h1]⟩; rw [hyN] at this; cases this
          · exact absurd (isSub_antisymm h1 h2) hne
        have hTI_ac : isAntichainProp (T ++ I) := fun x hx y hy hne => by
          have hxG : x ∈ G := by rcases List.mem_append.mp hx with h|h <;> exact (List.mem_filter.mp h).1
          have hyG : y ∈ G := by rcases List.mem_append.mp hy with h|h <;> exact (List.mem_filter.mp h).1
          have hxT : isLt x Bp = false := by
            rcases List.mem_append.mp hx with h|h
            · simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
            · have hs : isSub x Bp = false := by simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1
              simp [isLt, hs]
          have hyT : isLt y Bp = false := by
            rcases List.mem_append.mp hy with h|h
            · simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
            · have hs : isSub y Bp = false := by simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1
              simp [isLt, hs]
          cases h1 : isSub x y <;> cases h2 : isSub y x
          · simp [isComp, h1, h2]
          · exfalso; have := hGnm y hyG ⟨x, hxG, by simp [isLt, hne.symm, h2]⟩; rw [hyT] at this; cases this
          · exfalso; have := hGnm x hxG ⟨y, hyG, by simp [isLt, hne, h1]⟩; rw [hxT] at this; cases this
          · exact absurd (isSub_antisymm h1 h2) hne
        have hNI_nd : (N ++ I).Nodup := List.nodup_append.mpr ⟨hGnd.filter _, hGnd.filter _, fun x hx y hy e => by
          subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx).2).1
          have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).1
          rw [(Bool.and_eq_true _ _ |>.mp h1).2] at h2; simp at h2⟩
        have hTI_nd : (T ++ I).Nodup := List.nodup_append.mpr ⟨hGnd.filter _, hGnd.filter _, fun x hx y hy e => by
          subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx).2).1
          have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).2
          rw [(Bool.and_eq_true _ _ |>.mp h1).2] at h2; simp at h2⟩
        have hNI_30 : sumWm N + sumWm I ≤ 30 := by
          rw [← sumWm_append]
          exact lym_antichain_b5 (N ++ I) hNI_nd (fun x hx => by rcases List.mem_append.mp hx with h|h <;> exact hGsub x (List.mem_filter.mp h).1) hNI_ac
        have hTI_30 : sumWm T + sumWm I ≤ 30 := by
          rw [← sumWm_append]
          exact lym_antichain_b5 (T ++ I) hTI_nd (fun x hx => by rcases List.mem_append.mp hx with h|h <;> exact hGsub x (List.mem_filter.mp h).1) hTI_ac
        have hN_sub : sumWm N ≤ 5 * b := lym_b5_sub_le b ⟨by omega, by omega⟩ N (hGnd.filter _) (fun x hx => by
          have hx' := List.mem_filter.mp hx; have hxb := hGsub x hx'.1
          have hlt := (Bool.and_eq_true _ _ |>.mp hx'.2).1
          have hle := hle_sub x Bp (Bool.and_eq_true _ _ |>.mp hlt).2
          have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
          have hpow : Bp = 2 ^ b - 1 := by simp [Bp, Nat.shiftLeft_eq]
          have hpow2 : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
          have hp_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 Nat.zero_lt_two
          exact ⟨hxb.1, by rw [hpow2]; omega, hxb.2⟩)
          (fun x hx y hy hne => hNI_ac x (List.mem_append_left _ hx) y (List.mem_append_left _ hy) hne)
        have hT_abv : sumWm T ≤ 5 * (5 - a) := lym_b5_above_le a ⟨by omega, by omega⟩ T (hGnd.filter _) (fun y hy => by
          have hy' := List.mem_filter.mp hy; have hyb := hGsub y hy'.1
          have hlt := (Bool.and_eq_true _ _ |>.mp hy'.2).1
          exact ⟨hyb.1, hyb.2, (Bool.and_eq_true _ _ |>.mp hlt).2⟩)
          (fun x hx y hy hne => hTI_ac x (List.mem_append_left _ hx) y (List.mem_append_left _ hy) hne)
        have hM_empty : b = a + 1 → sumWm M = 0 := fun hba => by
          have hnil : M = [] := by
            cases h : M with
            | nil => rfl
            | cons x xs =>
              have hx := List.mem_filter.mp (h ▸ List.mem_cons_self)
              have h1 := (Bool.and_eq_true _ _ |>.mp hx.2).1
              have h2 := (Bool.and_eq_true _ _ |>.mp hx.2).2
              have hpc_ab : ∀ q0, 1 ≤ q0 ∧ q0 ≤ 4 → popCount5 ((1 <<< q0) - 1) = q0 := fun q0 hq0 => by
                have hq : q0 = 1 ∨ q0 = 2 ∨ q0 = 3 ∨ q0 = 4 := by omega
                rcases hq with rfl|rfl|rfl|rfl
                · decide
                · decide
                · decide
                · decide
              have hpc_lt : ∀ u v, u ≤ 31 → v ≤ 31 → isLt u v = true → popCount5 u < popCount5 v := fun u v hu hv hlt => by
                have hc : (List.range 32).all (fun u0 => (List.range 32).all (fun v0 => if isLt u0 v0 then decide (popCount5 u0 < popCount5 v0) else true)) = true := by decide
                have hr := List.all_eq_true.mp (List.all_eq_true.mp hc u (List.mem_range.mpr (by omega))) v (List.mem_range.mpr (by omega))
                simp [hlt] at hr; exact hr
              have hxb := (hGsub x hx.1).2
              have hAp_le : Ap ≤ 31 := by
                have ha_c : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
                show (1 <<< a) - 1 ≤ 31; rcases ha_c with ha'|ha'|ha'|ha' <;> rw [ha'] <;> decide
              have hBp_le : Bp ≤ 31 := by
                have hb_c : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
                show (1 <<< b) - 1 ≤ 31; rcases hb_c with hb'|hb'|hb'|hb' <;> rw [hb'] <;> decide
              have hlt1 := hpc_lt Ap x hAp_le (by omega) h1
              have hlt2 := hpc_lt x Bp (by omega) hBp_le h2
              have hpa : popCount5 Ap = a := by show popCount5 ((1 <<< a) - 1) = a; exact hpc_ab a ⟨by omega, by omega⟩
              have hpb : popCount5 Bp = b := by show popCount5 ((1 <<< b) - 1) = b; exact hpc_ab b ⟨by omega, by omega⟩
              omega
          rw [hnil]; simp [sumWm]
        rw [← b5_sumWm_perm p hp hp5 hp6 F hsub]
        change sumWm G ≤ 47
        have hab_cases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨
                         (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 1 ∧ b = 4) := by omega
        have hfb_sub : ∀ (xs : List Nat), (∀ x ∈ xs, x ∈ G) → isFishburnProp (xs ++ []) := fun xs hxs => by
          rw [List.append_nil]; intro u hu v hv
          rcases hGfb u (hxs u hu) v (hxs v hv) with hl|hr
          · left; intro w hw; exact hl w (hxs w hw)
          · right; intro w hw; exact hr w (hxs w hw)
        have hmax_ac_of : ∀ (pool A : List Nat) (fuel bound : Nat),
            pool.length ≤ fuel → A.Nodup → (∀ x ∈ A, x ∈ pool) → isAntichainProp A →
            maxACW_b5 pool fuel 0 ≤ bound → sumWm A ≤ bound := fun pool A fuel bound hlen hndA hsA hacA hcert => by
          have hs := maxACW_b5_sound fuel pool A hlen hndA hsA hacA 0
          simp only [Nat.zero_add] at hs; exact Nat.le_trans hs hcert
        rcases hab_cases with ⟨ha1, hb2⟩ | ⟨ha2, hb3⟩ | ⟨ha3, hb4⟩ | ⟨ha1, hb3⟩ | ⟨ha2, hb4⟩ | ⟨ha1, hb4⟩
        · have hM0 := hM_empty (by omega); have hN10 : sumWm N ≤ 10 := by rw [hb2] at hN_sub; exact hN_sub
          exact Nat.le_trans hpart (by omega)
        · have hM0 := hM_empty (by omega); have hN15 : sumWm N ≤ 15 := by rw [hb3] at hN_sub; exact hN_sub
          exact Nat.le_trans hpart (by omega)
        · have hM0 := hM_empty (by omega); have hT10 : sumWm T ≤ 10 := by rw [ha3] at hT_abv; exact hT_abv
          exact Nat.le_trans hpart (by omega)
        · -- (1,3): A=1, B=7.
          have hAp_eq : Ap = 1 := by simp [Ap, ha1]
          have hBp_eq : Bp = 7 := by simp [Bp, hb3]
          have hN_eq : N = G.filter (fun x => isLt x 7 && !isLt 1 x) := by dsimp only [N]; rw [hAp_eq, hBp_eq]
          have hM_eq : M = G.filter (fun x => isLt 1 x && isLt x 7) := by dsimp only [M]; rw [hAp_eq, hBp_eq]
          have hT_eq : T = G.filter (fun y => isLt 1 y && !isLt y 7) := by dsimp only [T]; rw [hAp_eq, hBp_eq]
          have hI_eq : I = G.filter (fun z => !isSub z 7 && !isSub 1 z) := by dsimp only [I]; rw [hAp_eq, hBp_eq]
          have hsubN : ∀ x ∈ N, x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 6 := fun x hx => by
            have hx' := List.mem_filter.mp (hN_eq ▸ hx); have hxb := hGsub x hx'.1
            have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1
            have h2 : isLt 1 x = false := by simpa using (Bool.and_eq_true _ _ |>.mp hx'.2).2
            have hc : (List.range' 1 30).all (fun t => if isLt t 7 && !isLt 1 t then t == 1 || t == 2 || t == 4 || t == 6 else true) = true := by decide
            have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
            simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
            omega
          by_cases hN246 : ∃ x ∈ N, x = 2 ∨ x = 4 ∨ x = 6
          · obtain ⟨x0, hx0N, hx0_c⟩ := hN246
            have hNM_nd : (N ++ M).Nodup := List.nodup_append.mpr ⟨hGnd.filter _, hGnd.filter _, fun u hu v hv e => by
              subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).2
              have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2).1
              simp [h2] at h1⟩
            have hNM18 : sumWm N + sumWm M ≤ 18 := by
              rw [← sumWm_append]
              have hmem : ∀ u ∈ N ++ M, u ∈ ([1, 2, 4, 3, 5, 6] : List Nat) := fun u hu => by
                rcases List.mem_append.mp hu with h|h
                · rcases hsubN u h with rfl|rfl|rfl|rfl <;> simp
                · have hx' := List.mem_filter.mp (hM_eq ▸ h); have hxb := hGsub u hx'.1
                  have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
                  have hc : (List.range 31).all (fun t => if isLt 1 t && isLt t 7 then t == 3 || t == 5 else true) = true := by decide
                  have hr := List.all_eq_true.mp hc u (List.mem_range.mpr (by omega))
                  simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
                  rcases hr with rfl|rfl <;> simp
              have hfbNM := hfb_sub (N ++ M) (fun u hu => by rcases List.mem_append.mp hu with h|h <;> exact (List.mem_filter.mp h).1)
              have hs := maxFB_b5_sound 6 [1, 2, 4, 3, 5, 6] (N ++ M) [] (by decide) hNM_nd hmem hfbNM 0
              simp only [Nat.zero_add] at hs
              exact Nat.le_trans hs (by decide : maxFB_b5 [1, 2, 4, 3, 5, 6] [] 6 0 ≤ 18)
            have hTI_sub : ∀ z ∈ T ++ I, (isLt 1 z && !isLt z 7 || (!isSub z 7 && !isSub 1 z && !isComp x0 z)) = true := fun z hz => by
              rcases List.mem_append.mp hz with h|h
              · rw [hT_eq] at h
                exact Bool.or_eq_true _ _ |>.mpr (Or.inl (List.mem_filter.mp h).2)
              · rw [hI_eq] at h
                have hzi := (List.mem_filter.mp h).2
                have hne : z ≠ x0 := fun e => by
                  subst e
                  have hx0' := hx0N; rw [hN_eq] at hx0'
                  have hx1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx0').2).1
                  have hz1 := (Bool.and_eq_true _ _ |>.mp hzi).1
                  rw [(Bool.and_eq_true _ _ |>.mp hx1).2] at hz1; simp at hz1
                have hnc := hNI_ac x0 (List.mem_append_left _ hx0N) z (List.mem_append_right _ (by rw [hI_eq]; exact h)) (Ne.symm hne)
                exact Bool.or_eq_true _ _ |>.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨hzi, by simp [hnc]⟩))
            have hTI24 : sumWm T + sumWm I ≤ 24 := by
              rw [← sumWm_append]
              rcases hx0_c with rfl | rfl | rfl
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt 1 z && !isLt z 7 || (!isSub z 7 && !isSub 1 z && !isComp 2 z)))
                  (T ++ I) 18 24 (by decide) hTI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hTI_sub z hz⟩) hTI_ac (by decide)
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt 1 z && !isLt z 7 || (!isSub z 7 && !isSub 1 z && !isComp 4 z)))
                  (T ++ I) 18 24 (by decide) hTI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hTI_sub z hz⟩) hTI_ac (by decide)
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt 1 z && !isLt z 7 || (!isSub z 7 && !isSub 1 z && !isComp 6 z)))
                  (T ++ I) 21 24 (by decide) hTI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hTI_sub z hz⟩) hTI_ac (by decide)
            omega
          · have hN5 : sumWm N ≤ 5 := by
              have hN1 : ∀ x ∈ N, x ∈ ([1] : List Nat) := fun x hx => by
                rcases hsubN x hx with rfl|rfl|rfl|rfl
                · simp
                · exact absurd ⟨2, hx, Or.inl rfl⟩ hN246
                · exact absurd ⟨4, hx, Or.inr (Or.inl rfl)⟩ hN246
                · exact absurd ⟨6, hx, Or.inr (Or.inr rfl)⟩ hN246
              exact Nat.le_trans (sumWm_sublist_le N [1] (hGnd.filter _) hN1) (by decide)
            have hM6 : sumWm M ≤ 6 := by
              have hmemM : ∀ x ∈ M, x ∈ ([3, 5] : List Nat) := fun x hx => by
                have hx' := List.mem_filter.mp (hM_eq ▸ hx); have hxb := hGsub x hx'.1
                have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
                have hc : (List.range 31).all (fun t => if isLt 1 t && isLt t 7 then t == 3 || t == 5 else true) = true := by decide
                have hr := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
                simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
                rcases hr with rfl|rfl <;> simp
              exact Nat.le_trans (sumWm_sublist_le M [3, 5] (hGnd.filter _) hmemM) (by decide)
            omega
        · -- (2,4): A=3, B=15.
          have hAp_eq : Ap = 3 := by simp [Ap, ha2]
          have hBp_eq : Bp = 15 := by simp [Bp, hb4]
          have hN_eq : N = G.filter (fun x => isLt x 15 && !isLt 3 x) := by dsimp only [N]; rw [hAp_eq, hBp_eq]
          have hM_eq : M = G.filter (fun x => isLt 3 x && isLt x 15) := by dsimp only [M]; rw [hAp_eq, hBp_eq]
          have hT_eq : T = G.filter (fun y => isLt 3 y && !isLt y 15) := by dsimp only [T]; rw [hAp_eq, hBp_eq]
          have hI_eq : I = G.filter (fun z => !isSub z 15 && !isSub 3 z) := by dsimp only [I]; rw [hAp_eq, hBp_eq]
          have hsubT : ∀ y ∈ T, y = 15 ∨ y = 19 ∨ y = 23 ∨ y = 27 := fun y hy => by
            have hy' := List.mem_filter.mp (hT_eq ▸ hy); have hyb := hGsub y hy'.1
            have h1 := (Bool.and_eq_true _ _ |>.mp hy'.2).1
            have h2 : isLt y 15 = false := by simpa using (Bool.and_eq_true _ _ |>.mp hy'.2).2
            have hc : (List.range 31).all (fun t => if isLt 3 t && !isLt t 15 then t == 15 || t == 19 || t == 23 || t == 27 else true) = true := by decide
            have hr := List.all_eq_true.mp hc y (List.mem_range.mpr (by omega))
            simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
            omega
          by_cases hT_other : ∃ y ∈ T, y = 19 ∨ y = 23 ∨ y = 27
          · obtain ⟨y0, hy0T, hy0_c⟩ := hT_other
            have hMT_nd : (M ++ T).Nodup := List.nodup_append.mpr ⟨hGnd.filter _, hGnd.filter _, fun u hu v hv e => by
              subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).2
              have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2).2
              simp [h1] at h2⟩
            have hMT18 : sumWm M + sumWm T ≤ 18 := by
              rw [← sumWm_append]
              have hmem : ∀ u ∈ M ++ T, u ∈ ([15, 19, 23, 7, 11, 27] : List Nat) := fun u hu => by
                rcases List.mem_append.mp hu with h|h
                · have hx' := List.mem_filter.mp (hM_eq ▸ h); have hxb := hGsub u hx'.1
                  have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
                  have hc : (List.range 31).all (fun t => if isLt 3 t && isLt t 15 then t == 7 || t == 11 else true) = true := by decide
                  have hr := List.all_eq_true.mp hc u (List.mem_range.mpr (by omega))
                  simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
                  rcases hr with rfl|rfl <;> simp
                · rcases hsubT u h with rfl|rfl|rfl|rfl <;> simp
              have hfbMT := hfb_sub (M ++ T) (fun u hu => by rcases List.mem_append.mp hu with h|h <;> exact (List.mem_filter.mp h).1)
              have hs := maxFB_b5_sound 6 [15, 19, 23, 7, 11, 27] (M ++ T) [] (by decide) hMT_nd hmem hfbMT 0
              simp only [Nat.zero_add] at hs
              exact Nat.le_trans hs (by decide : maxFB_b5 [15, 19, 23, 7, 11, 27] [] 6 0 ≤ 18)
            have hNI_sub : ∀ z ∈ N ++ I, (isLt z 15 && !isLt 3 z || (!isSub z 15 && !isSub 3 z && !isComp y0 z)) = true := fun z hz => by
              rcases List.mem_append.mp hz with h|h
              · rw [hN_eq] at h
                exact Bool.or_eq_true _ _ |>.mpr (Or.inl (List.mem_filter.mp h).2)
              · rw [hI_eq] at h
                have hzi := (List.mem_filter.mp h).2
                have hne : z ≠ y0 := fun e => by
                  subst e
                  have hy0' := hy0T; rw [hT_eq] at hy0'
                  have hy1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy0').2).1
                  have hz1 := (Bool.and_eq_true _ _ |>.mp hzi).2
                  rw [(Bool.and_eq_true _ _ |>.mp hy1).2] at hz1; simp at hz1
                have hnc := hTI_ac y0 (List.mem_append_left _ hy0T) z (List.mem_append_right _ (by rw [hI_eq]; exact h)) (Ne.symm hne)
                exact Bool.or_eq_true _ _ |>.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨hzi, by simp [hnc]⟩))
            have hNI24 : sumWm N + sumWm I ≤ 24 := by
              rw [← sumWm_append]
              rcases hy0_c with rfl | rfl | rfl
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt z 15 && !isLt 3 z || (!isSub z 15 && !isSub 3 z && !isComp 19 z)))
                  (N ++ I) 21 24 (by decide) hNI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hNI_sub z hz⟩) hNI_ac (by decide)
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt z 15 && !isLt 3 z || (!isSub z 15 && !isSub 3 z && !isComp 23 z)))
                  (N ++ I) 21 24 (by decide) hNI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hNI_sub z hz⟩) hNI_ac (by decide)
              · exact hmax_ac_of (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List Nat).filter (fun z => isLt z 15 && !isLt 3 z || (!isSub z 15 && !isSub 3 z && !isComp 27 z)))
                  (N ++ I) 21 24 (by decide) hNI_nd (fun z hz => by
                    have hzb := hGsub z (by rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
                    exact List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hNI_sub z hz⟩) hNI_ac (by decide)
            omega
          · have hT5 : sumWm T ≤ 5 := by
              have hT15 : ∀ y ∈ T, y ∈ ([15] : List Nat) := fun y hy => by
                rcases hsubT y hy with rfl|rfl|rfl|rfl
                · simp
                · exact absurd ⟨19, hy, Or.inl rfl⟩ hT_other
                · exact absurd ⟨23, hy, Or.inr (Or.inl rfl)⟩ hT_other
                · exact absurd ⟨27, hy, Or.inr (Or.inr rfl)⟩ hT_other
              exact Nat.le_trans (sumWm_sublist_le T [15] (hGnd.filter _) hT15) (by decide)
            have hM6 : sumWm M ≤ 6 := by
              have hmemM : ∀ x ∈ M, x ∈ ([7, 11] : List Nat) := fun x hx => by
                have hx' := List.mem_filter.mp (hM_eq ▸ hx); have hxb := hGsub x hx'.1
                have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
                have hc : (List.range 31).all (fun t => if isLt 3 t && isLt t 15 then t == 7 || t == 11 else true) = true := by decide
                have hr := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
                simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
                rcases hr with rfl|rfl <;> simp
              exact Nat.le_trans (sumWm_sublist_le M [7, 11] (hGnd.filter _) hmemM) (by decide)
            omega
        · -- (1,4): A=1, B=15. M<=12; I<=9. I!=[]: z in I => <=47. I=[]: either N<=15 or T<=15 (else 2,4 in N & 27,29 in T is 2C_2) => <=47!
          have hAp_eq : Ap = 1 := by simp [Ap, ha1]
          have hBp_eq : Bp = 15 := by simp [Bp, hb4]
          have hN_eq : N = G.filter (fun x => isLt x 15 && !isLt 1 x) := by dsimp only [N]; rw [hAp_eq, hBp_eq]
          have hM_eq : M = G.filter (fun x => isLt 1 x && isLt x 15) := by dsimp only [M]; rw [hAp_eq, hBp_eq]
          have hT_eq : T = G.filter (fun y => isLt 1 y && !isLt y 15) := by dsimp only [T]; rw [hAp_eq, hBp_eq]
          have hI_eq : I = G.filter (fun z => !isSub z 15 && !isSub 1 z) := by dsimp only [I]; rw [hAp_eq, hBp_eq]
          have hM12 : sumWm M ≤ 12 := by
            have hmemM : ∀ x ∈ M, x ∈ ([3, 5, 9, 7, 11, 13] : List Nat) := fun x hx => by
              have hx' := List.mem_filter.mp (hM_eq ▸ hx); have hxb := hGsub x hx'.1
              have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
              have hc : (List.range 31).all (fun t => if isLt 1 t && isLt t 15 then t == 3 || t == 5 || t == 9 || t == 7 || t == 11 || t == 13 else true) = true := by decide
              have hr := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
              simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            have hs := maxFB_b5_sound 6 [3, 5, 9, 7, 11, 13] M [] (by decide) (hGnd.filter _) hmemM (hfb_sub M (fun x hx => (List.mem_filter.mp hx).1)) 0
            simp only [Nat.zero_add] at hs
            exact Nat.le_trans hs maxFB_b5_1_4_cert
          have hN_ac : isAntichainProp N := fun u hu v hv hne => hNI_ac u (List.mem_append_left _ hu) v (List.mem_append_left _ hv) hne
          have hT_ac : isAntichainProp T := fun u hu v hv hne => hTI_ac u (List.mem_append_left _ hu) v (List.mem_append_left _ hv) hne
          have hI_ac : isAntichainProp I := fun u hu v hv hne => hNI_ac u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) hne
          have hN_mem : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat) := fun x hx => by
            have hx' := List.mem_filter.mp (hN_eq ▸ hx); have hxb := hGsub x hx'.1
            have h1 := (Bool.and_eq_true _ _ |>.mp hx'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hx'.2).2
            have hc : (List.range' 1 30).all (fun t => if isLt t 15 && !isLt 1 t then t == 1 || t == 2 || t == 4 || t == 6 || t == 8 || t == 10 || t == 12 || t == 14 else true) = true := by decide
            have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
            simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hT_mem : ∀ y ∈ T, y ∈ ([15, 17, 19, 21, 23, 25, 27, 29] : List Nat) := fun y hy => by
            have hy' := List.mem_filter.mp (hT_eq ▸ hy); have hyb := hGsub y hy'.1
            have h1 := (Bool.and_eq_true _ _ |>.mp hy'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hy'.2).2
            have hc : (List.range 31).all (fun t => if isLt 1 t && !isLt t 15 then t == 15 || t == 17 || t == 19 || t == 21 || t == 23 || t == 25 || t == 27 || t == 29 else true) = true := by decide
            have hr := List.all_eq_true.mp hc y (List.mem_range.mpr (by omega))
            simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hI_mem : ∀ z ∈ I, z ∈ ([16, 18, 20, 22, 24, 26, 28, 30] : List Nat) := fun z hz => by
            have hz' := List.mem_filter.mp (hI_eq ▸ hz); have hzb := hGsub z hz'.1
            have h1 := (Bool.and_eq_true _ _ |>.mp hz'.2).1; have h2 := (Bool.and_eq_true _ _ |>.mp hz'.2).2
            have hc : (List.range 31).all (fun t => if !isSub t 15 && !isSub 1 t then t == 16 || t == 18 || t == 20 || t == 22 || t == 24 || t == 26 || t == 28 || t == 30 else true) = true := by decide
            have hr := List.all_eq_true.mp hc z (List.mem_range.mpr (by omega))
            simp only [h1, h2, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hI9 : sumWm I ≤ 9 := hmax_ac_of [16, 18, 20, 22, 24, 26, 28, 30] I 8 9 (by decide) (hGnd.filter _) hI_mem hI_ac (by decide)
          cases hI_case : I with
          | nil =>
            have hI0 : sumWm I = 0 := by rw [hI_case]; simp [sumWm]
            have hN20 : sumWm N ≤ 20 := hmax_ac_of [1, 2, 4, 6, 8, 10, 12, 14] N 8 20 (by decide) (hGnd.filter _) hN_mem hN_ac (by decide)
            have hT20 : sumWm T ≤ 20 := hmax_ac_of [15, 17, 19, 21, 23, 25, 27, 29] T 8 20 (by decide) (hGnd.filter _) hT_mem hT_ac (by decide)
            have hN_no24 : (¬(2 ∈ N ∧ 4 ∈ N)) → sumWm N ≤ 15 := fun hnot => by
              by_cases h2 : 2 ∈ N
              · have h4 : 4 ∉ N := fun h4 => hnot ⟨h2, h4⟩
                exact hmax_ac_of ([1, 2, 8, 10, 12, 14] : List Nat) N 6 15 (by decide) (hGnd.filter _) (fun x hx => by
                  have hx' := hN_mem x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' ⊢
                  rcases hx' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · omega
                  · omega
                  · exact absurd hx h4
                  · exfalso; have := hN_ac 2 h2 6 hx (by decide); simp [isComp, isSub] at this
                  · omega
                  · omega
                  · omega
                  · omega) hN_ac (by decide)
              · exact hmax_ac_of ([1, 4, 6, 8, 10, 12, 14] : List Nat) N 7 15 (by decide) (hGnd.filter _) (fun x hx => by
                  have hx' := hN_mem x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' ⊢
                  rcases hx' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact absurd hx h2 | omega) hN_ac (by decide)
            have hT_no2729 : (¬(27 ∈ T ∧ 29 ∈ T)) → sumWm T ≤ 15 := fun hnot => by
              by_cases h27 : 27 ∈ T
              · have h29 : 29 ∉ T := fun h29 => hnot ⟨h27, h29⟩
                exact hmax_ac_of ([15, 17, 19, 21, 23, 27] : List Nat) T 6 15 (by decide) (hGnd.filter _) (fun y hy => by
                  have hy' := hT_mem y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy' ⊢
                  rcases hy' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · omega
                  · omega
                  · omega
                  · omega
                  · omega
                  · exfalso; have := hT_ac 27 h27 25 hy (by decide); simp [isComp, isSub] at this
                  · omega
                  · exact absurd hy h29) hT_ac (by decide)
              · exact hmax_ac_of ([15, 17, 19, 21, 23, 25, 29] : List Nat) T 7 15 (by decide) (hGnd.filter _) (fun y hy => by
                  have hy' := hT_mem y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy' ⊢
                  rcases hy' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact absurd hy h27 | omega) hT_ac (by decide)
            by_cases h24 : 2 ∈ N ∧ 4 ∈ N
            · by_cases h2729 : 27 ∈ T ∧ 29 ∈ T
              · exfalso
                rcases hGfb 2 (List.mem_filter.mp h24.1).1 4 (List.mem_filter.mp h24.2).1 with hl | hr
                · have h := hl 27 (List.mem_filter.mp h2729.1).1 (by decide)
                  exact absurd h (by decide)
                · have h := hr 29 (List.mem_filter.mp h2729.2).1 (by decide)
                  exact absurd h (by decide)
              · have hT15 := hT_no2729 h2729; omega
            · have hN15 := hN_no24 h24; omega
          | cons z0 zs =>
            have hz0I : z0 ∈ I := by rw [hI_case]; exact List.mem_cons_self
            have hN_nc : ∀ x ∈ N, isComp x z0 = false := fun x hx =>
              hNI_ac x (List.mem_append_left _ hx) z0 (List.mem_append_right _ hz0I) (fun e => by
                subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx).2).1
                have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz0I).2).1
                rw [(Bool.and_eq_true _ _ |>.mp h1).2] at h2; simp at h2)
            have hT_nc : ∀ y ∈ T, isComp y z0 = false := fun y hy =>
              hTI_ac y (List.mem_append_left _ hy) z0 (List.mem_append_right _ hz0I) (fun e => by
                subst e; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).1
                have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz0I).2).2
                rw [(Bool.and_eq_true _ _ |>.mp h1).2] at h2; simp at h2)
            have hz0m := hI_mem z0 hz0I
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0m
            rcases hz0m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · have hN20 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 16)) N 8 20 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT5  := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 16)) T 8 5 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN15 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 18)) N 8 15 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT11 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 18)) T 8 11 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN15 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 20)) N 8 15 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT11 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 20)) T 8 11 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN11 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 22)) N 8 11 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT15 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 22)) T 8 15 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN15 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 24)) N 8 15 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT11 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 24)) T 8 11 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN11 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 26)) N 8 11 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT15 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 26)) T 8 15 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN11 := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 28)) N 8 11 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT15 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 28)) T 8 15 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
            · have hN5  := hmax_ac_of (([1,2,4,6,8,10,12,14] : List Nat).filter (fun x => !isComp x 30)) N 8 5 (by decide) (hGnd.filter _) (fun x hx => List.mem_filter.mpr ⟨hN_mem x hx, by simp [hN_nc x hx]⟩) hN_ac (by decide)
              have hT20 := hmax_ac_of (([15,17,19,21,23,25,27,29] : List Nat).filter (fun y => !isComp y 30)) T 8 20 (by decide) (hGnd.filter _) (fun y hy => List.mem_filter.mpr ⟨hT_mem y hy, by simp [hT_nc y hy]⟩) hT_ac (by decide)
              omega
  · -- Height 1: F is an antichain => sumWm F <= 30 <= 47!
    have hac : isAntichainProp F := fun a ha b hb hne => by
      cases h1 : isSub a b <;> cases h2 : isSub b a
      · simp [isComp, h1, h2]
      · exact absurd ⟨b, hb, a, ha, by simp [isLt, hne.symm, h2]⟩ hchain
      · exact absurd ⟨a, ha, b, hb, by simp [isLt, hne, h1]⟩ hchain
      · exact absurd (isSub_antisymm h1 h2) hne
    exact Nat.le_trans (lym_antichain_b5 F hnd hsub hac) (by decide)

-- Bridge: M in ({1}, [6]) inside B_7 maps via (m >>> 1) to B_5 with identical weights and order
theorem maxM_1_6_le_47 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 63 = true)
    (hfb : isFishburnProp M) : sumW7 M ≤ 47 := by
  have hmem_odd : ∀ x, isLt 1 x = true → isLt x 63 = true →
      1 ≤ x >>> 1 ∧ x >>> 1 ≤ 30 ∧ w7 x = wm (x >>> 1) ∧ ((x >>> 1) <<< 1 ||| 1) = x := by
    intro x h1 h2
    have hc : (List.range' 1 63).all (fun t =>
      if isLt 1 t && isLt t 63 then
        decide (1 ≤ t >>> 1 ∧ t >>> 1 ≤ 30 ∧ w7 t = wm (t >>> 1) ∧ ((t >>> 1) <<< 1 ||| 1) = t)
      else true) = true := by decide
    have hx63 : x ≤ 63 := by
      have := (isSub_iff_and x 63).mp (Bool.and_eq_true _ _ |>.mp h2).2
      have := Nat.and_le_right (n := x) (m := 63); omega
    have hx1 : 1 ≤ x := by
      have := (isSub_iff_and 1 x).mp (Bool.and_eq_true _ _ |>.mp h1).2
      have := Nat.and_le_right (n := 1) (m := x); omega
    have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simpa [h1, h2] using hr
  have hlt_shr : ∀ a b, isLt 1 a = true → isLt a 63 = true → isLt 1 b = true → isLt b 63 = true →
      isLt (a >>> 1) (b >>> 1) = isLt a b := by
    intro a b ha1 ha2 hb1 hb2
    have ⟨_, _, _, ha_eq⟩ := hmem_odd a ha1 ha2
    have ⟨_, _, _, hb_eq⟩ := hmem_odd b hb1 hb2
    have hsub_eq : isSub (a >>> 1) (b >>> 1) = isSub a b := by
      apply Bool.eq_iff_iff.mpr
      rw [isSub_iff_and, isSub_iff_and]
      have : (a >>> 1) &&& (b >>> 1) = (a &&& b) >>> 1 := by
        apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Nat.testBit_shiftRight]
      rw [this]
      constructor
      · intro h
        have ha_b0 : a.testBit 0 = true := by rw [← ha_eq]; simp
        have hb_b0 : b.testBit 0 = true := by rw [← hb_eq]; simp
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => rw [Nat.testBit_and, ha_b0, hb_b0]; rfl
        | succ k' =>
          have := congrArg (fun t => t.testBit k') h
          simpa [Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_comm] using this
      · intro h; rw [h]
    have hne_eq : ((a >>> 1) != (b >>> 1)) = (a != b) := by
      by_cases he : a = b; subst he; simp
      have hne : a >>> 1 ≠ b >>> 1 := fun h => he (by rw [← ha_eq, ← hb_eq, h])
      simp [bne_iff_ne.mpr he, bne_iff_ne.mpr hne]
    simp [isLt, hsub_eq, hne_eq]
  let M' := M.map (fun x => x >>> 1)
  have hM'nd : M'.Nodup := map_nodup_of_inj hnd (fun a ha b hb he => by
    have ⟨_, _, _, hae⟩ := hmem_odd a (hsub a ha).2.2.1 (hsub a ha).2.2.2
    have ⟨_, _, _, hbe⟩ := hmem_odd b (hsub b hb).2.2.1 (hsub b hb).2.2.2
    rw [← hae, ← hbe, he])
  have hM'sub : ∀ y ∈ M', 1 ≤ y ∧ y ≤ 30 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have ⟨h1, h2, _, _⟩ := hmem_odd x (hsub x hx).2.2.1 (hsub x hx).2.2.2
    exact ⟨h1, h2⟩
  have hM'fb : isFishburnProp M' := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    rcases hfb u hu v hv with hl | hr
    · left; intro z hz; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      intro hlt
      rw [hlt_shr u w (hsub u hu).2.2.1 (hsub u hu).2.2.2 (hsub w hw).2.2.1 (hsub w hw).2.2.2] at hlt
      rw [hlt_shr v w (hsub v hv).2.2.1 (hsub v hv).2.2.2 (hsub w hw).2.2.1 (hsub w hw).2.2.2]
      exact hl w hw hlt
    · right; intro z hz; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      intro hlt
      rw [hlt_shr v w (hsub v hv).2.2.1 (hsub v hv).2.2.2 (hsub w hw).2.2.1 (hsub w hw).2.2.2] at hlt
      rw [hlt_shr u w (hsub u hu).2.2.1 (hsub u hu).2.2.2 (hsub w hw).2.2.1 (hsub w hw).2.2.2]
      exact hr w hw hlt
  have hsum_eq : sumWm M' = sumW7 M := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 63 = true) →
        sumWm (xs.map (fun x => x >>> 1)) = sumW7 xs := by
      intro xs; induction xs with
      | nil => intro _; simp [sumWm, sumW7]
      | cons x rest ih =>
        intro hs
        have ⟨_, _, hw, _⟩ := hmem_odd x (hs x List.mem_cons_self).2.2.1 (hs x List.mem_cons_self).2.2.2
        simp only [List.map_cons, sumWm, sumW7, hw, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
    exact haux M hsub
  rw [← hsum_eq]
  exact b5_fishburn_le_47 M' hM'nd hM'sub hM'fb

end R4Exact

#print axioms R4Exact.lym_antichain_b5
#print axioms R4Exact.b5_fishburn_le_47
#print axioms R4Exact.maxM_1_6_le_47

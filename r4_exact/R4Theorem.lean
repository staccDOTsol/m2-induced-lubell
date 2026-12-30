/-
  R4Theorem.lean - Standalone Lean 4.37.1 proof of:
    1. `ab_1_6_with_A1_B1_le_157`: canonical (1, 6) interval closure in B_7
       (combining R4AB16 + R4MaxM16.maxM_1_6_le_47)
    2. `lambda7_cutB_le_157`: cut-vertex closure for all b in {1..5}
       (combining R4Cut.cutB_b1234_le_157 + R4Cut5Main.cutB_b5_le_157)
    3. `lambda7_le_157`: every induced-2C_2-free (Fishburn) family F in B_7
       (1..126) has scaled Lubell weight sumW7 F <= 157 (i.e. lambda_7(M_2) <= 157/105).
    4. `r4_star_upper_7_unconditional`: no 4-coloring of B_7 avoids induced M_2 = 2C_2.
    5. `r4_star_eq_7`: R_4^*(B | M_2) = 7 unconditionally (pairing with R4StarLower).

  Lean core and standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4Sym
import R4MaxM
import R4Cases
import R4AB15Ext
import R4AB15Main
import R4AB15Close
import R4AB16
import R4AB16Ext
import R4MaxM16
import R4Cut
import R4Cut5
import R4Cut5Main
import R4Tail
import R4Tail14
import R4StarLower

namespace R4Exact

-- ============================================================
-- Complement duality on B_7 (x |-> 127 ^^^ x)
-- ============================================================

-- compMask7 is defined in R4Core.lean: def compMask7 (x : Nat) : Nat := 127 ^^^ x

theorem compMask7_invol (x : Nat) (hx : x < 128) : compMask7 (compMask7 x) = x := by
  have hc : (List.range 128).all (fun t => compMask7 (compMask7 t) == t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

theorem compMask7_mem_b7 {x : Nat} (hx : 1 ≤ x ∧ x ≤ 126) :
    1 ≤ compMask7 x ∧ compMask7 x ≤ 126 := by
  have hc : (List.range' 1 126).all (fun t => decide (1 ≤ compMask7 t ∧ compMask7 t ≤ 126)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

theorem compMask7_popCount7 (x : Nat) (hx : x < 128) :
    popCount7 (compMask7 x) = 7 - popCount7 x := by
  have hc : (List.range 128).all (fun t => popCount7 (compMask7 t) == 7 - popCount7 t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

theorem compMask7_w7 (x : Nat) (hx : x < 128) : w7 (compMask7 x) = w7 x := by
  have hc : (List.range 128).all (fun t => w7 (compMask7 t) == w7 t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

theorem sumW7_map_compMask7 (xs : List Nat) (h : ∀ x ∈ xs, x < 128) :
    sumW7 (xs.map compMask7) = sumW7 xs := by
  induction xs with
  | nil => simp [sumW7]
  | cons x rest ih =>
    simp only [List.map_cons, sumW7, compMask7_w7 x (h x List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem compMask7_isSub (a b : Nat) (ha : a < 128) (hb : b < 128) :
    isSub (compMask7 a) (compMask7 b) = isSub b a := by
  apply Bool.eq_iff_iff.mpr
  rw [isSub_iff_and, isSub_iff_and]
  have hbit : ∀ x, x < 128 → ∀ k, k < 7 → (compMask7 x).testBit k = !x.testBit k := fun x hx k hk => by
    have h127 : (127 : Nat).testBit k = true := by
      have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    simp [compMask7, Nat.testBit_xor, h127]
  constructor
  · intro he; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · have := congrArg (fun z => z.testBit k) he
      rw [Nat.testBit_and, hbit a ha k hk, hbit b hb k hk] at this
      rw [Nat.testBit_and]
      cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : b < 2 ^ k),
          Nat.testBit_lt_two_pow (by omega : a < 2 ^ k)]; simp
  · intro he; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · have := congrArg (fun z => z.testBit k) he
      rw [Nat.testBit_and] at this
      rw [Nat.testBit_and, hbit a ha k hk, hbit b hb k hk]
      cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
      have hca : compMask7 a < 128 := by simp [compMask7]; exact Nat.xor_lt_two_pow (by decide : 127 < 2^7) (by omega : a < 2^7)
      have hcb : compMask7 b < 128 := by simp [compMask7]; exact Nat.xor_lt_two_pow (by decide : 127 < 2^7) (by omega : b < 2^7)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : compMask7 a < 2 ^ k),
          Nat.testBit_lt_two_pow (by omega : compMask7 b < 2 ^ k)]; simp

theorem compMask7_isLt (a b : Nat) (ha : a < 128) (hb : b < 128) :
    isLt (compMask7 a) (compMask7 b) = isLt b a := by
  have hneq : (compMask7 a != compMask7 b) = (b != a) := by
    apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
    constructor
    · intro h e; exact h (e ▸ rfl)
    · intro h e; exact h (Eq.symm (by have := congrArg compMask7 e; rwa [compMask7_invol a ha, compMask7_invol b hb] at this))
  simp only [isLt, hneq, compMask7_isSub a b ha hb]

theorem compMask7_isComp (a b : Nat) (ha : a < 128) (hb : b < 128) :
    isComp (compMask7 a) (compMask7 b) = isComp a b := by
  simp only [isComp, compMask7_isSub a b ha hb, compMask7_isSub b a hb ha, Bool.or_comm]

theorem isAntichainProp_compMask7 (A : List Nat) (h : ∀ x ∈ A, x < 128)
    (hac : isAntichainProp A) : isAntichainProp (A.map compMask7) := fun a ha b hb hab => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  rw [compMask7_isComp u v (h u hu) (h v hv)]
  exact hac u hu v hv (fun e => hab (e ▸ rfl))

theorem isFishburnProp_compMask7 (F : List Nat) (h : ∀ x ∈ F, x < 128)
    (hfb : isFishburnProp F) : isFishburnProp (F.map compMask7) := fun a ha c hc => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hinc_or : isComp u v = true ∨ isComp u v = false := by cases isComp u v <;> simp
  rcases hinc_or with hcmp | hinc
  · simp only [isComp, Bool.or_eq_true] at hcmp
    rcases hcmp with huv | hvu
    · left; intro d hd hlt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      rw [compMask7_isLt u w (h u hu) (h w hw)] at hlt
      rw [compMask7_isLt v w (h v hv) (h w hw)]
      simp only [isLt, Bool.and_eq_true, bne_iff_ne] at hlt ⊢
      refine ⟨fun e => ?_, isSub_trans hlt.2 huv⟩
      subst e; exact hlt.1 (isSub_antisymm hlt.2 huv)
    · right; intro d hd hlt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      rw [compMask7_isLt v w (h v hv) (h w hw)] at hlt
      rw [compMask7_isLt u w (h u hu) (h w hw)]
      simp only [isLt, Bool.and_eq_true, bne_iff_ne] at hlt ⊢
      refine ⟨fun e => ?_, isSub_trans hlt.2 hvu⟩
      subst e; exact hlt.1 (isSub_antisymm hlt.2 hvu)
  · rcases downset_total_of_fishburn F hfb u v hu hv hinc with hl | hr
    · left; intro d hd hlt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      rw [compMask7_isLt u w (h u hu) (h w hw)] at hlt
      rw [compMask7_isLt v w (h v hv) (h w hw)]
      have hsub := hl w hw hlt
      have hne : w ≠ v := fun e => by
        subst e; have := Bool.and_eq_true _ _ |>.mp hlt
        simp [isComp, this.2] at hinc
      simp [isLt, hsub, hne]
    · right; intro d hd hlt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      rw [compMask7_isLt v w (h v hv) (h w hw)] at hlt
      rw [compMask7_isLt u w (h u hu) (h w hw)]
      have hsub := hr w hw hlt
      have hne : w ≠ u := fun e => by
        subst e; have := Bool.and_eq_true _ _ |>.mp hlt
        simp [isComp, this.2] at hinc
      simp [isLt, hsub, hne]

-- ============================================================
-- 1. Complete canonical (1, 6) interval closure: sumW7 F <= 157
-- ============================================================

private def wk7t (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem mem_1_5 (k : Nat) (h : 1 ≤ k ∧ k ≤ 5) : k ∈ ([1, 2, 3, 4, 5] : List Nat) := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem testBit_63_of_1_5 (k : Nat) (h : 1 ≤ k ∧ k ≤ 5) : (63 : Nat).testBit k = true := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem popCount_d_eq_5 (d : Nat) (hd : 1 ≤ d ∧ d ≤ 5) (t : Nat) (ht : t < (1 <<< d)) :
    M2ExactRamsey.popCount d t = M2ExactRamsey.popCount 5 t := by
  have hchk : ∀ d0, 1 ≤ d0 ∧ d0 ≤ 5 → (List.range (1 <<< d0)).all (fun u =>
    M2ExactRamsey.popCount d0 u == M2ExactRamsey.popCount 5 u) = true := by
    intro d0 hd0
    have hcases : d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl <;> decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (hchk d hd) t (List.mem_range.mpr ht))

private theorem w7_eq_wk7t (x : Nat) (_hx : x < 128) : w7 x = wk7t (popCount7 x) := rfl

private theorem popCount5_eq_popCount7 (x : Nat) (hx : x < 32) :
    M2ExactRamsey.popCount 5 x = popCount7 x := by
  have hc : (List.range 32).all (fun t => M2ExactRamsey.popCount 5 t == popCount7 t) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

theorem ab_1_6_with_A1_B1_le_157 (F N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup)
    (hfb : isFishburnProp F)
    (hNF : ∀ x ∈ N, x ∈ F) (hMF : ∀ m ∈ M, m ∈ F)
    (hA1N : 1 ∈ N) (hB1T : 63 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 63 = true)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 63 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 63 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacN : isAntichainProp N) (hacT : isAntichainProp T) (hacI : isAntichainProp I)
    (hNI_ac : isAntichainProp (N ++ I)) (hTI_ac : isAntichainProp (T ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) (hdisjTI : ∀ y ∈ T, ∀ z ∈ I, y ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  -- T = [63], so sumW7 T <= 15
  have hT15 : sumW7 T ≤ 15 := by
    have hmemT : ∀ y ∈ T, y ∈ ([63] : List Nat) := fun y hy => by
      by_cases he : y = 63
      · simp [he]
      · exfalso; have := hacT y hy 63 hB1T he; simp [isComp, (hbT y hy).2.2] at this
    exact Nat.le_trans (sumW7_sublist_le T [63] hndT hmemT) (by decide)
  -- Split N into {1}, singletons S (in {2,4,8,16,32}), and Nrest (popCount7 >= 2)
  let Nno1 := N.filter (fun x => x != 1)
  let S := Nno1.filter (fun x => popCount7 x == 1)
  let Nrest := Nno1.filter (fun x => popCount7 x != 1)
  have hN_sp : sumW7 N = 15 + 15 * S.length + sumW7 Nrest := by
    have h1 := sumW7_erase_of_mem N 1 hA1N
    have heq : N.erase 1 = Nno1 := by
      have haux : ∀ xs : List Nat, xs.Nodup → xs.erase 1 = xs.filter (fun x => x != 1) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x rs ih =>
          intro hxn; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
          by_cases hx1 : x = 1
          · subst hx1
            have : ∀ zs : List Nat, 1 ∉ zs → zs.filter (fun t => t != 1) = zs := by
              intro zs; induction zs with
              | nil => intro _; rfl
              | cons z zs ihz =>
                intro hn; have hne : z ≠ 1 := fun e => hn (e ▸ List.mem_cons_self)
                simp [bne_iff_ne.mpr hne, ihz (fun hm => hn (List.mem_cons_of_mem z hm))]
            simp [List.erase_cons_head, this rs hnot]
          · simp [bne_iff_ne.mpr hx1, ih hrn, beq_false_of_ne hx1]
      exact haux N hndN
    rw [heq] at h1
    have h2 := sumW7_filter_split Nno1 (fun x => popCount7 x == 1)
    have hfr : Nno1.filter (fun x => !(popCount7 x == 1)) = Nrest := by
      apply List.filter_congr; intro x _; simp [bne]
    rw [hfr] at h2
    have hSw : sumW7 S = 15 * S.length := by
      have haux : ∀ xs : List Nat, (∀ x ∈ xs, popCount7 x = 1) → sumW7 xs = 15 * xs.length := by
        intro xs; induction xs with
        | nil => intro _; simp [sumW7]
        | cons x rs ih =>
          intro hx; have hpc := hx x List.mem_cons_self
          simp only [sumW7, w7, hpc, ih (fun w hw => hx w (List.mem_cons_of_mem x hw)),
            List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      exact haux S (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
    have hw1 : w7 1 = 15 := by decide
    change sumW7 S + sumW7 Nrest = sumW7 Nno1 at h2
    omega
  -- Singleton bits Sbits subset of {1,2,3,4,5}
  let Sbits := [1,2,3,4,5].filter (fun k => S.contains (1 <<< k))
  have hSb_nd : Sbits.Nodup := (by decide : ([1,2,3,4,5] : List Nat).Nodup).filter _
  have hSb_lt : ∀ k ∈ Sbits, 1 ≤ k ∧ k ≤ 5 := fun k hk => by
    have hm := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have htest0_of_ns : ∀ z, isSub 1 z = false → z.testBit 0 = false := fun z hns => by
    cases ht : z.testBit 0
    · rfl
    · exfalso
      have hs : isSub 1 z = true := by
        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => rw [Nat.testBit_and, ht]; rfl
        | succ k => rw [Nat.testBit_and]; simp [Nat.testBit_succ]
      rw [hs] at hns; cases hns
  have hidx_app : ∀ (xs ys : List Nat) (a : Nat), a ∈ xs → (xs ++ ys).idxOf a = xs.idxOf a := by
    intro xs ys a ha; induction xs with
    | nil => cases ha
    | cons z zs ih =>
      by_cases hza : z = a
      · subst hza; simp [List.idxOf_cons_self]
      · simp [List.idxOf_cons, beq_false_of_ne hza, ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hza))]
  have hbit_ex : ∀ n, n ≠ 0 → ∃ k, n.testBit k = true := by
    intro n
    have haux : ∀ f n, n ≤ f → n ≠ 0 → ∃ k, n.testBit k = true := by
      intro f; induction f with
      | zero => intro n hn h0; omega
      | succ f ih =>
        intro n hn h0
        cases hm : n % 2
        · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
          exact ⟨k + 1, by rwa [Nat.testBit_succ]⟩
        · exact ⟨0, by rw [Nat.testBit_zero]; exact decide_eq_true (by omega)⟩
    exact fun hn => haux n n (Nat.le_refl _) hn
  have hS_sub : ∀ x ∈ S, ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ x = 1 <<< k := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
    have hpc : popCount7 x = 1 := eq_of_beq hx'.2
    have hne1 : x ≠ 1 := bne_iff_ne.mp hx''.2
    have hlt63 : x < 63 := by
      have hlt := (hbN x hx''.1).2.2
      have := (isSub_iff_and x 63).mp (Bool.and_eq_true _ _ |>.mp hlt).2
      have := Nat.and_le_right (n := x) (m := 63)
      have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
    have hall : (List.range' 1 62).all (fun t =>
      !(popCount7 t == 1) || t == 1 || ([1,2,3,4,5] : List Nat).any (fun k => t == 1 <<< k)) = true := by decide
    have hx1 : 1 ≤ x := (hbN x hx''.1).1
    have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true, beq_iff_eq] at hr
    rcases hr with (h | h) | ⟨k, hk, he⟩
    · exact absurd hpc h
    · exact absurd h hne1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨k, by omega, by omega, he⟩
  have hSb_len : Sbits.length = S.length := by
    have hnd_m : (Sbits.map (1 <<< ·)).Nodup := map_nodup_of_inj hSb_nd (fun a ha b hb he => by
      have ha' := hSb_lt a ha; have hb' := hSb_lt b hb
      have ha5 : a=1∨a=2∨a=3∨a=4∨a=5 := by omega
      have hb5 : b=1∨b=2∨b=3∨b=4∨b=5 := by omega
      rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;>
        first | rfl | (exfalso; revert he; decide))
    have hl1 := list_len_le_of_nodup_subset (Sbits.map (1 <<< ·)) S hnd_m (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
    have hl2 := list_len_le_of_nodup_subset S (Sbits.map (1 <<< ·)) ((hndN.filter _).filter _) (fun x hx => by
      obtain ⟨k, hk1, hk2, rfl⟩ := hS_sub x hx
      refine List.mem_map_of_mem (f := (1 <<< ·)) (List.mem_filter.mpr ⟨mem_1_5 k ⟨hk1, hk2⟩, List.contains_iff_mem.mpr hx⟩))
    rw [List.length_map] at hl1 hl2; omega
  have hS_le5 : S.length ≤ 5 := by
    have := list_len_le_of_nodup_subset Sbits [1,2,3,4,5] hSb_nd (fun k hk => (List.mem_filter.mp hk).1)
    simp at this; omega
  by_cases hs5 : S.length = 5
  · -- s = 5: all 5 singletons {2,4,8,16,32} in N <= F => sumW7 M <= 16 via ab16_s5_M_le_16!
    have hsing : ∀ k, 1 ≤ k ∧ k ≤ 5 → (1 <<< k) ∈ F := fun k hk => by
      have hSb_5 : Sbits.length = 5 := by omega
      have hk_in : k ∈ Sbits := by
        by_cases hkm : k ∈ Sbits
        · exact hkm
        · exfalso
          have hl := list_len_le_of_nodup_subset Sbits (([1,2,3,4,5] : List Nat).erase k) hSb_nd (fun j hj =>
            (List.mem_erase_of_ne (fun (e : j = k) => hkm (e ▸ hj))).mpr (List.mem_filter.mp hj).1)
          have hkin : k ∈ ([1,2,3,4,5] : List Nat) := mem_1_5 k hk
          have her := List.length_erase_of_mem hkin; simp only [List.length_cons, List.length_nil] at her; omega
      exact hNF _ (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hk_in).2)).1).1
    have hM16 := ab16_s5_M_le_16 F M hndM hfb hMF (fun m hm => ⟨(hbM m hm).2.2.1, (hbM m hm).2.2.2⟩) hsing
    have hI15 : sumW7 I ≤ 15 := by
      have hmemI : ∀ z ∈ I, z ∈ ([64] : List Nat) := fun z hz => by
        have hbit0 : z.testBit 0 = false := by
          have hne : z ≠ 1 := fun e => hdisjNI 1 hA1N z hz e.symm
          have hnc := hNI_ac 1 (List.mem_append_left _ hA1N) z (List.mem_append_right _ hz) (Ne.symm hne)
          exact htest0_of_ns z (Bool.or_eq_false_iff.mp hnc).1
        have hbits : ∀ k, 1 ≤ k ∧ k ≤ 5 → z.testBit k = false := fun k hk => by
          have hkin_s : k ∈ Sbits := by
            by_cases hkm : k ∈ Sbits
            · exact hkm
            · exfalso
              have hSb_5 : Sbits.length = 5 := by omega
              have hl := list_len_le_of_nodup_subset Sbits (([1,2,3,4,5] : List Nat).erase k) hSb_nd (fun j hj =>
                (List.mem_erase_of_ne (fun (e' : j = k) => hkm (e' ▸ hj))).mpr (List.mem_filter.mp hj).1)
              have hkin : k ∈ ([1,2,3,4,5] : List Nat) := by
                have hk5 : k=1∨k=2∨k=3∨k=4∨k=5 := by omega
                rcases hk5 with rfl|rfl|rfl|rfl|rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              have her := List.length_erase_of_mem hkin; simp only [List.length_cons, List.length_nil] at her; omega
          have hmemN : (1 <<< k) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hkin_s).2)).1).1
          have hne : z ≠ 1 <<< k := fun e => hdisjNI (1 <<< k) hmemN z hz e.symm
          have hnc := hNI_ac (1 <<< k) (List.mem_append_left _ hmemN) z (List.mem_append_right _ hz) (Ne.symm hne)
          have hns : isSub (1 <<< k) z = false := (Bool.or_eq_false_iff.mp hnc).1
          cases ht : z.testBit k
          · rfl
          · exfalso; have hs : isSub (1 <<< k) z = true := by
              simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases hjk : j = k
              · subst hjk; simp [ht]
              · simp [hjk]
            rw [hs] at hns; cases hns
        have hz64 : z = 64 := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk0 : k = 0
          · subst hk0; exact hbit0
          · by_cases hk5 : k ≤ 5
            · rw [hbits k ⟨by omega, hk5⟩]
              have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
              rcases hk' with rfl|rfl|rfl|rfl|rfl <;> rfl
            · by_cases hk6 : k = 6
              · subst hk6; cases hz6 : z.testBit 6
                · exfalso
                  have hzl1 := (hbI z hz).1; have hzu2 := (hbI z hz).2
                  have hlt64 : z < 64 := by
                    if hge : 64 ≤ z then
                      exfalso
                      have h6t : z.testBit 6 = true := by
                        rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
                      rw [h6t] at hz6; cases hz6
                    else omega
                  have hz0 : z = 0 := by
                    apply Nat.eq_of_testBit_eq; intro j
                    by_cases hj0 : j = 0
                    · subst hj0; exact hbit0
                    · by_cases hj5 : j ≤ 5
                      · rw [hbits j ⟨by omega, hj5⟩]; simp
                      · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j); omega : z < 2 ^ j)]; simp
                  omega
                · rfl
              · rw [Nat.testBit_lt_two_pow (by have := (hbI z hz).2; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]
                rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]
        simp [hz64]
      exact Nat.le_trans (sumW7_sublist_le I [64] hndI hmemI) (by decide)
    -- Nrest = [] since all 5 bits in {1..5} are in S!
    have hNr0 : sumW7 Nrest = 0 := by
      cases hNrf : Nrest with
      | nil => simp [sumW7]
      | cons x _ =>
        exfalso
        have hx : x ∈ Nrest := by rw [hNrf]; exact List.mem_cons_self
        have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
        have hlt63 : x < 63 := by
          have hlt := (hbN x hx''.1).2.2
          have := (isSub_iff_and x 63).mp (Bool.and_eq_true _ _ |>.mp hlt).2
          have := Nat.and_le_right (n := x) (m := 63)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
        have hpc : popCount7 x ≠ 1 := by simpa [bne] using hx'.2
        have hnot0 : x.testBit 0 = false := by
          have hnc := hacN 1 hA1N x hx''.1 (Ne.symm (bne_iff_ne.mp hx''.2))
          exact htest0_of_ns x (Bool.or_eq_false_iff.mp hnc).1
        have hne0 : x ≠ 0 := by have := (hbN x hx''.1).1; omega
        have hall : (List.range' 1 62).all (fun t => t.testBit 0 || ([1,2,3,4,5] : List Nat).any (fun k => t.testBit k)) = true := by decide
        have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, List.any_eq_true] at hr
        rcases hr with h | ⟨k, hk, hxk⟩
        · rw [hnot0] at h; cases h
        · have hk' : 1 ≤ k ∧ k ≤ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
          have hSb_5 : Sbits.length = 5 := by omega
          have hk_in : k ∈ Sbits := by
            by_cases hkm : k ∈ Sbits; exact hkm
            exfalso
            have hl := list_len_le_of_nodup_subset Sbits (([1,2,3,4,5] : List Nat).erase k) hSb_nd (fun j hj =>
              (List.mem_erase_of_ne (fun (e' : j = k) => hkm (e' ▸ hj))).mpr (List.mem_filter.mp hj).1)
            have hkin : k ∈ ([1,2,3,4,5] : List Nat) := mem_1_5 k hk'
            have her := List.length_erase_of_mem hkin; simp at her; omega
          have hmemN : (1 <<< k) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hk_in).2)).1).1
          have hne_xk : x ≠ 1 <<< k := fun e => by
            rw [e] at hpc
            have : k=1∨k=2∨k=3∨k=4∨k=5 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> revert hpc <;> decide
          have hnc := hacN (1 <<< k) hmemN x hx''.1 (Ne.symm hne_xk)
          have hns : isSub (1 <<< k) x = false := (Bool.or_eq_false_iff.mp hnc).1
          have hs : isSub (1 <<< k) x = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hjk : j = k; subst hjk; simp [hxk]; simp [hjk]
          rw [hs] at hns; cases hns
    omega
  · -- s in {0..4}: M <= 47 (R4MaxM16.maxM_1_6_le_47), LYM on Nrest + I gives <= 157!
    have hs_le4 : S.length ≤ 4 := by omega
    let d := 5 - S.length
    have hd_b : 1 ≤ d ∧ d ≤ 5 := by omega
    have hM47 : sumW7 M ≤ 47 :=
      maxM_1_6_le_47 M hndM (fun m hm => hbM m hm) (fun a ha c hc => by
        rcases hfb a (hMF a ha) c (hMF c hc) with hl | hr
        · left; intro y hy; exact hl y (hMF y hy)
        · right; intro y hy; exact hr y (hMF y hy))
    -- Permute the d non-singleton bits of {1..5} to {0..d-1}, sending Sbits to {d..4}, fixing 0 and 6!
    let remBits := [1,2,3,4,5].filter (fun k => !Sbits.contains k)
    let ord := remBits ++ Sbits
    have hord_nd : ord.Nodup := by
      rw [List.nodup_append]
      refine ⟨((by decide : ([1,2,3,4,5] : List Nat).Nodup).filter _), hSb_nd, fun a ha b hb he => ?_⟩
      subst he; have hf := (List.mem_filter.mp ha).2; rw [List.contains_iff_mem.mpr hb] at hf; cases hf
    have hord_len : ord.length = 5 := by
      have hf := list_len_filter_add [1,2,3,4,5] (fun k => Sbits.contains k)
      have h1 : ([1,2,3,4,5].filter (fun k => Sbits.contains k)).length = Sbits.length := by
        have ha : ∀ k ∈ [1,2,3,4,5].filter (fun k => Sbits.contains k), k ∈ Sbits := fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2
        have hb : ∀ k ∈ Sbits, k ∈ [1,2,3,4,5].filter (fun k => Sbits.contains k) := fun k hk => List.mem_filter.mpr ⟨(List.mem_filter.mp hk).1, List.contains_iff_mem.mpr hk⟩
        have l1 := list_len_le_of_nodup_subset _ _ ((by decide : ([1,2,3,4,5] : List Nat).Nodup).filter _) ha
        have l2 := list_len_le_of_nodup_subset _ _ hSb_nd hb; omega
      simp only [ord, List.length_append, remBits, List.length_cons, List.length_nil] at hf ⊢; omega
    have hmem_all : ∀ k, 1 ≤ k ∧ k ≤ 5 → k ∈ ord := fun k hk => by
      by_cases hks : k ∈ Sbits
      · exact List.mem_append_right _ hks
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨by
          have : k=1∨k=2∨k=3∨k=4∨k=5 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, by simp [hks]⟩)
    let f : Nat → Nat := fun k => if 1 ≤ k ∧ k ≤ 5 then ord.idxOf k + 1 else k
    have hidx_g : ∀ (xs : List Nat) (x : Nat) (hx : x ∈ xs), xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
      intro xs x hx; induction xs with
      | nil => cases hx
      | cons z zs ih =>
        by_cases hzx : z = x; subst hzx; simp [List.idxOf_cons_self]
        have hb := beq_false_of_ne hzx
        simp only [List.idxOf_cons, hb]; exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hzx))
    have hf_perm : isPerm7 f := ⟨fun k hk => by
        by_cases h15 : 1 ≤ k ∧ k ≤ 5
        · simp only [f, h15, and_self, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h15); omega
        · simp only [f, h15, ↓reduceIte]; exact hk,
      fun a b ha hb he => by
        by_cases h15a : 1 ≤ a ∧ a ≤ 5 <;> by_cases h15b : 1 ≤ b ∧ b ≤ 5
        · simp only [f, h15a, h15b, and_self, ↓reduceIte] at he
          have he' : ord.idxOf a = ord.idxOf b := by omega
          have h1 := hidx_g ord a (hmem_all a h15a); have h2 := hidx_g ord b (hmem_all b h15b)
          rw [← h1, ← h2]; congr 1
        · simp only [f, h15a, h15b, and_self, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all a h15a); omega
        · simp only [f, h15a, h15b, and_self, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all b h15b); omega
        · simp only [f, h15a, h15b, ↓reduceIte] at he; exact he⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hf6 : f 6 = 6 := by simp [f]
    -- Under f, every singleton bit k in Sbits maps to >= d + 1!
    have hf_sb : ∀ k ∈ Sbits, d + 1 ≤ f k := fun k hk => by
      have hk15 := hSb_lt k hk
      simp only [f, hk15, and_self, ↓reduceIte]
      have hge : remBits.length ≤ ord.idxOf k := by
        have hget : ord[ord.idxOf k]'(List.idxOf_lt_length_of_mem (hmem_all k hk15)) = k := hidx_g ord k (hmem_all k hk15)
        by_cases hlt : ord.idxOf k < remBits.length
        · exfalso
          have hrem : k ∈ remBits := by
            have := List.getElem_append_left (bs := Sbits) hlt (h' := by rw [List.length_append]; omega)
            rw [this] at hget; rw [← hget]; exact List.getElem_mem hlt
          have hcf := (List.mem_filter.mp hrem).2; rw [List.contains_iff_mem.mpr hk] at hcf; cases hcf
        · omega
      have hrem_len : remBits.length = d := by
        simp only [ord, List.length_append] at hord_len; omega
      omega
    -- Map Nrest via (permMask7 f x) >>> 1 into B_d (size >= 2)!
    let Nr' := Nrest.map (fun x => permMask7 f x >>> 1)
    have hNr_b0 : ∀ x ∈ Nrest, (permMask7 f x).testBit 0 = false := fun x hx => by
      have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
      rw [permMask7_testBit_of_eq f hf_perm x 0 0 (by omega) hf0]
      have hnc := hacN 1 hA1N x hx''.1 (Ne.symm (bne_iff_ne.mp hx''.2))
      exact htest0_of_ns x (Bool.or_eq_false_iff.mp hnc).1
    have hNr_hi : ∀ x ∈ Nrest, ∀ j, d + 1 ≤ j → j < 7 → (permMask7 f x).testBit j = false := fun x hx j hlo hj7 => by
      have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
      obtain ⟨c, hc, hfc⟩ := isPerm7_surj' f hf_perm j hj7
      rw [permMask7_testBit_of_eq f hf_perm x c j hc hfc]
      by_cases hc6 : c = 6
      · subst hc6; have hlt := (hbN x hx''.1).2.2
        have := (isSub_iff_and x 63).mp (Bool.and_eq_true _ _ |>.mp hlt).2
        have := Nat.and_le_right (n := x) (m := 63)
        rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ 6)]
      · have hc15 : 1 ≤ c ∧ c ≤ 5 := by
          by_cases hc0 : c = 0; subst hc0; rw [hf0] at hfc; omega; omega
        have hc_in : c ∈ Sbits := by
          by_cases hcm : c ∈ Sbits; exact hcm
          exfalso
          have hrem : c ∈ remBits := List.mem_filter.mpr ⟨mem_1_5 c hc15, by simp [hcm]⟩
          have hidx_lt : ord.idxOf c < remBits.length := by
            have h2 := List.idxOf_lt_length_of_mem hrem
            have h1 : ord.idxOf c = remBits.idxOf c := hidx_app remBits Sbits c hrem
            omega
          have hrem_len : remBits.length = d := by simp only [ord, List.length_append] at hord_len; omega
          simp only [f, hc15, and_self, ↓reduceIte] at hfc; omega
        have hmemN : (1 <<< c) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hc_in).2)).1).1
        have hne_xc : x ≠ 1 <<< c := fun e => by
          have hpc : popCount7 x ≠ 1 := by simpa [bne] using hx'.2
          rw [e] at hpc
          have : c=1∨c=2∨c=3∨c=4∨c=5 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl <;> revert hpc <;> decide
        have hnc := hacN (1 <<< c) hmemN x hx''.1 (Ne.symm hne_xc)
        have hns : isSub (1 <<< c) x = false := (Bool.or_eq_false_iff.mp hnc).1
        cases ht : x.testBit c; rfl
        exfalso; have : isSub (1 <<< c) x = true := by
          simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
          by_cases hkc : k = c; subst hkc; simp [ht]; simp [hkc]
        rw [this] at hns; cases hns
    have hNr_lt : ∀ x ∈ Nrest, permMask7 f x >>> 1 < (1 <<< d) := fun x hx => by
      have htb_f : ∀ k, d ≤ k → (permMask7 f x >>> 1).testBit k = false := fun k hk => by
        rw [Nat.testBit_shiftRight]
        by_cases hk7 : 1 + k < 7
        · exact hNr_hi x hx (1 + k) (by omega) hk7
        · exact Nat.testBit_lt_two_pow (by have := permMask7_lt_128 f hf_perm x; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ 1 + k); omega)
      apply Nat.lt_of_not_le; intro hge
      have hne0 : (permMask7 f x >>> 1) >>> d ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]; have hpos := Nat.two_pow_pos d
        intro hz; have := Nat.div_eq_zero_iff.mp hz
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hge; omega
      obtain ⟨k, hk⟩ := hbit_ex _ hne0
      rw [Nat.testBit_shiftRight] at hk
      rw [htb_f (d + k) (by omega)] at hk; cases hk
    have hNr_eq : ∀ x ∈ Nrest, M2ExactRamsey.popCount d (permMask7 f x >>> 1) = popCount7 x := fun x hx => by
      have hlt := hNr_lt x hx
      have hlt32 : permMask7 f x >>> 1 < 32 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 5)
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; omega
      have hpc_eq : ∀ y, y < 128 → y.testBit 0 = false → popCount7 (y >>> 1) = popCount7 y := fun y hy hb => by
        have hall : (List.range 128).all (fun t => t.testBit 0 || (popCount7 (t >>> 1) == popCount7 t)) = true := by decide
        have hr := List.all_eq_true.mp hall y (List.mem_range.mpr hy)
        simp only [Bool.or_eq_true, beq_iff_eq] at hr
        exact hr.resolve_left (by rw [hb]; decide)
      have hp5 := popCount_d_eq_5 d hd_b (permMask7 f x >>> 1) hlt
      rw [hp5, popCount5_eq_popCount7 _ hlt32, hpc_eq _ (permMask7_lt_128 f hf_perm x) (hNr_b0 x hx), permMask7_popCount7 f hf_perm x]
    have hNr_nd : Nr'.Nodup := map_nodup_of_inj ((hndN.filter _).filter _) (fun u hu v hv he => by
      have h1 : permMask7 f u = permMask7 f v := by
        apply Nat.eq_of_testBit_eq; intro k; cases k
        · rw [hNr_b0 u hu, hNr_b0 v hv]
        · rename_i k'; have := congrArg (fun t => t.testBit k') he; simpa [Nat.testBit_shiftRight, Nat.add_comm] using this
      exact permMask7_inj f hf_perm u v (by have := (hbN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1).2.1; omega)
        (by have := (hbN v (List.mem_filter.mp (List.mem_filter.mp hv).1).1).2.1; omega) h1)
    have hNr_ac : isAntichainProp Nr' := fun a ha b hb hab => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hsub_eq : ∀ s t, s.testBit 0 = false → t.testBit 0 = false → isSub (s >>> 1) (t >>> 1) = isSub s t := fun s t hs ht => by
        apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
        · intro he; apply Nat.eq_of_testBit_eq; intro k; cases k
          · rw [Nat.testBit_and, hs]; simp
          · rename_i k'; have := congrArg (fun w => w.testBit k') he; simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm] using this
        · intro he; apply Nat.eq_of_testBit_eq; intro k
          have := congrArg (fun w => w.testBit (1 + k)) he; simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
      have hne_uv : u ≠ v := fun e => hab (e ▸ rfl)
      have hnc := hacN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v (List.mem_filter.mp (List.mem_filter.mp hv).1).1 hne_uv
      have hnp := permMask7_isComp f hf_perm u v (by have := (hbN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1).2.1; omega)
        (by have := (hbN v (List.mem_filter.mp (List.mem_filter.mp hv).1).1).2.1; omega)
      simp only [isComp, hsub_eq _ _ (hNr_b0 u hu) (hNr_b0 v hv), hsub_eq _ _ (hNr_b0 v hv) (hNr_b0 u hu)]
      rw [← hnp] at hnc; exact hnc
    have hNr_bd := lym_ab16_Nrest d hd_b Nr' hNr_nd (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      refine ⟨hNr_lt u hu, ?_⟩
      rw [hNr_eq u hu]
      have hu' := List.mem_filter.mp hu; have hu'' := List.mem_filter.mp hu'.1
      have hne1 : popCount7 u ≠ 1 := by simpa [bne] using hu'.2
      have hpos : 1 ≤ popCount7 u := by
        have := (hbN u hu''.1).1; have := (hbN u hu''.1).2.1
        have hall : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t)) = true := by decide
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hall u (List.mem_range'.mpr ⟨u - 1, by omega, by omega⟩))
      omega) hNr_ac
    have hNr_sum : sumW7 Nrest = (Nr'.map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum := by
      have haux : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ Nrest) →
          sumW7 xs = ((xs.map (fun x => permMask7 f x >>> 1)).map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum := by
        intro xs; induction xs with
        | nil => intro _; simp [sumW7]
        | cons x rs ih =>
          intro hs; have hx := hs x List.mem_cons_self
          have hw_eq : w7 x = wk7 (M2ExactRamsey.popCount d (permMask7 f x >>> 1)) := by
            rw [hNr_eq x hx]; rfl
          simp only [List.map_cons, List.sum_cons, sumW7, hw_eq, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
      exact haux Nrest (fun x hx => hx)
    -- Map I via (permMask7 f z &&& 63) >>> 1 into B_d (bit 6 = 1, bit 0 = 0, Sbits = 0)!
    let I' := I.map (fun z => (permMask7 f z &&& 63) >>> 1)
    have hI_b0 : ∀ z ∈ I, (permMask7 f z).testBit 0 = false := fun z hz => by
      rw [permMask7_testBit_of_eq f hf_perm z 0 0 (by omega) hf0]
      have hne : z ≠ 1 := fun e => hdisjNI 1 hA1N z hz e.symm
      have hnc := hNI_ac 1 (List.mem_append_left _ hA1N) z (List.mem_append_right _ hz) (Ne.symm hne)
      exact htest0_of_ns z (Bool.or_eq_false_iff.mp hnc).1
    have hI_b6 : ∀ z ∈ I, (permMask7 f z).testBit 6 = true := fun z hz => by
      rw [permMask7_testBit_of_eq f hf_perm z 6 6 (by omega) hf6]
      cases ht : z.testBit 6
      · exfalso
        have hlt64 : z < 64 := by
          if hge : 64 ≤ z then
            exfalso
            have h6t : z.testBit 6 = true := by
              have hzu := (hbI z hz).2
              rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
            rw [h6t] at ht; cases ht
          else omega
        have hsub63 : isSub z 63 = true := by
          simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k < 6
          · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
            have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
            rw [h63b]; simp
          · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k); omega)]; simp
        have hne : z ≠ 63 := fun e => hdisjTI 63 hB1T z hz e.symm
        have hnc := hTI_ac z (List.mem_append_right _ hz) 63 (List.mem_append_left _ hB1T) hne
        simp [isComp, hsub63] at hnc
      · rfl
    have hI_hi : ∀ z ∈ I, ∀ j, d + 1 ≤ j → j < 6 → (permMask7 f z).testBit j = false := fun z hz j hlo hj6 => by
      obtain ⟨c, hc, hfc⟩ := isPerm7_surj' f hf_perm j (by omega)
      rw [permMask7_testBit_of_eq f hf_perm z c j hc hfc]
      have hne6 : c ≠ 6 := fun e => by subst e; rw [hf6] at hfc; omega
      have hne0 : c ≠ 0 := fun e => by subst e; rw [hf0] at hfc; omega
      have hc15 : 1 ≤ c ∧ c ≤ 5 := by omega
      have hc_in : c ∈ Sbits := by
        by_cases hcm : c ∈ Sbits; exact hcm
        exfalso
        have hrem : c ∈ remBits := List.mem_filter.mpr ⟨mem_1_5 c hc15, by simp [hcm]⟩
        have hidx_lt : ord.idxOf c < remBits.length := by
          have h2 := List.idxOf_lt_length_of_mem hrem
          have h1 : ord.idxOf c = remBits.idxOf c := hidx_app remBits Sbits c hrem
          omega
        have hrem_len : remBits.length = d := by simp only [ord, List.length_append] at hord_len; omega
        simp only [f, hc15, and_self, ↓reduceIte] at hfc; omega
      have hmemN : (1 <<< c) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hc_in).2)).1).1
      have hne_zc : z ≠ 1 <<< c := fun e => hdisjNI (1 <<< c) hmemN z hz e.symm
      have hnc := hNI_ac (1 <<< c) (List.mem_append_left _ hmemN) z (List.mem_append_right _ hz) (Ne.symm hne_zc)
      have hns : isSub (1 <<< c) z = false := (Bool.or_eq_false_iff.mp hnc).1
      cases ht : z.testBit c; rfl
      exfalso; have : isSub (1 <<< c) z = true := by
        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
        by_cases hkc : k = c; subst hkc; simp [ht]; simp [hkc]
      rw [this] at hns; cases hns
    have hI_lt : ∀ z ∈ I, (permMask7 f z &&& 63) >>> 1 < (1 <<< d) := fun z hz => by
      have htb_f : ∀ k, d ≤ k → ((permMask7 f z &&& 63) >>> 1).testBit k = false := fun k hk => by
        rw [Nat.testBit_shiftRight, Nat.testBit_and]
        by_cases hk6 : 1 + k < 6
        · rw [hI_hi z hz (1 + k) (by omega) (by omega)]; simp
        · have h63f : (63 : Nat).testBit (1 + k) = false :=
            Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ 1 + k); omega)
          rw [h63f]; simp
      apply Nat.lt_of_not_le; intro hge
      have hne0 : ((permMask7 f z &&& 63) >>> 1) >>> d ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]; have hpos := Nat.two_pow_pos d
        intro hz; have := Nat.div_eq_zero_iff.mp hz
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hge; omega
      obtain ⟨k, hk⟩ := hbit_ex _ hne0
      rw [Nat.testBit_shiftRight] at hk
      rw [htb_f (d + k) (by omega)] at hk; cases hk
    have hI_eq : ∀ z ∈ I, M2ExactRamsey.popCount d ((permMask7 f z &&& 63) >>> 1) + 1 = popCount7 z := fun z hz => by
      have hlt := hI_lt z hz
      have hlt32 : (permMask7 f z &&& 63) >>> 1 < 32 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 5)
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; omega
      have hp5 := popCount_d_eq_5 d hd_b ((permMask7 f z &&& 63) >>> 1) hlt
      have hpc_eq : ∀ y, y < 128 → y.testBit 0 = false → y.testBit 6 = true →
          popCount7 ((y &&& 63) >>> 1) + 1 = popCount7 y := fun y hy hb0 hb6 => by
        have hall : (List.range 128).all (fun t =>
          t.testBit 0 || !t.testBit 6 || (popCount7 ((t &&& 63) >>> 1) + 1 == popCount7 t)) = true := by decide
        have hr := List.all_eq_true.mp hall y (List.mem_range.mpr hy)
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
        rcases hr with (h | h) | h
        · rw [hb0] at h; cases h
        · rw [hb6] at h; cases h
        · exact h
      rw [hp5, popCount5_eq_popCount7 _ hlt32,
          hpc_eq _ (permMask7_lt_128 f hf_perm z) (hI_b0 z hz) (hI_b6 z hz),
          permMask7_popCount7 f hf_perm z]
    have hI_inj_eq : ∀ u ∈ I, ∀ v ∈ I, (permMask7 f u &&& 63) >>> 1 = (permMask7 f v &&& 63) >>> 1 → u = v := fun u hu v hv he => by
      have h1 : permMask7 f u = permMask7 f v := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk0 : k = 0; subst hk0; rw [hI_b0 u hu, hI_b0 v hv]
        by_cases hk6 : k = 6; subst hk6; rw [hI_b6 u hu, hI_b6 v hv]
        by_cases hklt : k < 6
        · have := congrArg (fun t => t.testBit (k - 1)) he
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
              show 1 + (k - 1) = k from by omega] at this
          have h63t : (63 : Nat).testBit k = true := testBit_63_of_1_5 k ⟨by omega, by omega⟩
          simpa [h63t] using this
        · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
          rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 f hf_perm u; omega),
              Nat.testBit_lt_two_pow (by have := permMask7_lt_128 f hf_perm v; omega)]
      exact permMask7_inj f hf_perm u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega) h1
    have hI_nd' : I'.Nodup := map_nodup_of_inj hndI hI_inj_eq
    have hI_ac' : isAntichainProp I' := fun a ha b hb hab => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hsub_eq : ∀ s t, s < 128 → t < 128 → s.testBit 0 = false → t.testBit 0 = false →
          s.testBit 6 = true → t.testBit 6 = true →
          isSub ((s &&& 63) >>> 1) ((t &&& 63) >>> 1) = isSub s t := fun s t hs ht hs0 ht0 hs6 ht6 => by
        apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
        · intro he; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk0 : k = 0; subst hk0; rw [Nat.testBit_and, hs0]; simp
          by_cases hk6 : k = 6; subst hk6; rw [Nat.testBit_and, hs6, ht6]; simp
          by_cases hklt : k < 6
          · have := congrArg (fun w => w.testBit (k - 1)) he
            rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                show 1 + (k - 1) = k from by omega] at this
            have h63t : (63 : Nat).testBit k = true := testBit_63_of_1_5 k ⟨by omega, by omega⟩
            rw [Nat.testBit_and]; simpa [h63t] using this
          · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
            rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : s < 2 ^ k)]; simp
        · intro he; apply Nat.eq_of_testBit_eq; intro k
          have := congrArg (fun w => w.testBit (1 + k)) he
          rw [Nat.testBit_and] at this
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
          cases (63 : Nat).testBit (1 + k) <;> simp_all
      have hne_uv : u ≠ v := fun e => hab (e ▸ rfl)
      have hnc := hacI u hu v hv hne_uv
      have hnp := permMask7_isComp f hf_perm u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega)
      simp only [isComp,
        hsub_eq _ _ (permMask7_lt_128 f hf_perm u) (permMask7_lt_128 f hf_perm v) (hI_b0 u hu) (hI_b0 v hv) (hI_b6 u hu) (hI_b6 v hv),
        hsub_eq _ _ (permMask7_lt_128 f hf_perm v) (permMask7_lt_128 f hf_perm u) (hI_b0 v hv) (hI_b0 u hu) (hI_b6 v hv) (hI_b6 u hu)]
      rw [← hnp] at hnc; exact hnc
    have hI_bd := lym_ab16_I d hd_b I' hI_nd' (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hI_lt u hu) hI_ac'
    have hI_sum_eq : sumW7 I = (I'.map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum := by
      have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
          sumW7 xs = ((xs.map (fun z => (permMask7 f z &&& 63) >>> 1)).map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum := by
        intro xs; induction xs with
        | nil => intro _; simp [sumW7]
        | cons z rs ih =>
          intro hs; have hz := hs z List.mem_cons_self
          have hw_eq : w7 z = wk7 (M2ExactRamsey.popCount d ((permMask7 f z &&& 63) >>> 1) + 1) := by
            rw [hI_eq z hz]; rfl
          simp only [List.map_cons, List.sum_cons, sumW7, hw_eq, ih (fun y hy => hs y (List.mem_cons_of_mem z hy))]
      exact haux I (fun z hz => hz)
    have hNr_val : sumW7 Nrest ≤ capN d := by
      rw [hNr_sum]; exact hNr_bd
    have hI_sum : sumW7 I ≤ capI d := by
      rw [hI_sum_eq]; exact hI_bd
    have hd5 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hd5 with h | h | h | h | h
    · simp only [h, capN, capI] at hNr_val hI_sum ⊢; omega
    · simp only [h, capN, capI] at hNr_val hI_sum ⊢; omega
    · simp only [h, capN, capI] at hNr_val hI_sum ⊢; omega
    · simp only [h, capN, capI] at hNr_val hI_sum ⊢; omega
    · simp only [h, capN, capI] at hNr_val hI_sum ⊢; omega

-- ============================================================
-- 2. Unified cut-vertex closure for ALL b in {1..5}: sumW7 F <= 157
-- ============================================================

private theorem popCount7_eq_filter_len (z : Nat) :
    popCount7 z = ((List.range 7).filter (fun i => z.testBit i)).length := by
  have hb : ∀ i k : Nat, k = 1 <<< i → (if (z &&& k != 0) = true then 1 else 0) = (if z.testBit i then 1 else 0) := by
    intro i k hk; subst hk
    have heq : (z &&& (1 <<< i) != 0) = z.testBit i := by
      apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, ne_eq]
      exact ⟨fun hn => by
          cases ht : z.testBit i
          · exfalso; apply hn; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.zero_testBit, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hji : j = i; subst hji; simp [ht]; simp [hji]
          · rfl,
        fun ht hz => by have := congrArg (fun x => x.testBit i) hz; simp [Nat.testBit_and, ht] at this⟩
    rw [heq]
  simp only [popCount7, List.range_succ, List.range_zero, List.nil_append, List.filter_append,
    List.filter_cons, List.filter_nil, List.length_append, hb 0 1 rfl, hb 1 2 rfl, hb 2 4 rfl,
    hb 3 8 rfl, hb 4 16 rfl, hb 5 32 rfl, hb 6 64 rfl]
  cases z.testBit 0 <;> cases z.testBit 1 <;> cases z.testBit 2 <;> cases z.testBit 3 <;>
    cases z.testBit 4 <;> cases z.testBit 5 <;> cases z.testBit 6 <;> rfl

private theorem popCount7_lt_of_isLt {a b : Nat} (ha : a ≤ 126) (hb : b ≤ 126)
    (hlt : isLt a b = true) : popCount7 a < popCount7 b := by
  have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
  have hsb := (Bool.and_eq_true _ _ |>.mp hlt).2
  have hbit : ∀ i, i < 7 → a.testBit i = true → b.testBit i = true := fun i _ hia => by
    have hand := (isSub_iff_and a b).mp hsb
    have := congrArg (fun z => z.testBit i) hand; rw [Nat.testBit_and, hia, Bool.true_and] at this; exact this
  have hdiff : ∃ i0 < 7, a.testBit i0 = false ∧ b.testBit i0 = true := by
    cases h : (List.range 7).any (fun i => !a.testBit i && b.testBit i)
    · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 7
      · cases hka : a.testBit k
        · have hf := List.any_eq_false.mp h k (List.mem_range.mpr hk)
          cases hkb : b.testBit k; rfl; simp [hka, hkb] at hf
        · rw [hbit k hk hka]
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
        rw [Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    · obtain ⟨i, hi, hxt⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxt
      exact ⟨i, List.mem_range.mp hi, hxt.1, hxt.2⟩
  obtain ⟨i0, hi0, hBf, hyt⟩ := hdiff
  rw [popCount7_eq_filter_len a, popCount7_eq_filter_len b]
  have hnd1 := (List.nodup_range (n := 7)).filter (fun i => a.testBit i)
  have hsub1 : ∀ i ∈ (List.range 7).filter (fun i => a.testBit i), i ∈ ((List.range 7).filter (fun i => b.testBit i)).erase i0 := fun i hi => by
    have ⟨hri, hbi⟩ := List.mem_filter.mp hi
    exact (List.mem_erase_of_ne (fun (e : i = i0) => by rw [e, hBf] at hbi; cases hbi)).mpr
      (List.mem_filter.mpr ⟨hri, hbit i (List.mem_range.mp hri) hbi⟩)
  have hle := list_len_le_of_nodup_subset _ _ hnd1 hsub1
  have hi0m : i0 ∈ (List.range 7).filter (fun i => b.testBit i) := List.mem_filter.mpr ⟨List.mem_range.mpr hi0, hyt⟩
  have her := List.length_erase_of_mem hi0m
  have hpos := List.length_pos_of_mem hi0m; omega

private theorem popCount7_bounds {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 126) :
    1 ≤ popCount7 x ∧ popCount7 x ≤ 6 := by
  have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 6)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

theorem lambda7_cutB_le_157 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126)
    (hfb : isFishburnProp F)
    (B1 y : Nat) (hB1 : B1 ∈ F) (hy : y ∈ F) (hlt : isLt B1 y = true)
    (hcut : ∀ x ∈ F, (∃ z ∈ F, isLt x z = true) → isSub x B1 = true) :
    sumW7 F ≤ 157 := by
  have hB1_b := hsub B1 hB1
  have hy_b := hsub y hy
  have hpc_pos : 1 ≤ popCount7 B1 := by
    have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hc B1 (List.mem_range'.mpr ⟨B1 - 1, by omega, by omega⟩))
  have hpc_le5 : popCount7 B1 ≤ 5 := by
    have hpc_eq : ∀ z, popCount7 z = ((List.range 7).filter (fun i => z.testBit i)).length := fun z => by
      have hb : ∀ i k : Nat, k = 1 <<< i → (if (z &&& k != 0) = true then 1 else 0) = (if z.testBit i then 1 else 0) := by
        intro i k hk; subst hk
        have heq : (z &&& (1 <<< i) != 0) = z.testBit i := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, ne_eq]
          exact ⟨fun hn => by
              cases ht : z.testBit i
              · exfalso; apply hn; apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_and, Nat.zero_testBit, M2ExactRamsey.testBit_one_shiftLeft]
                by_cases hji : j = i; subst hji; simp [ht]; simp [hji]
              · rfl,
            fun ht hz => by have := congrArg (fun x => x.testBit i) hz; simp [Nat.testBit_and, ht] at this⟩
        rw [heq]
      simp only [popCount7, List.range_succ, List.range_zero, List.nil_append, List.filter_append,
        List.filter_cons, List.filter_nil, List.length_append, hb 0 1 rfl, hb 1 2 rfl, hb 2 4 rfl,
        hb 3 8 rfl, hb 4 16 rfl, hb 5 32 rfl, hb 6 64 rfl]
      cases z.testBit 0 <;> cases z.testBit 1 <;> cases z.testBit 2 <;> cases z.testBit 3 <;>
        cases z.testBit 4 <;> cases z.testBit 5 <;> cases z.testBit 6 <;> rfl
    have hlt_pc : popCount7 B1 < popCount7 y := by
      have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
      have hsb := (Bool.and_eq_true _ _ |>.mp hlt).2
      have hbit : ∀ i, i < 7 → B1.testBit i = true → y.testBit i = true := fun i _ hb => by
        have hand := (isSub_iff_and B1 y).mp hsb
        have := congrArg (fun z => z.testBit i) hand; rw [Nat.testBit_and, hb, Bool.true_and] at this; exact this
      have hdiff : ∃ i0 < 7, B1.testBit i0 = false ∧ y.testBit i0 = true := by
        cases h : (List.range 7).any (fun i => !B1.testBit i && y.testBit i)
        · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 7
          · cases hb : B1.testBit k
            · have hf := List.any_eq_false.mp h k (List.mem_range.mpr hk)
              cases hyk : y.testBit k; rfl; simp [hb, hyk] at hf
            · rw [hbit k hk hb]
          · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
            rw [Nat.testBit_lt_two_pow (by omega : B1 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : y < 2 ^ k)]
        · obtain ⟨i, hi, hxt⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxt
          exact ⟨i, List.mem_range.mp hi, hxt.1, hxt.2⟩
      obtain ⟨i0, hi0, hBf, hyt⟩ := hdiff
      rw [hpc_eq B1, hpc_eq y]
      have hnd1 := (List.nodup_range (n := 7)).filter (fun i => B1.testBit i)
      have hsub1 : ∀ i ∈ (List.range 7).filter (fun i => B1.testBit i), i ∈ ((List.range 7).filter (fun i => y.testBit i)).erase i0 := fun i hi => by
        have ⟨hri, hbi⟩ := List.mem_filter.mp hi
        exact (List.mem_erase_of_ne (fun (e : i = i0) => by rw [e, hBf] at hbi; cases hbi)).mpr
          (List.mem_filter.mpr ⟨hri, hbit i (List.mem_range.mp hri) hbi⟩)
      have hle := list_len_le_of_nodup_subset _ _ hnd1 hsub1
      have hi0m : i0 ∈ (List.range 7).filter (fun i => y.testBit i) := List.mem_filter.mpr ⟨List.mem_range.mpr hi0, hyt⟩
      have her := List.length_erase_of_mem hi0m
      have hpos := List.length_pos_of_mem hi0m; omega
    have hle6 : popCount7 y ≤ 6 := by
      have hall : (List.range' 1 126).all (fun t => decide (popCount7 t ≤ 6)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩))
    omega
  by_cases h5 : popCount7 B1 = 5
  · exact cutB_b5_le_157 F hnd hsub hfb B1 y hB1 h5 hy hlt hcut
  · let p := canonPerm7 B1 y
    have ⟨hp, hpB, _⟩ := canonPerm7_isPerm7_and_maps B1 y hB1_b hy_b hlt
    have hnd' := map_nodup_of_inj hnd (fun u hu v hv he =>
      permMask7_inj p hp u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega) he)
    have hsub' : ∀ x ∈ F.map (permMask7 p), 1 ≤ x ∧ x ≤ 126 := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact permMask7_mem_b7 p hp (hsub u hu).1 (hsub u hu).2
    have hfb' := isFishburnProp_perm7 p hp F (fun u hu => by have := (hsub u hu).2; omega) hfb
    have hnm' : ∀ x ∈ F.map (permMask7 p), (∃ z ∈ F.map (permMask7 p), isLt x z = true) →
        isSub x ((1 <<< popCount7 B1) - 1) = true := fun x hx ⟨z, hz, hxz⟩ => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      rw [permMask7_isLt p hp u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega)] at hxz
      have hsu := hcut u hu ⟨v, hv, hxz⟩
      rw [← hpB, permMask7_isSub p hp u B1 (by have := (hsub u hu).2; omega) (by omega)]
      exact hsu
    have hres := cutB_b1234_le_157 (popCount7 B1) ⟨hpc_pos, by omega⟩ (F.map (permMask7 p)) hnd' hsub' hfb' hnm'
    rwa [sumW7_map_permMask7 p hp F] at hres

-- ============================================================
-- 3. Minimal nonempty strict upset U_1 and dual D_1 in Fishburn F
-- ============================================================

private theorem exists_min_upset_aux (F : List Nat) (hfb : isFishburnProp F) :
    ∀ (cand : List Nat),
      (∀ x ∈ cand, x ∈ F ∧ ∃ y ∈ F, isLt x y = true) →
      cand ≠ [] →
      ∃ x1 ∈ cand, ∀ c ∈ cand, ∀ y ∈ F, isLt x1 y = true → isLt c y = true
  | [], _, hne => absurd rfl hne
  | [x], _, _ => ⟨x, List.mem_cons_self, fun c hc _ _ hy => by
      simp only [List.mem_singleton] at hc; subst hc; exact hy⟩
  | x :: rest, hcand, _ => by
    cases rest with
    | nil => exact ⟨x, List.mem_cons_self, fun c hc _ _ hy => by
        simp only [List.mem_singleton] at hc; subst hc; exact hy⟩
    | cons x' rest' =>
      have hsub : ∀ z ∈ x' :: rest', z ∈ F ∧ ∃ y ∈ F, isLt z y = true :=
        fun z hz => hcand z (List.mem_cons_of_mem x hz)
      obtain ⟨x1, hx1_mem, hx1_min⟩ := exists_min_upset_aux F hfb (x' :: rest') hsub (List.cons_ne_nil _ _)
      have hx_in : x ∈ F := (hcand x List.mem_cons_self).1
      have hx1_in : x1 ∈ F := (hsub x1 hx1_mem).1
      rcases hfb x hx_in x1 hx1_in with hx_le | hx1_le
      · refine ⟨x, List.mem_cons_self, fun c hc y hyF hxy => ?_⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hxy
        · exact hx1_min c (List.mem_cons.mpr hc') y hyF (hx_le y hyF hxy)
      · refine ⟨x1, List.mem_cons_of_mem x hx1_mem, fun c hc y hyF hx1y => ?_⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hx1_le y hyF hx1y
        · exact hx1_min c (List.mem_cons.mpr hc') y hyF hx1y

private theorem exists_min_nonempty_upset (F : List Nat) (hfb : isFishburnProp F)
    (hnon : ∃ x ∈ F, ∃ y ∈ F, isLt x y = true) :
    ∃ x1 ∈ F, (∃ y ∈ F, isLt x1 y = true) ∧
      ∀ c ∈ F, (∃ z ∈ F, isLt c z = true) → ∀ y ∈ F, isLt x1 y = true → isLt c y = true := by
  let nonMax := F.filter (fun x => F.any (fun y => isLt x y))
  have hcand : ∀ x ∈ nonMax, x ∈ F ∧ ∃ y ∈ F, isLt x y = true := fun x hx => by
    simp only [nonMax, List.mem_filter, List.any_eq_true] at hx
    exact hx
  have hne : nonMax ≠ [] := fun he => by
    obtain ⟨x, hxF, y, hyF, hxy⟩ := hnon
    have hxNM : x ∈ nonMax := by
      simp only [nonMax, List.mem_filter, List.any_eq_true]; exact ⟨hxF, y, hyF, hxy⟩
    rw [he] at hxNM; cases hxNM
  obtain ⟨x1, hx1NM, hx1min⟩ := exists_min_upset_aux F hfb nonMax hcand hne
  have hx1 := hcand x1 hx1NM
  refine ⟨x1, hx1.1, hx1.2, fun c hcF hcU y hyF hx1y => ?_⟩
  have hcNM : c ∈ nonMax := by simp only [nonMax, List.mem_filter, List.any_eq_true]; exact ⟨hcF, hcU⟩
  exact hx1min c hcNM y hyF hx1y

-- Fold AND over a nonempty list (intersection B1 = ⋂ U_1)
private def andAll : List Nat → Nat
  | [] => 127
  | [x] => x
  | x :: xs => x &&& andAll xs

private theorem andAll_isSub_mem (xs : List Nat) {y : Nat} (hy : y ∈ xs) :
    isSub (andAll xs) y = true := by
  induction xs with
  | nil => cases hy
  | cons x rest ih =>
    cases rest with
    | nil => simp at hy; subst hy; simp [andAll, isSub_refl]
    | cons x' rest' =>
      rw [isSub_iff_and]
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp only [andAll]
        rw [Nat.and_comm y (andAll (x' :: rest')), Nat.and_assoc, Nat.and_self]
      · have h := (isSub_iff_and (andAll (x' :: rest')) y).mp (ih hy')
        simp only [andAll]
        rw [Nat.and_assoc, h]

private theorem isSub_andAll (xs : List Nat) (a : Nat) (h : ∀ y ∈ xs, isSub a y = true)
    (hne : xs ≠ []) : isSub a (andAll xs) = true := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => exact h x List.mem_cons_self
    | cons x' rest' =>
      rw [isSub_iff_and]; simp only [andAll]
      have hx := (isSub_iff_and a x).mp (h x List.mem_cons_self)
      have hr := (isSub_iff_and a (andAll (x' :: rest'))).mp
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) (List.cons_ne_nil _ _))
      rw [← Nat.and_assoc, hx, hr]

-- Fold OR over a nonempty list (union A1 = ⋃ D_1)
private def orAll : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| orAll xs

private theorem mem_isSub_orAll (xs : List Nat) {x : Nat} (hx : x ∈ xs) :
    isSub x (orAll xs) = true := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rw [isSub_iff_and]; simp only [orAll]
    rcases List.mem_cons.mp hx with rfl | hx'
    · apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_or]
      cases x.testBit k <;> simp
    · have h := (isSub_iff_and x (orAll rest)).mp (ih hx')
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun z => z.testBit k) h
      rw [Nat.testBit_and] at hk
      rw [Nat.testBit_and, Nat.testBit_or]
      cases hx1 : x.testBit k <;> cases ha : a.testBit k <;> cases hr : (orAll rest).testBit k <;> simp_all

private theorem orAll_isSub (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, isSub x b = true) :
    isSub (orAll xs) b = true := by
  induction xs with
  | nil => change (0 &&& b == 0) = true; rw [Nat.zero_and]; rfl
  | cons x rest ih =>
    rw [isSub_iff_and]; simp only [orAll]
    have hx := (isSub_iff_and x b).mp (h x List.mem_cons_self)
    have hr := (isSub_iff_and (orAll rest) b).mp (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply Nat.eq_of_testBit_eq; intro k
    have h1 := congrArg (fun z => z.testBit k) hx
    have h2 := congrArg (fun z => z.testBit k) hr
    rw [Nat.testBit_and] at h1 h2 ⊢; rw [Nat.testBit_or]
    cases hx' : x.testBit k <;> cases hr' : (orAll rest).testBit k <;> cases hb' : b.testBit k <;> simp_all

-- Helper: isolated element outside [A1, B1]
private theorem isolated_outside (F : List Nat) (A1 B1 : Nat)
    (hnm : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true)
    (hnl : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true)
    {z : Nat} (hz : z ∈ F) (hnb : isSub z B1 = false) (hna : isSub A1 z = false) :
    ∀ w ∈ F, w ≠ z → isComp z w = false := fun w hw hne => by
  cases hc : isComp z w
  · rfl
  · exfalso; simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with hzw | hwz
    · have hlt := hnm z hz ⟨w, hw, by simp [isLt, hne.symm, hzw]⟩
      simp [isLt, hnb] at hlt
    · have hlt := hnl z hz ⟨w, hw, by simp [isLt, hne, hwz]⟩
      simp [isLt, hna] at hlt

-- ============================================================
-- 4. Master theorem: lambda_7(M_2) <= 157/105 (unconditional!)
-- ============================================================

-- (1, 5) with 1 in N and every top element strictly above 31.
private theorem ab_1_5_B1_not_in_F_le_157 (N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup)
    (hA1N : 1 ∈ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 31 = true)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 31 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isLt 31 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacN : isAntichainProp N) (_hacT : isAntichainProp T) (hfbM : isFishburnProp M)
    (hNI_ac : isAntichainProp (N ++ I)) (hTI_ac : isAntichainProp (T ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) (hdisjTI : ∀ y ∈ T, ∀ z ∈ I, y ≠ z)
    (hT_ne : T ≠ []) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hT_sub : ∀ y ∈ T, y ∈ ([63, 95] : List Nat) := fun y hy => by
    have ⟨h1, h2, hlt⟩ := hbT y hy
    have hall : (List.range' 1 126).all (fun t => !isLt 31 t || ([63, 95] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
    exact hr.resolve_left (by rw [hlt]; decide)
  have hT30 : sumW7 T ≤ 30 := Nat.le_trans (sumW7_sublist_le T [63, 95] hndT hT_sub) (by decide)
  -- N subset [1..30] with 1 in N: wait, N is in [1..30] avoiding 1 => N = [1] u Nrest in {2,4,8,16}
  -- Better: if T = [63] or [95], sumW7 T <= 15; if T = [63, 95], I has bits 5,6 ON & bit 0 OFF (sumW7 I <= 30)!
  by_cases hT_both : 63 ∈ T ∧ 95 ∈ T
  · -- I avoids bit 0 (from 1 in N) and avoids being sub of 63 (bit 6 = 1) and 95 (bit 5 = 1)!
    have hI_sub : ∀ z ∈ I, z ∈ ((List.range' 1 126).filter (fun t => !t.testBit 0 && t.testBit 5 && t.testBit 6)) := fun z hz => by
      have ⟨h1, h2⟩ := hbI z hz
      have hb0 : z.testBit 0 = false := by
        have hne : z ≠ 1 := fun e => hdisjNI 1 hA1N z hz e.symm
        have hnc := hNI_ac 1 (List.mem_append_left _ hA1N) z (List.mem_append_right _ hz) (Ne.symm hne)
        have hns := (Bool.or_eq_false_iff.mp hnc).1
        cases ht : z.testBit 0; rfl
        exfalso; have hs : isSub 1 z = true := by
          simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; cases k
          · rw [Nat.testBit_and, ht]; rfl
          · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
        rw [hs] at hns; cases hns
      have hb6 : z.testBit 6 = true := by
        cases ht : z.testBit 6
        · exfalso
          have hlt64 : z < 64 := by
            if hge : 64 ≤ z then
              exfalso; have : z.testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
              rw [this] at ht; cases ht
            else omega
          have hsub63 : isSub z 63 = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and]
            by_cases hk : k < 6
            · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
              have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
              rw [h63b]; simp
            · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k); omega)]; simp
          have hne : z ≠ 63 := fun e => hdisjTI 63 hT_both.1 z hz e.symm
          have hnc := hTI_ac z (List.mem_append_right _ hz) 63 (List.mem_append_left _ hT_both.1) hne
          simp [isComp, hsub63] at hnc
        · rfl
      have hb5 : z.testBit 5 = true := by
        cases ht : z.testBit 5
        · exfalso
          have hsub95 : isSub z 95 = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and]
            by_cases hk5 : k = 5; subst hk5; rw [ht]; simp
            by_cases hk7 : k < 7
            · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=6 := by omega
              have h95b : (95 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
              rw [h95b]; simp
            · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]; simp
          have hne : z ≠ 95 := fun e => hdisjTI 95 hT_both.2 z hz e.symm
          have hnc := hTI_ac z (List.mem_append_right _ hz) 95 (List.mem_append_left _ hT_both.2) hne
          simp [isComp, hsub95] at hnc
        · rfl
      exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩, by simp [hb0, hb5, hb6]⟩
    have hI30 : sumW7 I ≤ 30 := by
      -- Map z |-> z >>> 1 (bits 0..5, with bits 4,5 ON => 4 free bits in B_4!)
      let I' := I.map (fun z => (z &&& 31) >>> 1)
      have hI_b0 : ∀ z ∈ I, z.testBit 0 = false := fun z hz => by
        have h := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).1
        have := (Bool.and_eq_true _ _ |>.mp h).1; simpa using this
      have hI_b5 : ∀ z ∈ I, z.testBit 5 = true := fun z hz => by
        have h := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).1
        exact (Bool.and_eq_true _ _ |>.mp h).2
      have hI_b6 : ∀ z ∈ I, z.testBit 6 = true := fun z hz =>
        (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).2
      have hI_ac4 : isAntichainProp I' := fun a ha b hb hab => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        have hsub_eq : ∀ s t, s < 128 → t < 128 → s.testBit 0 = false → t.testBit 0 = false →
            s.testBit 5 = true → t.testBit 5 = true → s.testBit 6 = true → t.testBit 6 = true →
            isSub ((s &&& 31) >>> 1) ((t &&& 31) >>> 1) = isSub s t := fun s t hs ht hs0 ht0 hs5 ht5 hs6 ht6 => by
          apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
          · intro he; apply Nat.eq_of_testBit_eq; intro k
            by_cases hk0 : k = 0; subst hk0; rw [Nat.testBit_and, hs0]; simp
            by_cases hk5 : k = 5; subst hk5; rw [Nat.testBit_and, hs5, ht5]; simp
            by_cases hk6 : k = 6; subst hk6; rw [Nat.testBit_and, hs6, ht6]; simp
            by_cases hklt : k < 5
            · have := congrArg (fun w => w.testBit (k - 1)) he
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                  show 1 + (k - 1) = k from by omega] at this
              have h31t : (31 : Nat).testBit k = true := by
                have hk4 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                rcases hk4 with rfl|rfl|rfl|rfl <;> rfl
              rw [Nat.testBit_and]; simpa [h31t] using this
            · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega : s < 2 ^ k)]; simp
          · intro he; apply Nat.eq_of_testBit_eq; intro k
            have := congrArg (fun w => w.testBit (1 + k)) he
            rw [Nat.testBit_and] at this
            rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
            cases (31 : Nat).testBit (1 + k) <;> simp_all
        have hne_uv : u ≠ v := fun e => hab (e ▸ rfl)
        have hnc := hTI_ac u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) hne_uv
        simp only [isComp,
          hsub_eq u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega)
            (hI_b0 u hu) (hI_b0 v hv) (hI_b5 u hu) (hI_b5 v hv) (hI_b6 u hu) (hI_b6 v hv),
          hsub_eq v u (by have := (hbI v hv).2; omega) (by have := (hbI u hu).2; omega)
            (hI_b0 v hv) (hI_b0 u hu) (hI_b5 v hv) (hI_b5 u hu) (hI_b6 v hv) (hI_b6 u hu)]
        exact hnc
      have hI_nd' : I'.Nodup := map_nodup_of_inj hndI (fun u hu v hv he => by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk0 : k = 0; subst hk0; rw [hI_b0 u hu, hI_b0 v hv]
        by_cases hk5 : k = 5; subst hk5; rw [hI_b5 u hu, hI_b5 v hv]
        by_cases hk6 : k = 6; subst hk6; rw [hI_b6 u hu, hI_b6 v hv]
        by_cases hklt : k < 5
        · have := congrArg (fun t => t.testBit (k - 1)) he
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
              show 1 + (k - 1) = k from by omega] at this
          have h31t : (31 : Nat).testBit k = true := by
            have hk4 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
            rcases hk4 with rfl|rfl|rfl|rfl <;> rfl
          simpa [h31t] using this
        · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
          rw [Nat.testBit_lt_two_pow (by have := (hbI u hu).2; omega),
              Nat.testBit_lt_two_pow (by have := (hbI v hv).2; omega)])
      have hI_bnd : ∀ x ∈ I', x < (1 <<< 4) := fun x hx => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
        have := Nat.and_le_right (n := z) (m := 31)
        rw [Nat.shiftRight_eq_div_pow]; omega
      have hI_ac_m2 : M2ExactRamsey.isAntichain I' := fun a ha b hb hne => by
        have hcomp := hI_ac4 a ha b hb hne
        cases h : M2ExactRamsey.isSub a b
        · rfl
        · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
          simp [isComp, h1] at hcomp
      have hlym := M2ExactRamsey.lym_ineq 4 I' hI_nd' hI_bnd hI_ac_m2
      have hstep : ∀ k ≤ 4, 24 * wk7 (k + 2) ≤ 30 * (M2ExactRamsey.fact k * M2ExactRamsey.fact (4 - k)) := by
        have hc : (List.range 5).all (fun k => decide (24 * wk7 (k + 2) ≤ 30 * (M2ExactRamsey.fact k * M2ExactRamsey.fact (4 - k)))) = true := by decide
        intro k hk; exact decide_eq_true_eq.mp (List.all_eq_true.mp hc k (List.mem_range.mpr (by omega)))
      have hpc_I : ∀ z ∈ I, M2ExactRamsey.popCount 4 ((z &&& 31) >>> 1) + 2 = popCount7 z := fun z hz => by
        have hc : (List.range' 1 126).all (fun t =>
          t.testBit 0 || !t.testBit 5 || !t.testBit 6 || (M2ExactRamsey.popCount 4 ((t &&& 31) >>> 1) + 2 == popCount7 t)) = true := by decide
        have ⟨h1, h2⟩ := hbI z hz
        have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
        rcases hr with ((h | h) | h) | h
        · rw [hI_b0 z hz] at h; cases h
        · rw [hI_b5 z hz] at h; cases h
        · rw [hI_b6 z hz] at h; cases h
        · exact h
      have hmul : 24 * sumW7 I ≤ 30 * (I'.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 4 x) *
          M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 x))).sum := by
        have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
            24 * sumW7 xs ≤ 30 * ((xs.map (fun z => (z &&& 31) >>> 1)).map
              (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount 4 x) * M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 x))).sum := by
          intro xs; induction xs with
          | nil => intro _; simp [sumW7]
          | cons z rs ih =>
            intro hs; have hz := hs z List.mem_cons_self
            have hpc_le : M2ExactRamsey.popCount 4 ((z &&& 31) >>> 1) ≤ 4 := by
              have hlt : (z &&& 31) >>> 1 < 16 := hI_bnd _ (List.mem_map_of_mem hz)
              have hchk : (List.range 16).all (fun t => decide (M2ExactRamsey.popCount 4 t ≤ 4)) = true := by decide
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk _ (List.mem_range.mpr hlt))
            have hst := hstep _ hpc_le
            have hwz : w7 z = wk7 (M2ExactRamsey.popCount 4 ((z &&& 31) >>> 1) + 2) := by
              rw [hpc_I z hz]; rfl
            have hr := ih (fun y hy => hs y (List.mem_cons_of_mem z hy))
            simp only [sumW7, List.map_cons, List.sum_cons, hwz, Nat.mul_add]
            exact Nat.add_le_add hst hr
        exact haux I (fun z hz => hz)
      have hf4 : M2ExactRamsey.fact 4 = 24 := by decide
      rw [hf4] at hlym; omega
    have hM47 : sumW7 M ≤ 47 := by
      let pool : List Nat := [3,5,7,9,11,13,15,17,19,21,23,25,27,29]
      have hM_pool : ∀ m ∈ M, m ∈ pool := fun m hm => by
        have ⟨h1, _, hlt1, hlt31⟩ := hbM m hm
        have hc : (List.range' 1 30).all (fun t => !(isLt 1 t && isLt t 31) || pool.contains t) = true := by decide
        have hmu : m ≤ 30 := by
          have := (isSub_iff_and m 31).mp (Bool.and_eq_true _ _ |>.mp hlt31).2
          have := Nat.and_le_right (n := m) (m := 31)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt31).1; omega
        have hr := List.all_eq_true.mp hc m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
        exact hr.resolve_left (by simp [hlt1, hlt31])
      -- {3, 5, 11, 13} induces 2C_2 (3 < 11, 5 < 13), so at least one (weight >= 3) is absent from pool (50)!
      have hmiss : 3 ∉ M ∨ 5 ∉ M ∨ 11 ∉ M ∨ 13 ∉ M := by
        by_cases h3 : 3 ∈ M
        · by_cases h5 : 5 ∈ M
          · by_cases h11 : 11 ∈ M
            · by_cases h13 : 13 ∈ M
              · exfalso
                have hno := isFishburnProp_no_induced2C2 M hfbM 3 h3 11 h11 5 h5 13 h13
                exact absurd hno (by decide)
              · exact Or.inr (Or.inr (Or.inr h13))
            · exact Or.inr (Or.inr (Or.inl h11))
          · exact Or.inr (Or.inl h5)
        · exact Or.inl h3
      rcases hmiss with hm | hm | hm | hm
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 3) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 3) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 5) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 5) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 11) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 11) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 13) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 13) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
    have hNI_80 : sumW7 N + sumW7 I ≤ 80 := by
      -- Split N into {1}, singletons S (s in 0..4), and Nrest (size >= 2 in remaining d = 4 - s bits of {1..4})
      let Nno1 := N.filter (fun x => x != 1)
      let S := Nno1.filter (fun x => popCount7 x == 1)
      let Nrest := Nno1.filter (fun x => popCount7 x != 1)
      have hN_sp : sumW7 N = 15 + 15 * S.length + sumW7 Nrest := by
        have h1 := sumW7_erase_of_mem N 1 hA1N
        have heq : N.erase 1 = Nno1 := by
          have haux : ∀ xs : List Nat, xs.Nodup → xs.erase 1 = xs.filter (fun x => x != 1) := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x rs ih =>
              intro hxn; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
              by_cases hx1 : x = 1
              · subst hx1
                have : ∀ zs : List Nat, 1 ∉ zs → zs.filter (fun t => t != 1) = zs := by
                  intro zs; induction zs with
                  | nil => intro _; rfl
                  | cons z zs ihz =>
                    intro hn; have hne : z ≠ 1 := fun e => hn (e ▸ List.mem_cons_self)
                    simp [bne_iff_ne.mpr hne, ihz (fun hm => hn (List.mem_cons_of_mem z hm))]
                simp [List.erase_cons_head, this rs hnot]
              · simp [bne_iff_ne.mpr hx1, ih hrn, beq_false_of_ne hx1]
          exact haux N hndN
        rw [heq] at h1
        have h2 := sumW7_filter_split Nno1 (fun x => popCount7 x == 1)
        have hfr : Nno1.filter (fun x => !(popCount7 x == 1)) = Nrest := by
          apply List.filter_congr; intro x _; simp [bne]
        rw [hfr] at h2
        have hSw : sumW7 S = 15 * S.length := by
          have haux : ∀ xs : List Nat, (∀ x ∈ xs, popCount7 x = 1) → sumW7 xs = 15 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons x rs ih =>
              intro hx; have hpc := hx x List.mem_cons_self
              simp only [sumW7, w7, hpc, ih (fun w hw => hx w (List.mem_cons_of_mem x hw)),
                List.length_cons, Nat.mul_add, Nat.mul_one]; omega
          exact haux S (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
        have hw1 : w7 1 = 15 := by decide
        change sumW7 S + sumW7 Nrest = sumW7 Nno1 at h2
        omega
      let Sbits := [1,2,3,4].filter (fun k => S.contains (1 <<< k))
      have hSb_nd : Sbits.Nodup := (by decide : ([1,2,3,4] : List Nat).Nodup).filter _
      have hSb_lt : ∀ k ∈ Sbits, 1 ≤ k ∧ k ≤ 4 := fun k hk => by
        have hm := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      have hS_sub : ∀ x ∈ S, ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ x = 1 <<< k := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
        have hpc : popCount7 x = 1 := eq_of_beq hx'.2
        have hne1 : x ≠ 1 := bne_iff_ne.mp hx''.2
        have hlt31 : x < 31 := by
          have hlt := (hbN x hx''.1).2.2
          have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hlt).2
          have := Nat.and_le_right (n := x) (m := 31)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1; omega
        have hall : (List.range' 1 30).all (fun t =>
          !(popCount7 t == 1) || t == 1 || ([1,2,3,4] : List Nat).any (fun k => t == 1 <<< k)) = true := by decide
        have hx1 : 1 ≤ x := (hbN x hx''.1).1
        have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true, beq_iff_eq] at hr
        rcases hr with (h | h) | ⟨k, hk, he⟩
        · exact absurd hpc h
        · exact absurd h hne1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          exact ⟨k, by omega, by omega, he⟩
      have hSb_len : Sbits.length = S.length := by
        have hnd_m : (Sbits.map (1 <<< ·)).Nodup := map_nodup_of_inj hSb_nd (fun a ha b hb he => by
          have ha' := hSb_lt a ha; have hb' := hSb_lt b hb
          have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
          have hb4 : b=1∨b=2∨b=3∨b=4 := by omega
          rcases ha4 with rfl|rfl|rfl|rfl <;> rcases hb4 with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; revert he; decide))
        have hl1 := list_len_le_of_nodup_subset (Sbits.map (1 <<< ·)) S hnd_m (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
        have hl2 := list_len_le_of_nodup_subset S (Sbits.map (1 <<< ·)) ((hndN.filter _).filter _) (fun x hx => by
          obtain ⟨k, hk1, hk2, rfl⟩ := hS_sub x hx
          exact List.mem_map_of_mem (f := (1 <<< ·)) (List.mem_filter.mpr ⟨by
            have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
            rcases hk4 with rfl|rfl|rfl|rfl <;> (first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
            List.contains_iff_mem.mpr hx⟩))
        rw [List.length_map] at hl1 hl2; omega
      have hS_le4 : S.length ≤ 4 := by
        have := list_len_le_of_nodup_subset Sbits [1,2,3,4] hSb_nd (fun k hk => (List.mem_filter.mp hk).1)
        simp at this; omega
      let d := 4 - S.length
      -- Cap Nrest <= lymCap d 0 2 d and I <= lymCap d 2 0 d (bits 0, 5, 6 and Sbits fixed!)
      have hI_b0 : ∀ z ∈ I, z.testBit 0 = false := fun z hz => by
        have h := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).1
        have := (Bool.and_eq_true _ _ |>.mp h).1; simpa using this
      have hI_b5 : ∀ z ∈ I, z.testBit 5 = true := fun z hz => by
        have h := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).1
        exact (Bool.and_eq_true _ _ |>.mp h).2
      have hI_b6 : ∀ z ∈ I, z.testBit 6 = true := fun z hz =>
        (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (hI_sub z hz)).2).2
      let remBits := [1,2,3,4].filter (fun k => !Sbits.contains k)
      let ord := remBits ++ Sbits
      have hord_len : ord.length = 4 := by
        have hf := list_len_filter_add [1,2,3,4] (fun k => Sbits.contains k)
        have h1 : ([1,2,3,4].filter (fun k => Sbits.contains k)).length = Sbits.length := by
          have ha : ∀ k ∈ [1,2,3,4].filter (fun k => Sbits.contains k), k ∈ Sbits := fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2
          have hb : ∀ k ∈ Sbits, k ∈ [1,2,3,4].filter (fun k => Sbits.contains k) := fun k hk => List.mem_filter.mpr ⟨(List.mem_filter.mp hk).1, List.contains_iff_mem.mpr hk⟩
          have l1 := list_len_le_of_nodup_subset _ _ ((by decide : ([1,2,3,4] : List Nat).Nodup).filter _) ha
          have l2 := list_len_le_of_nodup_subset _ _ hSb_nd hb; omega
        simp only [ord, List.length_append, remBits, List.length_cons, List.length_nil] at hf ⊢; omega
      have hmem_all : ∀ k, 1 ≤ k ∧ k ≤ 4 → k ∈ ord := fun k hk => by
        by_cases hks : k ∈ Sbits
        · exact List.mem_append_right _ hks
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨by
            have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
            rcases hk4 with rfl|rfl|rfl|rfl <;> (first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), by simp [hks]⟩)
      have hidx_g : ∀ (xs : List Nat) (x : Nat) (hx : x ∈ xs), xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
        intro xs x hx; induction xs with
        | nil => cases hx
        | cons z zs ih =>
          by_cases hzx : z = x; subst hzx; simp [List.idxOf_cons_self]
          simp only [List.idxOf_cons, beq_false_of_ne hzx]; exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hzx))
      have hidx_app : ∀ (xs ys : List Nat) (a : Nat), a ∈ xs → (xs ++ ys).idxOf a = xs.idxOf a := by
        intro xs ys a ha; induction xs with
        | nil => cases ha
        | cons z zs ih =>
          by_cases hza : z = a; subst hza; simp [List.idxOf_cons_self]
          simp [List.idxOf_cons, beq_false_of_ne hza, ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hza))]
      let f : Nat → Nat := fun k => if 1 ≤ k ∧ k ≤ 4 then ord.idxOf k + 1 else k
      have hf_perm : isPerm7 f := ⟨fun k hk => by
          by_cases h14 : 1 ≤ k ∧ k ≤ 4
          · simp only [f, h14, and_self, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h14); omega
          · simp only [f, h14, ↓reduceIte]; exact hk,
        fun a b ha hb he => by
          by_cases h14a : 1 ≤ a ∧ a ≤ 4 <;> by_cases h14b : 1 ≤ b ∧ b ≤ 4
          · simp only [f, h14a, h14b, and_self, ↓reduceIte] at he
            have h1 := hidx_g ord a (hmem_all a h14a); have h2 := hidx_g ord b (hmem_all b h14b)
            rw [← h1, ← h2]; congr 1; omega
          · simp only [f, h14a, h14b, and_self, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all a h14a); omega
          · simp only [f, h14a, h14b, and_self, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all b h14b); omega
          · simp only [f, h14a, h14b, ↓reduceIte] at he; exact he⟩
      have hf0 : f 0 = 0 := by simp [f]
      have hf5 : f 5 = 5 := by simp [f]
      have hf6 : f 6 = 6 := by simp [f]
      have hNr_bd : sumW7 Nrest ≤ lymCap d 0 2 d := by
        have hNr_b0 : ∀ x ∈ Nrest, (permMask7 f x).testBit 0 = false := fun x hx => by
          have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
          rw [permMask7_testBit_of_eq f hf_perm x 0 0 (by omega) hf0]
          have hnc := hacN 1 hA1N x hx''.1 (Ne.symm (bne_iff_ne.mp hx''.2))
          have hns := (Bool.or_eq_false_iff.mp hnc).1
          cases ht : x.testBit 0; rfl
          exfalso; have hs : isSub 1 x = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; cases k
            · rw [Nat.testBit_and, ht]; rfl
            · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
          rw [hs] at hns; cases hns
        have hNr_hi : ∀ x ∈ Nrest, ∀ j, d + 1 ≤ j → j < 7 → (permMask7 f x).testBit j = false := fun x hx j hlo hj7 => by
          have hx' := List.mem_filter.mp hx; have hx'' := List.mem_filter.mp hx'.1
          obtain ⟨c, hc, hfc⟩ := isPerm7_surj' f hf_perm j hj7
          rw [permMask7_testBit_of_eq f hf_perm x c j hc hfc]
          by_cases hc56 : c = 5 ∨ c = 6
          · have hlt := (hbN x hx''.1).2.2
            have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hlt).2
            have := Nat.and_le_right (n := x) (m := 31)
            have hpow : x < 2 ^ c := by
              rcases hc56 with rfl | rfl
              · omega
              · omega
            exact Nat.testBit_lt_two_pow hpow
          · have hc14 : 1 ≤ c ∧ c ≤ 4 := by
              by_cases hc0 : c = 0; subst hc0; rw [hf0] at hfc; omega; omega
            have hc_in : c ∈ Sbits := by
              by_cases hcm : c ∈ Sbits; exact hcm
              exfalso
              have hrem : c ∈ remBits := List.mem_filter.mpr ⟨by
                have hk4 : c=1∨c=2∨c=3∨c=4 := by omega
                rcases hk4 with rfl|rfl|rfl|rfl <;> (first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), by simp [hcm]⟩
              have h2 := List.idxOf_lt_length_of_mem hrem
              have h1 := hidx_app remBits Sbits c hrem
              have hrem_len : remBits.length = d := by simp only [ord, List.length_append] at hord_len; omega
              simp only [f, hc14, and_self, ↓reduceIte] at hfc
              change ord.idxOf c + 1 = j at hfc
              rw [h1] at hfc; omega
            have hmemN : (1 <<< c) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hc_in).2)).1).1
            have hne_xc : x ≠ 1 <<< c := fun e => by
              have hpc : popCount7 x ≠ 1 := by simpa [bne] using hx'.2
              rw [e] at hpc
              have : c=1∨c=2∨c=3∨c=4 := by omega
              rcases this with rfl|rfl|rfl|rfl <;> revert hpc <;> decide
            have hnc := hacN (1 <<< c) hmemN x hx''.1 (Ne.symm hne_xc)
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            cases ht : x.testBit c; rfl
            exfalso; have hs : isSub (1 <<< c) x = true := by
              simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases hkc : k = c; subst hkc; simp [ht]; simp [hkc]
            rw [hs] at hns; cases hns
        let Nr' := Nrest.map (fun x => permMask7 f x >>> 1)
        have hNr_lt : ∀ x ∈ Nrest, permMask7 f x >>> 1 < (1 <<< d) := fun x hx => by
          have hbit_ex : ∀ n, n ≠ 0 → ∃ k, n.testBit k = true := by
            intro n
            have haux : ∀ fl n, n ≤ fl → n ≠ 0 → ∃ k, n.testBit k = true := by
              intro fl; induction fl with
              | zero => intro n hn h0; omega
              | succ fl ih =>
                intro n hn h0; cases hm : n % 2
                · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega); exact ⟨k + 1, by rwa [Nat.testBit_succ]⟩
                · exact ⟨0, by rw [Nat.testBit_zero]; exact decide_eq_true (by omega)⟩
            exact fun hn => haux n n (Nat.le_refl _) hn
          apply Nat.lt_of_not_le; intro hge
          have hne0 : (permMask7 f x >>> 1) >>> d ≠ 0 := by
            rw [Nat.shiftRight_eq_div_pow]; intro hz; have := Nat.div_eq_zero_iff.mp hz
            have hpos := Nat.two_pow_pos d; rw [Nat.shiftLeft_eq, Nat.one_mul] at hge; omega
          obtain ⟨k, hk⟩ := hbit_ex _ hne0
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hk
          by_cases hk7 : 1 + (d + k) < 7
          · rw [hNr_hi x hx (1 + (d + k)) (by omega) hk7] at hk; cases hk
          · have hlt := permMask7_lt_128 f hf_perm x
            have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ 1 + (d + k))
            rw [Nat.testBit_lt_two_pow (by omega : permMask7 f x < 2 ^ (1 + (d + k)))] at hk; cases hk
        have hNr_pc : ∀ x ∈ Nrest, M2ExactRamsey.popCount d (permMask7 f x >>> 1) = popCount7 x := fun x hx => by
          have hlt := hNr_lt x hx
          have hchk : ∀ d0, d0 ≤ 4 → (List.range (1 <<< d0)).all (fun t =>
            M2ExactRamsey.popCount d0 t == popCount7 t) = true := by
            intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          have hp := beq_iff_eq.mp (List.all_eq_true.mp (hchk d (by omega)) _ (List.mem_range.mpr hlt))
          have hpc_sr : ∀ y, y < 128 → y.testBit 0 = false → popCount7 (y >>> 1) = popCount7 y := fun y hy hb => by
            have hall : (List.range 128).all (fun t => t.testBit 0 || (popCount7 (t >>> 1) == popCount7 t)) = true := by decide
            have hr := List.all_eq_true.mp hall y (List.mem_range.mpr hy)
            simp only [Bool.or_eq_true, beq_iff_eq] at hr
            exact hr.resolve_left (by rw [hb]; decide)
          rw [hp, hpc_sr _ (permMask7_lt_128 f hf_perm x) (hNr_b0 x hx), permMask7_popCount7 f hf_perm x]
        have hNr_nd : Nr'.Nodup := map_nodup_of_inj ((hndN.filter _).filter _) (fun u hu v hv he => by
          have h1 : permMask7 f u = permMask7 f v := by
            apply Nat.eq_of_testBit_eq; intro k; cases k
            · rw [hNr_b0 u hu, hNr_b0 v hv]
            · rename_i k'; have := congrArg (fun t => t.testBit k') he; simpa [Nat.testBit_shiftRight, Nat.add_comm] using this
          exact permMask7_inj f hf_perm u v (by have := (hbN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1).2.1; omega)
            (by have := (hbN v (List.mem_filter.mp (List.mem_filter.mp hv).1).1).2.1; omega) h1)
        have hNr_ac : isAntichainProp Nr' := fun a ha b hb hab => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          have hsub_eq : ∀ s t, s.testBit 0 = false → t.testBit 0 = false → isSub (s >>> 1) (t >>> 1) = isSub s t := fun s t hs ht => by
            apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
            · intro he; apply Nat.eq_of_testBit_eq; intro k; cases k
              · rw [Nat.testBit_and, hs]; simp
              · rename_i k'; have := congrArg (fun w => w.testBit k') he; simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm] using this
            · intro he; apply Nat.eq_of_testBit_eq; intro k
              have := congrArg (fun w => w.testBit (1 + k)) he; simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
          have hnc := hacN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v (List.mem_filter.mp (List.mem_filter.mp hv).1).1 (fun e => hab (e ▸ rfl))
          have hnp := permMask7_isComp f hf_perm u v (by have := (hbN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1).2.1; omega)
            (by have := (hbN v (List.mem_filter.mp (List.mem_filter.mp hv).1).1).2.1; omega)
          simp only [isComp, hsub_eq _ _ (hNr_b0 u hu) (hNr_b0 v hv), hsub_eq _ _ (hNr_b0 v hv) (hNr_b0 u hu)]
          rw [← hnp] at hnc; exact hnc
        have hbd := lym_subcube_exact d 0 2 d (by omega) Nr' hNr_nd (fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          refine ⟨hNr_lt u hu, ?_, ?_⟩
          · rw [hNr_pc u hu]
            have hu' := List.mem_filter.mp hu; have hu'' := List.mem_filter.mp hu'.1
            have hne1 : popCount7 u ≠ 1 := by simpa [bne] using hu'.2
            have hpos := (popCount7_bounds (hbN u hu''.1).1 (hbN u hu''.1).2.1).1; omega
          · have hchk : ∀ d0, d0 ≤ 4 → (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
              intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
            exact decide_eq_true_eq.mp (List.all_eq_true.mp (hchk d (by omega)) _ (List.mem_range.mpr (hNr_lt u hu)))) hNr_ac
        have hsum_eq : sumW7 Nrest = (Nr'.map (fun x => wk7 (0 + M2ExactRamsey.popCount d x))).sum := by
          have haux : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ Nrest) →
              sumW7 xs = ((xs.map (fun x => permMask7 f x >>> 1)).map (fun x => wk7 (0 + M2ExactRamsey.popCount d x))).sum := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons x rs ih =>
              intro hs; have hx := hs x List.mem_cons_self
              have hw_eq : w7 x = wk7 (0 + M2ExactRamsey.popCount d (permMask7 f x >>> 1)) := by
                rw [Nat.zero_add, hNr_pc x hx]; rfl
              simp only [List.map_cons, List.sum_cons, sumW7, hw_eq, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
          exact haux Nrest (fun x hx => hx)
        rw [hsum_eq]; exact hbd
      have hI_bd : sumW7 I ≤ lymCap d 2 0 d := by
        have hI_b0' : ∀ z ∈ I, (permMask7 f z).testBit 0 = false := fun z hz => by
          rw [permMask7_testBit_of_eq f hf_perm z 0 0 (by omega) hf0]; exact hI_b0 z hz
        have hI_b5' : ∀ z ∈ I, (permMask7 f z).testBit 5 = true := fun z hz => by
          rw [permMask7_testBit_of_eq f hf_perm z 5 5 (by omega) hf5]; exact hI_b5 z hz
        have hI_b6' : ∀ z ∈ I, (permMask7 f z).testBit 6 = true := fun z hz => by
          rw [permMask7_testBit_of_eq f hf_perm z 6 6 (by omega) hf6]; exact hI_b6 z hz
        have hI_hi : ∀ z ∈ I, ∀ j, d + 1 ≤ j → j < 5 → (permMask7 f z).testBit j = false := fun z hz j hlo hj5 => by
          obtain ⟨c, hc, hfc⟩ := isPerm7_surj' f hf_perm j (by omega)
          rw [permMask7_testBit_of_eq f hf_perm z c j hc hfc]
          have hne0 : c ≠ 0 := fun e => by subst e; rw [hf0] at hfc; omega
          have hne5 : c ≠ 5 := fun e => by subst e; rw [hf5] at hfc; omega
          have hne6 : c ≠ 6 := fun e => by subst e; rw [hf6] at hfc; omega
          have hc14 : 1 ≤ c ∧ c ≤ 4 := by omega
          have hc_in : c ∈ Sbits := by
            by_cases hcm : c ∈ Sbits; exact hcm
            exfalso
            have hrem : c ∈ remBits := List.mem_filter.mpr ⟨by
              have hk4 : c=1∨c=2∨c=3∨c=4 := by omega
              rcases hk4 with rfl|rfl|rfl|rfl <;> (first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), by simp [hcm]⟩
            have h2 := List.idxOf_lt_length_of_mem hrem
            have h1 := hidx_app remBits Sbits c hrem
            have hrem_len : remBits.length = d := by simp only [ord, List.length_append] at hord_len; omega
            simp only [f, hc14, and_self, ↓reduceIte] at hfc
            change ord.idxOf c + 1 = j at hfc
            rw [h1] at hfc; omega
          have hmemN : (1 <<< c) ∈ N := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hc_in).2)).1).1
          have hne_zc : z ≠ 1 <<< c := fun e => hdisjNI (1 <<< c) hmemN z hz e.symm
          have hnc := hNI_ac (1 <<< c) (List.mem_append_left _ hmemN) z (List.mem_append_right _ hz) (Ne.symm hne_zc)
          have hns := (Bool.or_eq_false_iff.mp hnc).1
          cases ht : z.testBit c; rfl
          exfalso; have hs : isSub (1 <<< c) z = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hkc : k = c; subst hkc; simp [ht]; simp [hkc]
          rw [hs] at hns; cases hns
        let If := I.map (fun z => (permMask7 f z &&& 31) >>> 1)
        have hIf_lt : ∀ z ∈ I, (permMask7 f z &&& 31) >>> 1 < (1 <<< d) := fun z hz => by
          have hbit_ex : ∀ n, n ≠ 0 → ∃ k, n.testBit k = true := by
            intro n
            have haux : ∀ fl n, n ≤ fl → n ≠ 0 → ∃ k, n.testBit k = true := by
              intro fl; induction fl with
              | zero => intro n hn h0; omega
              | succ fl ih =>
                intro n hn h0; cases hm : n % 2
                · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega); exact ⟨k + 1, by rwa [Nat.testBit_succ]⟩
                · exact ⟨0, by rw [Nat.testBit_zero]; exact decide_eq_true (by omega)⟩
            exact fun hn => haux n n (Nat.le_refl _) hn
          apply Nat.lt_of_not_le; intro hge
          have hne0 : ((permMask7 f z &&& 31) >>> 1) >>> d ≠ 0 := by
            rw [Nat.shiftRight_eq_div_pow]; intro hz'; have := Nat.div_eq_zero_iff.mp hz'
            have hpos := Nat.two_pow_pos d; rw [Nat.shiftLeft_eq, Nat.one_mul] at hge; omega
          obtain ⟨k, hk⟩ := hbit_ex _ hne0
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and] at hk
          by_cases hk5 : 1 + (d + k) < 5
          · rw [hI_hi z hz (1 + (d + k)) (by omega) hk5] at hk; cases hk
          · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 1 + (d + k))
            rw [Nat.testBit_lt_two_pow (by omega : 31 < 2 ^ (1 + (d + k)))] at hk; simp at hk
        have hIf_pc : ∀ z ∈ I, 2 + M2ExactRamsey.popCount d ((permMask7 f z &&& 31) >>> 1) = popCount7 z := fun z hz => by
          have hlt := hIf_lt z hz
          have hchk : ∀ d0, d0 ≤ 4 → (List.range (1 <<< d0)).all (fun t =>
            M2ExactRamsey.popCount d0 t == M2ExactRamsey.popCount 4 t) = true := by
            intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          have hp := beq_iff_eq.mp (List.all_eq_true.mp (hchk d (by omega)) _ (List.mem_range.mpr hlt))
          have hpc_m : ∀ y, y < 128 → y.testBit 0 = false → y.testBit 5 = true → y.testBit 6 = true →
              2 + M2ExactRamsey.popCount 4 ((y &&& 31) >>> 1) = popCount7 y := fun y hy b0 b5 b6 => by
            have hall : (List.range 128).all (fun t =>
              t.testBit 0 || !t.testBit 5 || !t.testBit 6 || (2 + M2ExactRamsey.popCount 4 ((t &&& 31) >>> 1) == popCount7 t)) = true := by decide
            have hr := List.all_eq_true.mp hall y (List.mem_range.mpr hy)
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
            rcases hr with ((h | h) | h) | h
            · rw [b0] at h; cases h
            · rw [b5] at h; cases h
            · rw [b6] at h; cases h
            · exact h
          rw [hp, hpc_m _ (permMask7_lt_128 f hf_perm z) (hI_b0' z hz) (hI_b5' z hz) (hI_b6' z hz),
              permMask7_popCount7 f hf_perm z]
        have hIf_nd : If.Nodup := map_nodup_of_inj hndI (fun u hu v hv he => by
          have h1 : permMask7 f u = permMask7 f v := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases h0 : k = 0; subst h0; rw [hI_b0' u hu, hI_b0' v hv]
            by_cases h5 : k = 5; subst h5; rw [hI_b5' u hu, hI_b5' v hv]
            by_cases h6 : k = 6; subst h6; rw [hI_b6' u hu, hI_b6' v hv]
            by_cases hlt : k < 5
            · have := congrArg (fun t => t.testBit (k - 1)) he
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                  show 1 + (k - 1) = k from by omega] at this
              have h31t : (31 : Nat).testBit k = true := by
                have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
                rcases hk4 with rfl|rfl|rfl|rfl <;> rfl
              simpa [h31t] using this
            · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
              rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 f hf_perm u; omega),
                  Nat.testBit_lt_two_pow (by have := permMask7_lt_128 f hf_perm v; omega)]
          exact permMask7_inj f hf_perm u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega) h1)
        have hIf_ac : isAntichainProp If := fun a ha b hb hab => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          have hsub_eq : ∀ s t, s < 128 → t < 128 → s.testBit 0 = false → t.testBit 0 = false →
              s.testBit 5 = true → t.testBit 5 = true → s.testBit 6 = true → t.testBit 6 = true →
              isSub ((s &&& 31) >>> 1) ((t &&& 31) >>> 1) = isSub s t := fun s t hs ht hs0 ht0 hs5 ht5 hs6 ht6 => by
            apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
            · intro he; apply Nat.eq_of_testBit_eq; intro k
              by_cases h0 : k = 0; subst h0; rw [Nat.testBit_and, hs0]; simp
              by_cases h5 : k = 5; subst h5; rw [Nat.testBit_and, hs5, ht5]; simp
              by_cases h6 : k = 6; subst h6; rw [Nat.testBit_and, hs6, ht6]; simp
              by_cases hlt : k < 5
              · have := congrArg (fun w => w.testBit (k - 1)) he
                rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                    show 1 + (k - 1) = k from by omega] at this
                have h31t : (31 : Nat).testBit k = true := by
                  have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
                  rcases hk4 with rfl|rfl|rfl|rfl <;> rfl
                rw [Nat.testBit_and]; simpa [h31t] using this
              · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega : s < 2 ^ k)]; simp
            · intro he; apply Nat.eq_of_testBit_eq; intro k
              have := congrArg (fun w => w.testBit (1 + k)) he
              rw [Nat.testBit_and] at this
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
              cases (31 : Nat).testBit (1 + k) <;> simp_all
          have hnc := hTI_ac u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) (fun e => hab (e ▸ rfl))
          have hnp := permMask7_isComp f hf_perm u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega)
          simp only [isComp,
            hsub_eq _ _ (permMask7_lt_128 f hf_perm u) (permMask7_lt_128 f hf_perm v) (hI_b0' u hu) (hI_b0' v hv) (hI_b5' u hu) (hI_b5' v hv) (hI_b6' u hu) (hI_b6' v hv),
            hsub_eq _ _ (permMask7_lt_128 f hf_perm v) (permMask7_lt_128 f hf_perm u) (hI_b0' v hv) (hI_b0' u hu) (hI_b5' v hv) (hI_b5' u hu) (hI_b6' v hv) (hI_b6' u hu)]
          rw [← hnp] at hnc; exact hnc
        have hbd := lym_subcube_exact d 2 0 d (by omega) If hIf_nd (fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          refine ⟨hIf_lt u hu, Nat.zero_le _, ?_⟩
          have hchk : ∀ d0, d0 ≤ 4 → (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
            intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          exact decide_eq_true_eq.mp (List.all_eq_true.mp (hchk d (by omega)) _ (List.mem_range.mpr (hIf_lt u hu)))) hIf_ac
        have hsum_eq : sumW7 I = (If.map (fun x => wk7 (2 + M2ExactRamsey.popCount d x))).sum := by
          have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
              sumW7 xs = ((xs.map (fun z => (permMask7 f z &&& 31) >>> 1)).map (fun x => wk7 (2 + M2ExactRamsey.popCount d x))).sum := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons z rs ih =>
              intro hs; have hz := hs z List.mem_cons_self
              have hw_eq : w7 z = wk7 (2 + M2ExactRamsey.popCount d ((permMask7 f z &&& 31) >>> 1)) := by
                rw [hIf_pc z hz]; rfl
              simp only [List.map_cons, List.sum_cons, sumW7, hw_eq, ih (fun y hy => hs y (List.mem_cons_of_mem z hy))]
          exact haux I (fun z hz => hz)
        rw [hsum_eq]; exact hbd
      have h_arith : ∀ s ≤ 4, 15 + 15 * s + lymCap (4 - s) 0 2 (4 - s) + lymCap (4 - s) 2 0 (4 - s) ≤ 80 := by
        have hc : (List.range 5).all (fun s => decide (15 + 15 * s + lymCap (4 - s) 0 2 (4 - s) + lymCap (4 - s) 2 0 (4 - s) ≤ 80)) = true := by decide
        intro s hs; exact decide_eq_true_eq.mp (List.all_eq_true.mp hc s (List.mem_range.mpr (by omega)))
      have h_ar := h_arith S.length hS_le4
      have h_d : d = 4 - S.length := rfl
      rw [h_d] at hNr_bd hI_bd
      omega
    omega
  · -- Only one element in T (either [63] or [95]) => sumW7 T <= 15!
    have hT15 : sumW7 T ≤ 15 := by
      cases hTf : T with
      | nil => exact absurd hTf hT_ne
      | cons y rs =>
        have hys := hT_sub y (by rw [hTf]; exact List.mem_cons_self)
        have hlen1 : rs = [] := by
          cases rs with
          | nil => rfl
          | cons y2 _ =>
            exfalso
            have hy2s := hT_sub y2 (by rw [hTf]; exact List.mem_cons_of_mem y List.mem_cons_self)
            have hne12 : y ≠ y2 := fun e => by rw [hTf] at hndT; exact (List.nodup_cons.mp hndT).1 (e ▸ List.mem_cons_self)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hys hy2s
            rcases hys with rfl|rfl <;> rcases hy2s with rfl|rfl
            · exact hne12 rfl
            · exact hT_both ⟨by rw [hTf]; exact List.mem_cons_self, by rw [hTf]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
            · exact hT_both ⟨by rw [hTf]; exact List.mem_cons_of_mem _ List.mem_cons_self, by rw [hTf]; exact List.mem_cons_self⟩
            · exact hne12 rfl
        subst hlen1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hys
        rcases hys with rfl|rfl <;> decide
    have hM47 : sumW7 M ≤ 47 := by
      let pool : List Nat := [3,5,7,9,11,13,15,17,19,21,23,25,27,29]
      have hM_pool : ∀ m ∈ M, m ∈ pool := fun m hm => by
        have ⟨h1, _, hlt1, hlt31⟩ := hbM m hm
        have hc : (List.range' 1 30).all (fun t => !(isLt 1 t && isLt t 31) || pool.contains t) = true := by decide
        have hmu : m ≤ 30 := by
          have := (isSub_iff_and m 31).mp (Bool.and_eq_true _ _ |>.mp hlt31).2
          have := Nat.and_le_right (n := m) (m := 31)
          have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt31).1; omega
        have hr := List.all_eq_true.mp hc m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
        exact hr.resolve_left (by simp [hlt1, hlt31])
      have hmiss : 3 ∉ M ∨ 5 ∉ M ∨ 11 ∉ M ∨ 13 ∉ M := by
        by_cases h3 : 3 ∈ M
        · by_cases h5 : 5 ∈ M
          · by_cases h11 : 11 ∈ M
            · by_cases h13 : 13 ∈ M
              · exfalso; exact absurd (isFishburnProp_no_induced2C2 M hfbM 3 h3 11 h11 5 h5 13 h13) (by decide)
              · exact Or.inr (Or.inr (Or.inr h13))
            · exact Or.inr (Or.inr (Or.inl h11))
          · exact Or.inr (Or.inl h5)
        · exact Or.inl h3
      rcases hmiss with hm | hm | hm | hm
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 3) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 3) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 5) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 5) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 11) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 11) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le M (pool.erase 13) hndM (fun x hx => (List.mem_erase_of_ne (fun (e : x = 13) => hm (by rwa [← e]))).mpr (hM_pool x hx))) (by decide)
    -- Split N \ {1} into singletons S (in {2,4,8,16}) and Nrest (size >= 2 in B_4)
    have hNI_95 : sumW7 N + sumW7 I ≤ 95 := by
      have hN_sub_b5 : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 30 := fun x hx => by
        have ⟨h1, _, hlt⟩ := hbN x hx
        have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hlt).2
        have := Nat.and_le_right (n := x) (m := 31)
        have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
        exact ⟨h1, by omega⟩
      have hN_b5_75 : sumW7 N ≤ 75 :=
        lym_antichain_bq 5 ⟨by decide, by decide⟩ N hndN (fun x hx => ⟨(hN_sub_b5 x hx).1, by have := (hN_sub_b5 x hx).2; omega, by have := (hN_sub_b5 x hx).2; omega⟩) hacN
      by_cases hall_s : 2 ∈ N ∧ 4 ∈ N ∧ 8 ∈ N ∧ 16 ∈ N
      · -- All 5 singletons {1,2,4,8,16} in N => I misses bits 0..4 => I subset [32, 64] (antichain, T has 63 or 95 => I subset [64] or [32], sumW7 I <= 15)!
        have hI15 : sumW7 I ≤ 15 := by
          have hI_pair : ∀ z ∈ I, z ∈ ([32, 64, 96] : List Nat) := fun z hz => by
            have hns_bit : ∀ k, k < 5 → (1 <<< k) ∈ N → z.testBit k = false := fun k _ hmemN => by
              have hne : z ≠ 1 <<< k := fun e => hdisjNI (1 <<< k) hmemN z hz e.symm
              have hnc := hNI_ac (1 <<< k) (List.mem_append_left _ hmemN) z (List.mem_append_right _ hz) (Ne.symm hne)
              have hns := (Bool.or_eq_false_iff.mp hnc).1
              cases ht : z.testBit k; rfl
              exfalso; have hs : isSub (1 <<< k) z = true := by
                simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                by_cases hjk : j = k; subst hjk; simp [ht]; simp [hjk]
              rw [hs] at hns; cases hns
            have ⟨h1, h2⟩ := hbI z hz
            have hall : (List.range' 1 126).all (fun t =>
              t.testBit 0 || t.testBit 1 || t.testBit 2 || t.testBit 3 || t.testBit 4 ||
              ([32, 64, 96] : List Nat).contains t) = true := by decide
            have hr := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
            simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
            rcases hr with ((((h | h) | h) | h) | h) | h
            · rw [hns_bit 0 (by omega) hA1N] at h; cases h
            · rw [hns_bit 1 (by omega) hall_s.1] at h; cases h
            · rw [hns_bit 2 (by omega) hall_s.2.1] at h; cases h
            · rw [hns_bit 3 (by omega) hall_s.2.2.1] at h; cases h
            · rw [hns_bit 4 (by omega) hall_s.2.2.2] at h; cases h
            · exact h
          cases hTf : T with
          | nil => exact absurd hTf hT_ne
          | cons t _ =>
            have hts := hT_sub t (by rw [hTf]; exact List.mem_cons_self)
            have ht_in : t ∈ T := by rw [hTf]; exact List.mem_cons_self
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
            rcases hts with rfl | rfl
            · have hI_in : ∀ z ∈ I, z ∈ ([64, 96] : List Nat) := fun z hz => by
                have hp := hI_pair z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                rcases hp with rfl | rfl | rfl
                · exfalso; have := hTI_ac 32 (List.mem_append_right _ hz) 63 (List.mem_append_left _ ht_in) (by decide); exact absurd this (by decide)
                · exact Or.inl rfl
                · exact Or.inr rfl
              by_cases h64 : 64 ∈ I
              · have hm : ∀ z ∈ I, z ∈ ([64] : List Nat) := fun z hz => by
                  have hp := hI_in z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                  rcases hp with rfl | rfl
                  · rfl
                  · exfalso; have := hTI_ac 64 (List.mem_append_right _ h64) 96 (List.mem_append_right _ hz) (by decide); exact absurd this (by decide)
                exact Nat.le_trans (sumW7_sublist_le I [64] hndI hm) (by decide)
              · have hm : ∀ z ∈ I, z ∈ ([96] : List Nat) := fun z hz => by
                  have hp := hI_in z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                  rcases hp with rfl | rfl
                  · exact absurd hz h64
                  · rfl
                exact Nat.le_trans (sumW7_sublist_le I [96] hndI hm) (by decide)
            · have hI_in : ∀ z ∈ I, z ∈ ([32, 96] : List Nat) := fun z hz => by
                have hp := hI_pair z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                rcases hp with rfl | rfl | rfl
                · exact Or.inl rfl
                · exfalso; have := hTI_ac 64 (List.mem_append_right _ hz) 95 (List.mem_append_left _ ht_in) (by decide); exact absurd this (by decide)
                · exact Or.inr rfl
              by_cases h32 : 32 ∈ I
              · have hm : ∀ z ∈ I, z ∈ ([32] : List Nat) := fun z hz => by
                  have hp := hI_in z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                  rcases hp with rfl | rfl
                  · rfl
                  · exfalso; have := hTI_ac 32 (List.mem_append_right _ h32) 96 (List.mem_append_right _ hz) (by decide); exact absurd this (by decide)
                exact Nat.le_trans (sumW7_sublist_le I [32] hndI hm) (by decide)
              · have hm : ∀ z ∈ I, z ∈ ([96] : List Nat) := fun z hz => by
                  have hp := hI_in z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                  rcases hp with rfl | rfl
                  · exact absurd hz h32
                  · rfl
                exact Nat.le_trans (sumW7_sublist_le I [96] hndI hm) (by decide)
        omega
      · -- At least one singleton in {2,4,8,16} missing => sumW7 N <= 60 (pure weighted LYM on N \ {1} in B_4)!
        have hN60 : sumW7 N ≤ 60 := by
          let N1 := N.filter (fun x => x != 1)
          have hN_sp : sumW7 N = 15 + sumW7 N1 := by
            have h1 := sumW7_erase_of_mem N 1 hA1N
            have heq : N.erase 1 = N1 := by
              have haux : ∀ xs : List Nat, xs.Nodup → xs.erase 1 = xs.filter (fun x => x != 1) := by
                intro xs; induction xs with
                | nil => intro _; rfl
                | cons x rs ih =>
                  intro hxn; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
                  by_cases hx1 : x = 1
                  · subst hx1
                    have : ∀ zs : List Nat, 1 ∉ zs → zs.filter (fun t => t != 1) = zs := by
                      intro zs; induction zs with
                      | nil => intro _; rfl
                      | cons z zs ihz =>
                        intro hn; have hne : z ≠ 1 := fun e => hn (e ▸ List.mem_cons_self)
                        simp [bne_iff_ne.mpr hne, ihz (fun hm => hn (List.mem_cons_of_mem z hm))]
                    simp [List.erase_cons_head, this rs hnot]
                  · simp [bne_iff_ne.mpr hx1, ih hrn, beq_false_of_ne hx1]
              exact haux N hndN
            rw [heq] at h1; have hw1 : w7 1 = 15 := by decide
            rw [hw1] at h1; exact h1
          have hN1_b : ∀ x ∈ N1, x ∈ ([2,4,6,8,10,12,14,16,18,20,22,24,26,28,30] : List Nat) := fun x hx => by
            have ⟨hxN, hne1⟩ := List.mem_filter.mp hx
            have hne : x ≠ 1 := bne_iff_ne.mp hne1
            have hnc := hacN 1 hA1N x hxN (Ne.symm hne)
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            have h0 : x.testBit 0 = false := by
              cases ht : x.testBit 0; rfl
              exfalso; have hs : isSub 1 x = true := by
                simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; cases k
                · rw [Nat.testBit_and, ht]; rfl
                · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
              rw [hs] at hns; cases hns
            have ⟨h1, h2⟩ := hN_sub_b5 x hxN
            have hc : (List.range' 1 30).all (fun t => t.testBit 0 || [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30].contains t) = true := by decide
            have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
            simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
            exact hr.resolve_left (by simp [h0])
          let S := N1.filter (fun x => popCount7 x == 1)
          let R := N1.filter (fun x => popCount7 x != 1)
          have hN1_sp : sumW7 N1 = 15 * S.length + sumW7 R := by
            have h2 := sumW7_filter_split N1 (fun x => popCount7 x == 1)
            have hfr : N1.filter (fun x => !(popCount7 x == 1)) = R := by
              apply List.filter_congr; intro x _; simp [bne]
            rw [hfr] at h2
            have hSw : sumW7 S = 15 * S.length := by
              have haux : ∀ xs : List Nat, (∀ x ∈ xs, popCount7 x = 1) → sumW7 xs = 15 * xs.length := by
                intro xs; induction xs with
                | nil => intro _; simp [sumW7]
                | cons x rs ih =>
                  intro hx; have hpc := hx x List.mem_cons_self
                  simp only [sumW7, w7, hpc, ih (fun w hw => hx w (List.mem_cons_of_mem x hw)),
                    List.length_cons, Nat.mul_add, Nat.mul_one]; omega
              exact haux S (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
            change sumW7 S + sumW7 R = sumW7 N1 at h2; omega
          have hS_sub : ∀ x ∈ S, x ∈ ([2,4,8,16] : List Nat) := fun x hx => by
            have h1 := hN1_b x (List.mem_filter.mp hx).1
            have hpc := eq_of_beq (List.mem_filter.mp hx).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
            rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              (try (left; rfl)) <;> (try (right; left; rfl)) <;> (try (right; right; left; rfl)) <;>
              (try (right; right; right; rfl)) <;> (exfalso; exact absurd hpc (by decide))
          have hS_le3 : S.length ≤ 3 := by
            have hndS : S.Nodup := (hndN.filter _).filter _
            have hle4 : S.length ≤ 4 := list_len_le_of_nodup_subset S [2,4,8,16] hndS hS_sub
            by_cases h4 : S.length = 4
            · exfalso; apply hall_s
              have hmem : ∀ s0 ∈ ([2,4,8,16] : List Nat), s0 ∈ S := fun s0 hs0 => by
                by_cases hno : s0 ∈ S
                · exact hno
                · exfalso
                  have hle3 : S.length ≤ (([2,4,8,16] : List Nat).erase s0).length :=
                    list_len_le_of_nodup_subset S _ hndS (fun x hx =>
                      (List.mem_erase_of_ne (fun (e : x = s0) => hno (e ▸ hx))).mpr (hS_sub x hx))
                  have hlen3 : (([2,4,8,16] : List Nat).erase s0).length = 3 := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
                    rcases hs0 with rfl|rfl|rfl|rfl <;> decide
                  omega
              exact ⟨(List.mem_filter.mp (List.mem_filter.mp (hmem 2 (by decide))).1).1,
                     (List.mem_filter.mp (List.mem_filter.mp (hmem 4 (by decide))).1).1,
                     (List.mem_filter.mp (List.mem_filter.mp (hmem 8 (by decide))).1).1,
                     (List.mem_filter.mp (List.mem_filter.mp (hmem 16 (by decide))).1).1⟩
            · omega
          -- R avoids every singleton in S -> project R onto free bits in {1,2,3,4}
          let keep : List Nat := ([1,2,3,4] : List Nat).filter (fun k => !S.contains (1 <<< k))
          have hkeep_len : keep.length = 4 - S.length := by
            -- Direct finite check over subsets of [1,2,3,4]: since S is a nodup sublist of [2,4,8,16]
            -- counting directly is 3 lines:
            have hpart : (([1,2,3,4] : List Nat).filter (fun k => S.contains (1 <<< k))).length +
                (([1,2,3,4] : List Nat).filter (fun k => !S.contains (1 <<< k))).length = ([1,2,3,4] : List Nat).length := by
              have haux : ∀ (xs : List Nat) (p : Nat → Bool),
                  (xs.filter p).length + (xs.filter (fun k => !p k)).length = xs.length := by
                intro xs p; induction xs with
                | nil => simp
                | cons x rs ih =>
                  cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
                    Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
              exact haux [1,2,3,4] (fun k => S.contains (1 <<< k))
            have hlen_in : (([1,2,3,4] : List Nat).filter (fun k => S.contains (1 <<< k))).length = S.length := by
              have hndS : S.Nodup := (hndN.filter _).filter _
              let f := ([1,2,3,4] : List Nat).filter (fun k => S.contains (1 <<< k))
              have hndf : (f.map (fun k => 1 <<< k)).Nodup :=
                map_nodup_of_inj ((by decide : ([1,2,3,4] : List Nat).Nodup).filter _) (fun u hu v hv he => by
                  have h1 : u ∈ ([1,2,3,4] : List Nat) := (List.mem_filter.mp hu).1
                  have h2 : v ∈ ([1,2,3,4] : List Nat) := (List.mem_filter.mp hv).1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
                  rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl <;> (try rfl) <;> (exfalso; exact absurd he (by decide)))
              have hle1 : (f.map (fun k => 1 <<< k)).length ≤ S.length :=
                list_len_le_of_nodup_subset _ S hndf (fun x hx => by
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
                  exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
              have hle2 : S.length ≤ (f.map (fun k => 1 <<< k)).length :=
                list_len_le_of_nodup_subset S _ hndS (fun x hx => by
                  have hs := hS_sub x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl|rfl|rfl|rfl
                  · exact List.mem_map.mpr ⟨1, List.mem_filter.mpr ⟨show (1 : Nat) ∈ [1,2,3,4] from by decide, List.contains_iff_mem.mpr hx⟩, rfl⟩
                  · exact List.mem_map.mpr ⟨2, List.mem_filter.mpr ⟨show (2 : Nat) ∈ [1,2,3,4] from by decide, List.contains_iff_mem.mpr hx⟩, rfl⟩
                  · exact List.mem_map.mpr ⟨3, List.mem_filter.mpr ⟨show (3 : Nat) ∈ [1,2,3,4] from by decide, List.contains_iff_mem.mpr hx⟩, rfl⟩
                  · exact List.mem_map.mpr ⟨4, List.mem_filter.mpr ⟨show (4 : Nat) ∈ [1,2,3,4] from by decide, List.contains_iff_mem.mpr hx⟩, rfl⟩)
              rw [List.length_map] at hle1 hle2
              have hf_eq : f = ([1,2,3,4] : List Nat).filter (fun k => S.contains (1 <<< k)) := rfl
              rw [← hf_eq]; omega
            have hfl_eq : keep = ([1,2,3,4] : List Nat).filter (fun k => !S.contains (1 <<< k)) := rfl
            have h4 : ([1,2,3,4] : List Nat).length = 4 := rfl
            rw [hfl_eq]; omega
          have hR_bits : ∀ x ∈ R, ∀ k, k ∈ ([1,2,3,4] : List Nat) → S.contains (1 <<< k) = true → x.testBit k = false := fun x hx k hk hs => by
            have hkS : (1 <<< k) ∈ S := List.contains_iff_mem.mp hs
            have hkN : (1 <<< k) ∈ N := (List.mem_filter.mp (List.mem_filter.mp hkS).1).1
            have hxN : x ∈ N := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
            have hne : x ≠ 1 <<< k := fun e => by
              have hpc := eq_of_beq (List.mem_filter.mp hkS).2
              have hnp := bne_iff_ne.mp (List.mem_filter.mp hx).2
              exact hnp (e ▸ hpc)
            have hnc := hacN (1 <<< k) hkN x hxN (Ne.symm hne)
            have hns := (Bool.or_eq_false_iff.mp hnc).1
            cases ht : x.testBit k; rfl
            exfalso; have hsub1 : isSub (1 <<< k) x = true := by
              simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases hjk : j = k; subst hjk; simp [ht]; simp [hjk]
            rw [hsub1] at hns; cases hns
          -- Bound sumW7 R <= lymCap (4 - S.length) 0 2 (4 - S.length)
          let dR := 4 - S.length
          let proj : Nat → Nat := fun x => keep.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0
          let R' := R.map proj
          have hproj_lt : ∀ (bs : List Nat) (x : Nat), bs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0 < 1 <<< bs.length := by
            intro bs; induction bs with
            | nil => intro _; simp
            | cons b rs ih =>
              intro x; simp only [List.foldr_cons, List.length_cons]
              have hr := ih x
              have hsh : 1 <<< (rs.length + 1) = 2 * (1 <<< rs.length) := by
                rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
              rw [hsh]; split <;> omega
          have hproj_bit : ∀ (bs : List Nat) (x : Nat) (i : Nat) (hi : i < bs.length),
              (bs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0).testBit i = x.testBit (bs[i]'hi) := by
            intro bs; induction bs with
            | nil => intro _ i hi; simp at hi
            | cons b rs ih =>
              intro x i hi; cases i with
              | zero =>
                simp only [List.foldr_cons, List.getElem_cons_zero]
                cases x.testBit b <;> simp [Nat.testBit_zero]
              | succ j =>
                simp only [List.foldr_cons, List.getElem_cons_succ, Nat.testBit_succ]
                have := ih x j (by simp only [List.length_cons] at hi; omega)
                cases x.testBit b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
                · rw [show (0 + 2 * rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0) / 2 =
                      rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0 from by omega]; exact this
                · rw [show (1 + 2 * rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0) / 2 =
                      rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0 from by omega]; exact this
          have hproj_pc : ∀ (bs : List Nat) (x : Nat),
              M2ExactRamsey.popCount bs.length (bs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0) =
              (bs.filter (fun k => x.testBit k)).length := by
            intro bs; induction bs with
            | nil => intro _; simp [M2ExactRamsey.popCount]
            | cons b rs ih =>
              intro x; simp only [List.length_cons, List.foldr_cons, List.filter_cons]
              have := ih x
              cases ht : x.testBit b
              · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, M2ExactRamsey.popCount]
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 from rfl,
                  Nat.mul_div_right _ (by decide : 0 < 2), this]
                omega
              · simp only [ite_true, List.length_cons, M2ExactRamsey.popCount]
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 from rfl,
                  show (1 + 2 * rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0) / 2 =
                    rs.foldr (fun k acc => (if x.testBit k then 1 else 0) + 2 * acc) 0 from by omega, this]
                omega
          have hR_pc_eq : ∀ x ∈ R, M2ExactRamsey.popCount keep.length (proj x) = popCount7 x := fun x hx => by
            rw [hproj_pc keep x, popCount7_eq_filter_len x]
            have h1 : ∀ k ∈ (List.range 7).filter (fun i => x.testBit i), k ∈ keep.filter (fun i => x.testBit i) := fun k hk => by
              have ⟨hkr, hkt⟩ := List.mem_filter.mp hk
              have hb := hN1_b x (List.mem_filter.mp hx).1
              have hlt31 : x < 31 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
              have hk4 : k ∈ ([1,2,3,4] : List Nat) := by
                have hk7 := List.mem_range.mp hkr
                have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exfalso
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases hkt
                · decide
                · decide
                · decide
                · decide
                · exfalso; rw [Nat.testBit_lt_two_pow (by omega : x < 2^5)] at hkt; cases hkt
                · exfalso; rw [Nat.testBit_lt_two_pow (by omega : x < 2^6)] at hkt; cases hkt
              have hns : S.contains (1 <<< k) = false := by
                cases hsc : S.contains (1 <<< k); rfl
                exfalso; rw [hR_bits x hx k hk4 hsc] at hkt; cases hkt
              exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hk4, by simpa [List.contains_iff_mem] using hns⟩, hkt⟩
            have h2 : ∀ k ∈ keep.filter (fun i => x.testBit i), k ∈ (List.range 7).filter (fun i => x.testBit i) := fun k hk => by
              have ⟨hkk, hkt⟩ := List.mem_filter.mp hk
              have hk4 := (List.mem_filter.mp hkk).1
              have hkr : k < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk4; rcases hk4 with rfl|rfl|rfl|rfl <;> omega
              exact List.mem_filter.mpr ⟨List.mem_range.mpr hkr, hkt⟩
            have hnd_keep : keep.Nodup := (by decide : ([1,2,3,4] : List Nat).Nodup).filter _
            have hl1 := list_len_le_of_nodup_subset _ _ (hnd_keep.filter _) h2
            have hl2 := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) h1
            omega
          have hR_sub_eq : ∀ u ∈ R, ∀ v ∈ R, isSub (proj u) (proj v) = isSub u v := fun u hu v hv => by
            apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
            · intro he; apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and]
              by_cases huk : u.testBit k = true
              · simp only [huk, Bool.true_and]
                have hk4 : k ∈ ([1,2,3,4] : List Nat) := by
                  have hb := hN1_b u (List.mem_filter.mp hu).1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  have hlt7 : k < 7 := by
                    by_cases hlt : k < 7
                    · exact hlt
                    · exfalso
                      rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)] at huk
                      cases huk
                  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
                  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exfalso; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases huk
                  · decide
                  · decide
                  · decide
                  · decide
                  · exfalso; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases huk
                  · exfalso; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases huk
                have hns : S.contains (1 <<< k) = false := by
                  cases hsc : S.contains (1 <<< k); rfl
                  exfalso; rw [hR_bits u hu k hk4 hsc] at huk; cases huk
                have hkm : k ∈ keep := List.mem_filter.mpr ⟨hk4, by simpa [List.contains_iff_mem] using hns⟩
                obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hkm
                have := congrArg (fun w => w.testBit i) he
                rw [Nat.testBit_and, hproj_bit keep u i hi, hproj_bit keep v i hi, hget, huk, Bool.true_and] at this
                exact this
              · simp [huk]
            · intro he; apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and]
              by_cases hi : i < keep.length
              · rw [hproj_bit keep u i hi, hproj_bit keep v i hi]
                have := congrArg (fun w => w.testBit (keep[i]'hi)) he
                rwa [Nat.testBit_and] at this
              · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : keep.length ≤ i); have hlt := hproj_lt keep u; rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; change proj u < 2 ^ keep.length at hlt; omega)]; simp
          have hR'_nd : R'.Nodup := map_nodup_of_inj ((hndN.filter _).filter _) (fun u hu v hv he => by
            have hs1 : isSub u v = true := by rw [← hR_sub_eq u hu v hv, he, isSub_refl]
            have hs2 : isSub v u = true := by rw [← hR_sub_eq v hv u hu, he, isSub_refl]
            exact isSub_antisymm hs1 hs2)
          have hR'_ac : isAntichainProp R' := fun a ha b hb hab => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
            have hnc := hacN u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v (List.mem_filter.mp (List.mem_filter.mp hv).1).1 (fun e => hab (e ▸ rfl))
            simpa only [isComp, hR_sub_eq u hu v hv, hR_sub_eq v hv u hu] using hnc
          have hR_bd := lym_subcube_exact keep.length 0 2 keep.length (by rw [hkeep_len]; omega) R' hR'_nd (fun z hz => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            refine ⟨hproj_lt keep x, ?_, ?_⟩
            · rw [hR_pc_eq x hx]
              have hne1 := bne_iff_ne.mp (List.mem_filter.mp hx).2
              have hb := hN1_b x (List.mem_filter.mp hx).1
              have hpos : 1 ≤ popCount7 x := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              omega
            · rw [hproj_pc keep x]; exact List.length_filter_le _ _) hR'_ac
          have hR_sum : sumW7 R = (R'.map (fun z => wk7 (0 + M2ExactRamsey.popCount keep.length z))).sum := by
            have haux : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ R) →
                sumW7 xs = ((xs.map proj).map (fun z => wk7 (0 + M2ExactRamsey.popCount keep.length z))).sum := by
              intro xs; induction xs with
              | nil => intro _; simp [sumW7]
              | cons x rs ih =>
                intro hs; have hx := hs x List.mem_cons_self
                have hw : w7 x = wk7 (0 + M2ExactRamsey.popCount keep.length (proj x)) := by
                  rw [Nat.zero_add, hR_pc_eq x hx]; rfl
                simp only [List.map_cons, List.sum_cons, sumW7, hw, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
            exact haux R (fun x hx => hx)
          have hR_sum' : sumW7 R = (R'.map (fun x => wk7 (0 + M2ExactRamsey.popCount keep.length x))).sum := hR_sum
          rw [← hR_sum', hkeep_len] at hR_bd
          have harith : ∀ s ≤ 3, 15 + (15 * s + lymCap (4 - s) 0 2 (4 - s)) ≤ 60 := by
            have hc : (List.range 4).all (fun s => decide (15 + (15 * s + lymCap (4 - s) 0 2 (4 - s)) ≤ 60)) = true := by decide
            intro s hs; exact decide_eq_true_eq.mp (List.all_eq_true.mp hc s (List.mem_range.mpr (by omega)))
          exact Nat.le_trans (by omega : sumW7 N ≤ 15 + (15 * S.length + lymCap (4 - S.length) 0 2 (4 - S.length))) (harith S.length hS_le3)
        have hI30 : sumW7 I ≤ 30 := by
          cases hTf : T with
          | nil => exact absurd hTf hT_ne
          | cons t rs =>
            have hts := hT_sub t (by rw [hTf]; exact List.mem_cons_self)
            have ht_in : t ∈ T := by rw [hTf]; exact List.mem_cons_self
            have hbit_pair : ∃ k, (k = 5 ∨ k = 6) ∧ ∀ z ∈ I, z.testBit 0 = false ∧ z.testBit k = true := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
              rcases hts with rfl|rfl
              · refine ⟨6, Or.inr rfl, fun z hz => ⟨?_, ?_⟩⟩
                · have hne : z ≠ 1 := fun e => hdisjNI 1 hA1N z hz e.symm
                  have hnc := hNI_ac 1 (List.mem_append_left _ hA1N) z (List.mem_append_right _ hz) (Ne.symm hne)
                  have hns := (Bool.or_eq_false_iff.mp hnc).1
                  cases ht : z.testBit 0; rfl
                  exfalso; have hs : isSub 1 z = true := by
                    simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; cases k
                    · rw [Nat.testBit_and, ht]; rfl
                    · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
                  rw [hs] at hns; cases hns
                · cases ht : z.testBit 6; exfalso
                  have hlt64 : z < 64 := by
                    if hge : 64 ≤ z then
                      exfalso; have := (hbI z hz).2
                      have h6t : z.testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
                      rw [h6t] at ht; cases ht
                    else omega
                  have hsub63 : isSub z 63 = true := by
                    simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                    rw [Nat.testBit_and]
                    by_cases hk : k < 6
                    · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
                      have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
                      rw [h63b]; simp
                    · rw [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k); omega)]; simp
                  have hne : z ≠ 63 := fun e => hdisjTI 63 ht_in z hz e.symm
                  have hnc := hTI_ac z (List.mem_append_right _ hz) 63 (List.mem_append_left _ ht_in) hne
                  simp [isComp, hsub63] at hnc; rfl
              · refine ⟨5, Or.inl rfl, fun z hz => ⟨?_, ?_⟩⟩
                · have hne : z ≠ 1 := fun e => hdisjNI 1 hA1N z hz e.symm
                  have hnc := hNI_ac 1 (List.mem_append_left _ hA1N) z (List.mem_append_right _ hz) (Ne.symm hne)
                  have hns := (Bool.or_eq_false_iff.mp hnc).1
                  cases ht : z.testBit 0; rfl
                  exfalso; have hs : isSub 1 z = true := by
                    simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; cases k
                    · rw [Nat.testBit_and, ht]; rfl
                    · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
                  rw [hs] at hns; cases hns
                · cases ht : z.testBit 5; exfalso
                  have hsub95 : isSub z 95 = true := by
                    simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                    rw [Nat.testBit_and]
                    by_cases hk5 : k = 5; subst hk5; rw [ht]; simp
                    by_cases hk7 : k < 7
                    · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=6 := by omega
                      have h95b : (95 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
                      rw [h95b]; simp
                    · rw [Nat.testBit_lt_two_pow (by have := (hbI z hz).2; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]; simp
                  have hne : z ≠ 95 := fun e => hdisjTI 95 ht_in z hz e.symm
                  have hnc := hTI_ac z (List.mem_append_right _ hz) 95 (List.mem_append_left _ ht_in) hne
                  simp [isComp, hsub95] at hnc; rfl
            obtain ⟨k0, hk0, hI_bits⟩ := hbit_pair
            let p : Nat → Nat := if k0 = 6 then fun i => i else swapPerm7 5 6
            have hp : isPerm7 p := by
              rcases hk0 with rfl | rfl
              · simp [p]; exact swapPerm7_isPerm7 5 6 (by decide) (by decide)
              · simp [p]; exact ⟨fun i hi => hi, fun _ _ _ _ h => h⟩
            have hp0 : p 0 = 0 := by rcases hk0 with rfl | rfl <;> decide
            have hpk0 : p k0 = 6 := by rcases hk0 with rfl | rfl <;> decide
            let I' := I.map (fun z => (permMask7 p z &&& 63) >>> 1)
            have hIb0 : ∀ z ∈ I, (permMask7 p z).testBit 0 = false := fun z hz => by
              rw [permMask7_testBit_of_eq p hp z 0 0 (by omega) hp0]; exact (hI_bits z hz).1
            have hIb6 : ∀ z ∈ I, (permMask7 p z).testBit 6 = true := fun z hz => by
              rw [permMask7_testBit_of_eq p hp z k0 6 (by rcases hk0 with rfl|rfl <;> omega) hpk0]; exact (hI_bits z hz).2
            have hI_nd' : I'.Nodup := map_nodup_of_inj hndI (fun u hu v hv he => by
              have h1 : permMask7 p u = permMask7 p v := by
                apply Nat.eq_of_testBit_eq; intro k
                by_cases h0 : k = 0; subst h0; rw [hIb0 u hu, hIb0 v hv]
                by_cases h6 : k = 6; subst h6; rw [hIb6 u hu, hIb6 v hv]
                by_cases hlt : k < 6
                · have := congrArg (fun w => w.testBit (k - 1)) he
                  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                      show 1 + (k - 1) = k from by omega] at this
                  simpa [testBit_63_of_1_5 k ⟨by omega, by omega⟩] using this
                · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
                  rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 p hp u; omega),
                      Nat.testBit_lt_two_pow (by have := permMask7_lt_128 p hp v; omega)]
              exact permMask7_inj p hp u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega) h1)
            have hI_ac' : isAntichainProp I' := fun a ha b hb hab => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
              have hsub_eq : ∀ s t, s < 128 → t < 128 → s.testBit 0 = false → t.testBit 0 = false →
                  s.testBit 6 = true → t.testBit 6 = true →
                  isSub ((s &&& 63) >>> 1) ((t &&& 63) >>> 1) = isSub s t := fun s t hs ht hs0 ht0 hs6 ht6 => by
                apply Bool.eq_iff_iff.mpr; rw [isSub_iff_and, isSub_iff_and]; constructor
                · intro he; apply Nat.eq_of_testBit_eq; intro k
                  by_cases h0 : k = 0; subst h0; rw [Nat.testBit_and, hs0]; simp
                  by_cases h6 : k = 6; subst h6; rw [Nat.testBit_and, hs6, ht6]; simp
                  by_cases hlt : k < 6
                  · have := congrArg (fun w => w.testBit (k - 1)) he
                    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
                        show 1 + (k - 1) = k from by omega] at this
                    rw [Nat.testBit_and]; simpa [testBit_63_of_1_5 k ⟨by omega, by omega⟩] using this
                  · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega : s < 2 ^ k)]; simp
                · intro he; apply Nat.eq_of_testBit_eq; intro k
                  have := congrArg (fun w => w.testBit (1 + k)) he
                  rw [Nat.testBit_and] at this
                  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
                  cases (63 : Nat).testBit (1 + k) <;> simp_all
              have hnc := hTI_ac u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) (fun e => hab (e ▸ rfl))
              have hnp := permMask7_isComp p hp u v (by have := (hbI u hu).2; omega) (by have := (hbI v hv).2; omega)
              simp only [isComp,
                hsub_eq _ _ (permMask7_lt_128 p hp u) (permMask7_lt_128 p hp v) (hIb0 u hu) (hIb0 v hv) (hIb6 u hu) (hIb6 v hv),
                hsub_eq _ _ (permMask7_lt_128 p hp v) (permMask7_lt_128 p hp u) (hIb0 v hv) (hIb0 u hu) (hIb6 v hv) (hIb6 u hu)]
              rw [← hnp] at hnc; exact hnc
            have hI_bd := lym_ab16_I 5 ⟨by decide, by decide⟩ I' hI_nd' (fun x hx => by
              obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
              have := Nat.and_le_right (n := permMask7 p z) (m := 63)
              rw [Nat.shiftRight_eq_div_pow]; omega) hI_ac'
            have hI_sum : sumW7 I = (I'.map (fun x => wk7 (M2ExactRamsey.popCount 5 x + 1))).sum := by
              have hpc : ∀ z ∈ I, M2ExactRamsey.popCount 5 ((permMask7 p z &&& 63) >>> 1) + 1 = popCount7 z := fun z hz => by
                have hall : (List.range 128).all (fun t =>
                  t.testBit 0 || !t.testBit 6 || (M2ExactRamsey.popCount 5 ((t &&& 63) >>> 1) + 1 == popCount7 t)) = true := by decide
                have hr := List.all_eq_true.mp hall (permMask7 p z) (List.mem_range.mpr (permMask7_lt_128 p hp z))
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
                rcases hr with (h | h) | h
                · rw [hIb0 z hz] at h; cases h
                · rw [hIb6 z hz] at h; cases h
                · rw [permMask7_popCount7 p hp z] at h; exact h
              have haux : ∀ xs : List Nat, (∀ z ∈ xs, z ∈ I) →
                  sumW7 xs = ((xs.map (fun z => (permMask7 p z &&& 63) >>> 1)).map (fun x => wk7 (M2ExactRamsey.popCount 5 x + 1))).sum := by
                intro xs; induction xs with
                | nil => intro _; simp [sumW7]
                | cons z rs ih =>
                  intro hs; have hz := hs z List.mem_cons_self
                  have hwz : w7 z = wk7 (M2ExactRamsey.popCount 5 ((permMask7 p z &&& 63) >>> 1) + 1) := by
                    rw [hpc z hz]; rfl
                  simp only [List.map_cons, List.sum_cons, sumW7, hwz, ih (fun y hy => hs y (List.mem_cons_of_mem z hy))]
              exact haux I (fun z hz => hz)
            rw [hI_sum]; simpa [capI] using hI_bd
        omega
    omega

-- ============================================================
-- 5. Unconditional master theorem: sumW7 F <= 157 for ALL Fishburn F in B_7
-- ============================================================

-- A strict inclusion of finite sets increases cardinality.
private theorem length_lt_of_extra {A B : List Nat} {x : Nat} (hnd : A.Nodup)
    (hsub : ∀ z ∈ A, z ∈ B) (hx : x ∈ B) (hn : x ∉ A) : A.length < B.length := by
  have h := list_len_le_of_nodup_subset (x :: A) B (List.nodup_cons.mpr ⟨hn, hnd⟩)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h
      · exact hx
      · exact hsub z h)
  exact h

-- Rank the seven bits by decreasing score, breaking ties by index.
private theorem rank_bits (score : Nat → Nat) :
    ∃ p : Nat → Nat, isPerm7 p ∧
      ∀ i < 7, ∀ j < 7, score j < score i → p i < p j := by
  let key := fun i => 7 * score i + i
  let above := fun i => (List.range 7).filter (fun k => decide (key i < key k))
  let p := fun i => (above i).length
  have hmem : ∀ i k, k ∈ above i ↔ k < 7 ∧ key i < key k := by
    intro i k
    simp [above]
  have horder : ∀ i j, i < 7 → key j < key i → p i < p j := by
    intro i j hi h
    apply length_lt_of_extra (A := above i) (B := above j) (x := i) (List.nodup_range.filter _)
    · intro k hk
      have ⟨hk7, hki⟩ := (hmem i k).mp hk
      exact (hmem j k).mpr ⟨hk7, Nat.lt_trans h hki⟩
    · exact (hmem j i).mpr ⟨hi, h⟩
    · simp [hmem]
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have h := length_lt_of_extra (A := above i) (B := List.range 7) (x := i)
      (List.nodup_range.filter _) (fun k hk => (List.mem_filter.mp hk).1)
      (List.mem_range.mpr hi) (by simp [hmem])
    rw [List.length_range] at h
    exact h
  · intro i j hi hj he
    by_cases h : key j < key i
    · exact absurd he (Nat.ne_of_lt (horder i j hi h))
    by_cases h' : key i < key j
    · exact absurd he.symm (Nat.ne_of_lt (horder j i hj h'))
    unfold key at h h'
    omega
  · intro i hi j hj h
    exact horder i j hi (by unfold key; omega)

-- Column i is the union of the strict upsets of members containing bit i.
-- If x < y, i is present in x and j absent in y, every upset contributing
-- to column j misses y. By nesting it lies inside the upset of x.
-- Thus column j is strictly smaller than column i, with y as a witness.
private theorem fishburn_bit_order (F : List Nat) (hnd : F.Nodup)
    (hb : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126) (hfb : isFishburnProp F) :
    ∃ p : Nat → Nat, isPerm7 p ∧
      ∀ x ∈ F.map (permMask7 p), ∀ y ∈ F.map (permMask7 p), isLt x y = true →
        ∀ i < 7, ∀ j < 7, x.testBit i = true → y.testBit j = false → i < j := by
  let col := fun i => F.filter (fun y => F.any (fun x => x.testBit i && isLt x y))
  have hcol : ∀ i y, y ∈ col i ↔ y ∈ F ∧ ∃ x ∈ F, x.testBit i = true ∧ isLt x y = true := by
    intro i y
    simp only [col, List.mem_filter, List.any_eq_true, Bool.and_eq_true]
  obtain ⟨p, hp, horder⟩ := rank_bits (fun i => (col i).length)
  refine ⟨p, hp, ?_⟩
  intro x hx y hy hxy i hi j hj hxi hyj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  obtain ⟨a, ha, rfl⟩ := isPerm7_surj' p hp i hi
  obtain ⟨b, hb', rfl⟩ := isPerm7_surj' p hp j hj
  rw [permMask7_testBit_at p hp u a ha] at hxi
  rw [permMask7_testBit_at p hp v b hb'] at hyj
  rw [permMask7_isLt p hp u v (by have := hb u hu; omega) (by have := hb v hv; omega)] at hxy
  have hmiss : ∀ z : Nat, z.testBit b = true → isLt z v ≠ true := by
    intro z hz hzv
    have h := (isSub_iff_and z v).mp (Bool.and_eq_true _ _ |>.mp hzv).2
    have hbit := congrArg (fun t => t.testBit b) h
    simp [Nat.testBit_and, hz, hyj] at hbit
  apply horder a ha b hb'
  apply length_lt_of_extra (A := col b) (B := col a) (x := v) (hnd.filter _)
  · intro w hw
    obtain ⟨hwF, z, hz, hzb, hzw⟩ := (hcol b w).mp hw
    rcases hfb z hz u hu with h | h
    · exact (hcol a w).mpr ⟨hwF, u, hu, hxi, h w hwF hzw⟩
    · exact absurd (h v hv hxy) (hmiss z hzb)
  · exact (hcol a v).mpr ⟨hv, u, hu, hxi, hxy⟩
  · intro hvb
    obtain ⟨_, z, _, hzb, hzv⟩ := (hcol b v).mp hvb
    exact hmiss z hzb hzv

-- Each row is a chain of masks. In a nontrivial row the first mask
-- already has a higher bit than one missing from the last mask. Thus
-- the bit order above forbids taking two distinct members of the row.
-- Repetitions count towards the weight. The six prefixes get their
-- own singleton rows. Both properties of the table are checked below.
private def cover7 : List (List Nat) :=
  [
    [2, 6, 14, 30, 62, 126], [2, 6, 14, 46, 62, 126], [2, 6, 14, 46, 62, 126],
    [2, 6, 38, 54, 118, 126], [2, 6, 38, 102, 110, 126], [2, 6, 70, 78, 110, 126],
    [2, 10, 14, 78, 110, 126], [2, 10, 26, 30, 62, 126], [2, 10, 26, 30, 94, 126],
    [2, 10, 42, 58, 62, 126], [2, 18, 22, 86, 94, 126], [2, 18, 26, 90, 122, 126],
    [2, 18, 82, 86, 118, 126], [2, 34, 50, 58, 62, 126], [2, 34, 98, 102, 110, 126],
    [2, 66, 82, 86, 118, 126], [2, 66, 82, 90, 122, 126], [2, 66, 98, 106, 122, 126],
    [4, 5, 13, 29, 61, 125], [4, 5, 13, 45, 61, 125], [4, 5, 21, 29, 93, 125],
    [4, 5, 21, 53, 61, 125], [4, 5, 21, 85, 93, 125], [4, 12, 13, 45, 109, 125],
    [4, 12, 28, 29, 93, 125], [4, 12, 28, 60, 61, 125], [4, 12, 44, 108, 109, 125],
    [4, 12, 44, 108, 124, 125], [4, 12, 76, 77, 93, 125], [4, 12, 76, 77, 109, 125],
    [4, 20, 28, 60, 61, 125], [4, 20, 52, 53, 61, 125], [4, 36, 52, 116, 117, 125],
    [4, 36, 100, 101, 117, 125], [4, 68, 70, 78, 94, 126], [4, 68, 84, 92, 124, 125],
    [8, 9, 11, 27, 59, 123], [8, 9, 11, 27, 59, 123], [8, 9, 25, 27, 59, 123],
    [8, 9, 25, 57, 121, 123], [8, 9, 25, 89, 91, 123], [8, 10, 11, 75, 91, 123],
    [8, 10, 74, 75, 91, 123], [8, 24, 28, 60, 124, 125], [8, 24, 56, 57, 59, 123],
    [8, 24, 56, 58, 122, 123], [8, 24, 56, 120, 121, 123], [8, 24, 88, 89, 121, 123],
    [8, 40, 41, 57, 121, 123], [8, 40, 41, 105, 107, 123], [8, 40, 42, 106, 107, 123],
    [8, 40, 104, 105, 107, 123], [8, 72, 73, 105, 121, 123], [8, 72, 104, 120, 122, 123],
    [16, 17, 19, 23, 55, 119], [16, 17, 19, 23, 55, 119], [16, 17, 19, 51, 55, 119],
    [16, 17, 49, 51, 55, 119], [16, 17, 49, 51, 59, 123], [16, 17, 81, 83, 87, 119],
    [16, 18, 22, 23, 87, 119], [16, 18, 50, 54, 118, 119], [16, 20, 22, 54, 55, 119],
    [16, 20, 52, 53, 117, 119], [16, 20, 52, 116, 117, 119], [16, 48, 49, 113, 115, 119],
    [16, 48, 50, 114, 115, 119], [16, 48, 112, 113, 115, 119], [16, 48, 112, 114, 115, 119],
    [16, 48, 112, 114, 118, 119], [16, 80, 81, 113, 115, 119], [16, 80, 84, 92, 124, 125],
    [16, 80, 88, 120, 124, 125], [32, 33, 35, 39, 47, 111], [32, 33, 37, 39, 47, 111],
    [32, 33, 41, 43, 47, 111], [32, 33, 97, 99, 103, 111], [32, 33, 97, 101, 103, 111],
    [32, 34, 35, 43, 47, 111], [32, 34, 35, 99, 103, 111], [32, 34, 42, 43, 107, 111],
    [32, 36, 37, 39, 103, 111], [32, 36, 37, 45, 109, 111], [32, 36, 38, 102, 103, 111],
    [32, 40, 44, 46, 47, 111], [32, 96, 97, 99, 107, 111], [32, 96, 98, 106, 110, 111],
    [32, 96, 100, 101, 109, 111], [32, 96, 100, 116, 117, 119], [32, 96, 104, 108, 109, 111],
    [64, 65, 67, 71, 79, 95], [64, 65, 67, 83, 87, 95], [64, 65, 69, 71, 79, 95],
    [64, 65, 69, 85, 93, 95], [64, 65, 81, 83, 91, 95], [64, 66, 67, 83, 87, 95],
    [64, 66, 74, 75, 79, 95], [64, 68, 69, 85, 87, 95], [64, 68, 70, 71, 87, 95],
    [64, 68, 76, 77, 79, 95], [64, 72, 73, 75, 91, 95], [64, 72, 73, 77, 79, 95],
    [64, 72, 74, 90, 94, 95], [64, 80, 84, 92, 94, 95], [64, 80, 88, 89, 93, 95]
  ] ++ [1, 3, 7, 15, 31, 63].flatMap (fun x => List.replicate (w7 x) [x])

private def clash7 (x y : Nat) : Bool :=
  decide (y ≤ x) || (isLt x y && (List.range 7).any fun i =>
    x.testBit i && (List.range i).any fun j => !y.testBit j)

private theorem cover7_rows :
    cover7.all (fun r => r.all fun x => r.all fun y => clash7 x y) = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem cover7_weights :
    b7Domain.all (fun x => decide (w7 x ≤ cover7.countP (fun r => r.contains x))) = true := by
  decide +kernel

private theorem weighted_cover_le (H : List Nat) (hnd : H.Nodup)
    (hb : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 126)
    (ho : ∀ x ∈ H, ∀ y ∈ H, isLt x y = true → ∀ i < 7, ∀ j < 7,
      x.testBit i = true → y.testBit j = false → i < j) : sumW7 H ≤ 157 := by
  have unique : ∀ r ∈ cover7, ∀ x ∈ H, x ∈ r → ∀ y ∈ H, y ∈ r → y ≤ x := by
    intro r hr x hx hxr y hy hyr
    have h := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp cover7_rows r hr) x hxr) y hyr
    simp only [clash7, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
    rcases h with h | ⟨hlt, i, hi, hxi, j, hj, hyj⟩
    · exact h
    · have := ho x hx y hy hlt i hi j (Nat.lt_trans hj hi) hxi hyj
      omega
  -- Charge the rows containing x to x, then remove them. By uniqueness
  -- this leaves the full weight of every remaining member covered.
  have bound : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x ∈ H) →
      ∀ rows : List (List Nat), (∀ r ∈ rows, r ∈ cover7) →
      (∀ x ∈ xs, w7 x ≤ rows.countP (fun r => r.contains x)) →
      sumW7 xs ≤ rows.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro hn hs rows hr hw
      have ⟨hnot, hns⟩ := List.nodup_cons.mp hn
      have hx := hs x List.mem_cons_self
      have hxs := fun y hy => hs y (List.mem_cons_of_mem x hy)
      rw [sumW7, List.length_eq_countP_add_countP (fun r : List Nat => r.contains x)]
      apply Nat.add_le_add (hw x List.mem_cons_self)
      rw [List.countP_eq_length_filter]
      apply ih hns hxs _ (fun r h => hr r (List.mem_filter.mp h).1)
      intro y hy
      rw [List.countP_filter]
      have he : rows.countP (fun r => r.contains y && decide (¬r.contains x = true)) =
          rows.countP (fun r => r.contains y) := by
        apply List.countP_congr
        intro r h
        rw [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨And.left, fun hyr => ⟨hyr, fun hxr => ?_⟩⟩
        have hu := unique r (hr r h)
        have hx' := List.contains_iff_mem.mp hxr
        have hy' := List.contains_iff_mem.mp hyr
        have heq := Nat.le_antisymm (hu x hx hx' y (hxs y hy) hy') (hu y (hxs y hy) hy' x hx hx')
        exact hnot (heq ▸ hy)
      rw [he]
      exact hw y (List.mem_cons_of_mem x hy)
  have hc : cover7.length = 151 := by decide +kernel
  refine Nat.le_trans (bound H hnd (fun _ h => h) cover7 (fun _ h => h) ?_) (by omega)
  intro x hx
  have ⟨h1, h2⟩ := hb x hx
  exact decide_eq_true_eq.mp (List.all_eq_true.mp cover7_weights x
    (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

private theorem fishburn_cover_le_157 (F : List Nat) (hnd : F.Nodup)
    (hb : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126) (hfb : isFishburnProp F) :
    sumW7 F ≤ 157 := by
  obtain ⟨p, hp, ho⟩ := fishburn_bit_order F hnd hb hfb
  rw [← sumW7_map_permMask7 p hp F]
  refine weighted_cover_le _ ?_ ?_ ho
  · exact map_nodup_of_inj hnd (fun u hu v hv =>
      permMask7_inj p hp u v (by have := hb u hu; omega) (by have := hb v hv; omega))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact permMask7_mem_b7 p hp (hb u hu).1 (hb u hu).2

-- Helper: canonical (a, b) case dispatcher for ALL 9 pairs with 1 <= a < b <= 6 and a + b <= 7
private theorem lambda7_ab_canon_le_157 (G : List Nat) (hndG : G.Nodup)
    (hG_sub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 126) (hG_fb : isFishburnProp G)
    (a b : Nat) (hab : 1 ≤ a ∧ a < b ∧ b ≤ 6 ∧ a + b ≤ 7)
    (hG_nm : ∀ x ∈ G, (∃ z ∈ G, isLt x z = true) → isLt x ((1 <<< b) - 1) = true)
    (hG_nl : ∀ y ∈ G, (∃ x ∈ G, isLt x y = true) → isLt ((1 <<< a) - 1) y = true)
    (hA0_if_1 : a = 1 → ((1 <<< a) - 1) ∈ G)
    (hB0_if_6 : b = 6 → ((1 <<< b) - 1) ∈ G)
    (hT_ne_G : ∃ y ∈ G, isSub ((1 <<< b) - 1) y = true) :
    sumW7 G ≤ 157 := by
  -- For b at most four the cut bound only needs containment of
  -- nonmaximal elements. In particular this covers (2, 4) with 15 in T
  -- and 3 absent from N, including all y incomparable with 15.
  by_cases hb4 : b ≤ 4
  · exact cutB_b1234_le_157 b ⟨by omega, hb4⟩ G hndG hG_sub hG_fb
      (fun x hx hu => (Bool.and_eq_true _ _ |>.mp (hG_nm x hx hu)).2)
  have hcases : (a = 2 ∧ b = 5) ∨ (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 6) := by omega
  let A0 := (1 <<< a) - 1
  let B0 := (1 <<< b) - 1
  have hA0_lt_B0 : isLt A0 B0 = true := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let N := G.filter (fun x => isSub x B0 && !isLt A0 x)
  let M := G.filter (fun m => isLt A0 m && isLt m B0)
  let T := G.filter (fun y => isSub A0 y && !isLt y B0)
  let I := G.filter (fun z => !isSub z B0 && !isSub A0 z)
  have hG_sp : sumW7 G = sumW7 N + sumW7 M + sumW7 T + sumW7 I := by
    have haux : ∀ xs : List Nat,
        sumW7 xs = sumW7 (xs.filter (fun x => isSub x B0 && !isLt A0 x)) +
          sumW7 (xs.filter (fun m => isLt A0 m && isLt m B0)) +
          sumW7 (xs.filter (fun y => isSub A0 y && !isLt y B0)) +
          sumW7 (xs.filter (fun z => !isSub z B0 && !isSub A0 z)) := by
      intro xs; induction xs with
      | nil => simp [sumW7]
      | cons x rs ih =>
        have hsub_AB : isSub A0 B0 = true := (Bool.and_eq_true _ _ |>.mp hA0_lt_B0).2
        by_cases hxb : isSub x B0 = true
        · by_cases hax : isLt A0 x = true
          · by_cases hbx : x = B0
            · subst hbx
              have hnl : isLt B0 B0 = false := by simp [isLt]
              simp only [sumW7, List.filter_cons, hxb, hax, hsub_AB, hnl,
                Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_false, ite_true]
              omega
            · have hxltB : isLt x B0 = true := by simp [isLt, hbx, hxb]
              have has : isSub A0 x = true := (Bool.and_eq_true _ _ |>.mp hax).2
              simp only [sumW7, List.filter_cons, hxb, hax, hxltB, has,
                Bool.and_true, Bool.and_false, Bool.not_true,
                Bool.false_eq_true, ite_false, ite_true]
              omega
          · have hax_f : isLt A0 x = false := by cases h : isLt A0 x <;> simp_all
            have hnl_B : ¬(isSub A0 x = true ∧ isLt x B0 = false) := by
              rintro ⟨has, hnb⟩
              have hx_eq_B : x = B0 := by
                by_cases he : x = B0; exact he
                exfalso; simp [isLt, he, hxb] at hnb
              subst hx_eq_B; rw [hA0_lt_B0] at hax_f; cases hax_f
            cases has : isSub A0 x
            · simp only [sumW7, List.filter_cons, hxb, hax_f, has,
                Bool.and_true, Bool.false_and, Bool.not_false, Bool.not_true,
                Bool.false_eq_true, ite_false, ite_true]
              omega
            · have hxltB : isLt x B0 = true := by
                cases h : isLt x B0
                · exfalso; exact hnl_B ⟨has, h⟩
                · rfl
              simp only [sumW7, List.filter_cons, hxb, hax_f, has, hxltB,
                Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_false, ite_true]
              omega
        · have hxb_f : isSub x B0 = false := by cases h : isSub x B0 <;> simp_all
          have hxltB_f : isLt x B0 = false := by simp [isLt, hxb_f]
          cases has : isSub A0 x
          · simp only [sumW7, List.filter_cons, hxb_f, hxltB_f, has,
              Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_false,
              Bool.false_eq_true, ite_false, ite_true]
            omega
          · simp only [sumW7, List.filter_cons, hxb_f, hxltB_f, has,
              Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ite_false, ite_true]
            omega
    exact haux G
  rw [hG_sp]
  -- Structural facts on N, M, T, I
  have hndN : N.Nodup := hndG.filter _
  have hndM : M.Nodup := hndG.filter _
  have hndT : T.Nodup := hndG.filter _
  have hndI : I.Nodup := hndG.filter _
  have hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z := fun x hx z hz he => by
    subst he
    have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx).2).1
    have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2).1
    rw [h1] at h2; cases h2
  have hdisjTI : ∀ y ∈ T, ∀ z ∈ I, y ≠ z := fun y hy z hz he => by
    subst he
    have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).1
    have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2).2
    rw [h1] at h2; cases h2
  have hndNI : (N ++ I).Nodup := List.nodup_append.mpr ⟨hndN, hndI, hdisjNI⟩
  have hI_iso : ∀ z ∈ I, ∀ w ∈ G, w ≠ z → isComp z w = false := fun z hz => by
    have ⟨hzG, hcond⟩ := List.mem_filter.mp hz
    have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hcond
    exact isolated_outside G A0 B0 hG_nm hG_nl hzG (by simpa using h1) (by simpa using h2)
  have hN_ac : isAntichainProp N := fun u hu v hv huv => by
    have ⟨huG, huc⟩ := List.mem_filter.mp hu; have ⟨hvG, hvc⟩ := List.mem_filter.mp hv
    have ⟨_, hnAu⟩ := Bool.and_eq_true _ _ |>.mp huc
    have ⟨_, hnAv⟩ := Bool.and_eq_true _ _ |>.mp hvc
    cases hc : isComp u v; rfl
    exfalso; simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with h | h
    · have hgt := hG_nl v hvG ⟨u, huG, by simp [isLt, huv, h]⟩; rw [hgt] at hnAv; cases hnAv
    · have hgt := hG_nl u huG ⟨v, hvG, by simp [isLt, huv.symm, h]⟩; rw [hgt] at hnAu; cases hnAu
  have hT_ac : isAntichainProp T := fun u hu v hv huv => by
    have ⟨huG, huc⟩ := List.mem_filter.mp hu; have ⟨hvG, hvc⟩ := List.mem_filter.mp hv
    have ⟨_, hnuB⟩ := Bool.and_eq_true _ _ |>.mp huc
    have ⟨_, hnvB⟩ := Bool.and_eq_true _ _ |>.mp hvc
    cases hc : isComp u v; rfl
    exfalso; simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with h | h
    · have hlt := hG_nm u huG ⟨v, hvG, by simp [isLt, huv, h]⟩; rw [hlt] at hnuB; cases hnuB
    · have hlt := hG_nm v hvG ⟨u, huG, by simp [isLt, huv.symm, h]⟩; rw [hlt] at hnvB; cases hnvB
  have hI_ac : isAntichainProp I := fun u hu v hv huv => hI_iso u hu v (List.mem_filter.mp hv).1 huv.symm
  have hNI_ac : isAntichainProp (N ++ I) := fun u hu v hv huv => by
    rcases List.mem_append.mp hu with h1 | h1 <;> rcases List.mem_append.mp hv with h2 | h2
    · exact hN_ac u h1 v h2 huv
    · rw [isComp_symm]; exact hI_iso v h2 u (List.mem_filter.mp h1).1 huv
    · exact hI_iso u h1 v (List.mem_filter.mp h2).1 huv.symm
    · exact hI_iso u h1 v (List.mem_filter.mp h2).1 huv.symm
  have hTI_ac : isAntichainProp (T ++ I) := fun u hu v hv huv => by
    rcases List.mem_append.mp hu with h1 | h1 <;> rcases List.mem_append.mp hv with h2 | h2
    · exact hT_ac u h1 v h2 huv
    · rw [isComp_symm]; exact hI_iso v h2 u (List.mem_filter.mp h1).1 huv
    · exact hI_iso u h1 v (List.mem_filter.mp h2).1 huv.symm
    · exact hI_iso u h1 v (List.mem_filter.mp h2).1 huv.symm
  have hbN_lt : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x B0 = true := fun x hx => by
    have ⟨hxG, hcond⟩ := List.mem_filter.mp hx
    have ⟨hxb, hnax⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hne : x ≠ B0 := fun e => by subst e; rw [hA0_lt_B0] at hnax; cases hnax
    exact ⟨(hG_sub x hxG).1, (hG_sub x hxG).2, by simp [isLt, hne, hxb]⟩
  have hbM_in : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt A0 m = true ∧ isLt m B0 = true := fun m hm => by
    have ⟨hmG, hcond⟩ := List.mem_filter.mp hm
    have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hcond
    exact ⟨(hG_sub m hmG).1, (hG_sub m hmG).2, h1, h2⟩
  have hbT_sub : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub A0 y = true := fun y hy => by
    have ⟨hyG, hcond⟩ := List.mem_filter.mp hy
    exact ⟨(hG_sub y hyG).1, (hG_sub y hyG).2, (Bool.and_eq_true _ _ |>.mp hcond).1⟩
  have hbT_nlt : ∀ y ∈ T, isLt y B0 = false := fun y hy => by
    simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).2
  have hbI_b : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 := fun z hz => hG_sub z (List.mem_filter.mp hz).1
  have hfbM : isFishburnProp M := fun u hu c hc => by
    rcases hG_fb u (List.mem_filter.mp hu).1 c (List.mem_filter.mp hc).1 with h | h
    · left; intro w hw huw; exact h w (List.mem_filter.mp hw).1 huw
    · right; intro d hd hcd; exact h d (List.mem_filter.mp hd).1 hcd
  have hA0_mem_N : a = 1 → A0 ∈ N := fun ha1 =>
    List.mem_filter.mpr ⟨hA0_if_1 ha1, by
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(Bool.and_eq_true _ _ |>.mp hA0_lt_B0).2, by simp [isLt]⟩⟩
  have hB0_mem_T : b = 6 → B0 ∈ T := fun hb6 =>
    List.mem_filter.mpr ⟨hB0_if_6 hb6, by
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(Bool.and_eq_true _ _ |>.mp hA0_lt_B0).2, by simp [isLt]⟩⟩
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 :=
    fun x hx => ⟨(hbN_lt x hx).1, (hbN_lt x hx).2.1⟩
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 :=
    fun y hy => ⟨(hbT_sub y hy).1, (hbT_sub y hy).2.1⟩
  by_cases h15 : a = 1 ∧ b = 5 ∧ 31 ∉ T
  · obtain ⟨rfl, rfl, h31T⟩ := h15
    have h1N : 1 ∈ N := hA0_mem_N rfl
    -- The witness from the minimal upset contains 31, even if other
    -- members of T are incomparable with 31.
    obtain ⟨y, hyG, hBy⟩ := hT_ne_G
    change isSub 31 y = true at hBy
    have hyT : y ∈ T := by
      have hAy := isSub_trans (by decide : isSub 1 31 = true) hBy
      have hnl : isLt y 31 = false := by
        cases hlt : isLt y 31
        · rfl
        · have ⟨hne, hs⟩ := Bool.and_eq_true _ _ |>.mp hlt
          exact absurd (isSub_antisymm hs hBy) (bne_iff_ne.mp hne)
      exact List.mem_filter.mpr ⟨hyG, (Bool.and_eq_true _ _).mpr
        ⟨hAy, by change (!isLt y 31) = true; simp [hnl]⟩⟩
    by_cases hall : ∀ t ∈ T, isLt 31 t = true
    · exact ab_1_5_B1_not_in_F_le_157 N M T I hndN hndM hndT hndI h1N hbN_lt hbM_in
        (fun t ht => ⟨(hbT t ht).1, (hbT t ht).2, hall t ht⟩)
        hbI_b hN_ac hT_ac hfbM hNI_ac hTI_ac hdisjNI hdisjTI (List.ne_nil_of_mem hyT)
    have hcasesY : y = 63 ∨ y = 95 := by
      have hchk : (List.range' 1 126).all (fun t =>
        !isSub 31 t || decide (t = 31 ∨ t = 63 ∨ t = 95)) = true := by decide
      have ⟨h1, h2⟩ := hG_sub y hyG
      have hr := List.all_eq_true.mp hchk y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩)
      have hne : y ≠ 31 := fun e => h31T (e ▸ hyT)
      simpa [hBy, hne] using hr
    have hT15 : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 126 ∧ isSub 1 t = true ∧ isLt t 31 = false :=
      fun t ht => ⟨(hbT t ht).1, (hbT t ht).2, (hbT_sub t ht).2.2, hbT_nlt t ht⟩
    have hI15 : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub 1 z = false ∧ isLt z 31 = false := by
      intro z hz
      have ⟨hzB, hzA⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2
      have hns : isSub z 31 = false := (Bool.not_eq_true' _).mp hzB
      exact ⟨(hbI_b z hz).1, (hbI_b z hz).2, (Bool.not_eq_true' _).mp hzA, by simp [isLt, hns]⟩
    have hNG : ∀ x ∈ N, x ∈ G := fun x hx => (List.mem_filter.mp hx).1
    have hTG : ∀ t ∈ T, t ∈ G := fun t ht => (List.mem_filter.mp ht).1
    rcases hcasesY with rfl | rfl
    · exact ab_1_5_B1_not_in_F_63_le_157 G N M T I hndN hndM hndT hndI hG_fb
        hNG hTG h1N hyT hbN_lt hbM_in hT15 hI15 hN_ac hT_ac hfbM hNI_ac hTI_ac hdisjNI hdisjTI
    · exact ab_1_5_B1_not_in_F_95_le_157 G N M T I hndN hndM hndT hndI hG_fb hG_sub
        hNG hTG h1N hyT hbN_lt hbM_in hT15 hI15 hN_ac hT_ac hfbM hNI_ac hTI_ac hdisjNI hdisjTI
  -- The endpoint lemmas require every y in T to contain B0.
  -- If some y is incomparable with B0, use the weighted chain cover.
  by_cases hall : ∀ y ∈ T, isSub B0 y = true
  · have hcone : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub B0 y = true :=
      fun y hy => ⟨(hbT y hy).1, (hbT y hy).2, hall y hy⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab_2_5_le_157 N M T I hndM hndT hndNI hbN hbM_in hcone hbI_b hfbM hT_ac hNI_ac
    · have h31T : 31 ∈ T := Classical.byContradiction (fun h => h15 ⟨rfl, rfl, h⟩)
      exact ab_1_5_of_B1_in_T_le_157 N M T I hndM hndT hndNI h31T hbN hbM_in
        hcone hbI_b hfbM hT_ac hNI_ac
    · exact ab_1_6_with_A1_B1_le_157 G N M T I hndN hndM hndT hndI hG_fb
        (fun x hx => (List.mem_filter.mp hx).1) (fun m hm => (List.mem_filter.mp hm).1)
        (hA0_mem_N rfl) (hB0_mem_T rfl) hbN_lt hbM_in hcone hbI_b
        hN_ac hT_ac hI_ac hNI_ac hTI_ac hdisjNI hdisjTI
  · rw [← hG_sp]
    exact fishburn_cover_le_157 G hndG hG_sub hG_fb

theorem lambda7_le_157 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126) (hfb : isFishburnProp F) :
    sumW7 F ≤ 157 := by
  by_cases hnon : ∃ x ∈ F, ∃ y ∈ F, isLt x y = true
  · -- Height >= 2: find minimal nonempty strict upset U_1 and dual D_1
    obtain ⟨x1, hx1F, ⟨y0, hy0F, hx1y0⟩, hU1_min⟩ := exists_min_nonempty_upset F hfb hnon
    let U1 := F.filter (fun y => isLt x1 y)
    have hU1_ne : U1 ≠ [] := fun he => by
      have : y0 ∈ U1 := List.mem_filter.mpr ⟨hy0F, hx1y0⟩
      rw [he] at this; cases this
    let B1 := andAll U1
    have hnm_sub_B1 : ∀ c ∈ F, (∃ z ∈ F, isLt c z = true) → isSub c B1 = true := fun c hcF hcU =>
      isSub_andAll U1 c (fun y hy =>
        (Bool.and_eq_true _ _ |>.mp (hU1_min c hcF hcU y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)).2) hU1_ne
    have hB1_b : 1 ≤ B1 ∧ B1 ≤ 126 := by
      have hsub_y0 := andAll_isSub_mem U1 (List.mem_filter.mpr ⟨hy0F, hx1y0⟩ : y0 ∈ U1)
      have hle_y0 : B1 ≤ y0 := by
        have := (isSub_iff_and B1 y0).mp hsub_y0; have := Nat.and_le_right (n := B1) (m := y0); omega
      have hge_x1 : x1 ≤ B1 := by
        have := (isSub_iff_and x1 B1).mp (hnm_sub_B1 x1 hx1F ⟨y0, hy0F, hx1y0⟩)
        have := Nat.and_le_right (n := x1) (m := B1); omega
      exact ⟨by have := (hsub x1 hx1F).1; omega, by have := (hsub y0 hy0F).2; omega⟩
    -- Dual: find minimal nonempty strict downset D_1 in compMask7 F
    let Fc := F.map compMask7
    have hFc_fb := isFishburnProp_compMask7 F (fun x hx => by have := (hsub x hx).2; omega) hfb
    have hFc_non : ∃ x ∈ Fc, ∃ y ∈ Fc, isLt x y = true :=
      ⟨compMask7 y0, List.mem_map_of_mem hy0F, compMask7 x1, List.mem_map_of_mem hx1F, by
        rw [compMask7_isLt y0 x1 (by have := (hsub y0 hy0F).2; omega) (by have := (hsub x1 hx1F).2; omega)]; exact hx1y0⟩
    obtain ⟨yc1, hyc1F, ⟨xc0, hxc0F, hyc1xc0⟩, hD1_min⟩ := exists_min_nonempty_upset Fc hFc_fb hFc_non
    obtain ⟨y1, hy1F, rfl⟩ := List.mem_map.mp hyc1F
    obtain ⟨x0, hx0F, rfl⟩ := List.mem_map.mp hxc0F
    have hx0y1 : isLt x0 y1 = true := by
      rwa [compMask7_isLt y1 x0 (by have := (hsub y1 hy1F).2; omega) (by have := (hsub x0 hx0F).2; omega)] at hyc1xc0
    let D1 := F.filter (fun x => isLt x y1)
    let A1 := orAll D1
    have hA1_sub_nl : ∀ d ∈ F, (∃ x ∈ F, isLt x d = true) → isSub A1 d = true := fun d hdF ⟨xd, hxdF, hxdd⟩ =>
      orAll_isSub D1 d (fun x hx => by
        have hx' := List.mem_filter.mp hx
        have hlt_c : isLt (compMask7 y1) (compMask7 x) = true := by
          rw [compMask7_isLt y1 x (by have := (hsub y1 hy1F).2; omega) (by have := (hsub x hx'.1).2; omega)]; exact hx'.2
        have hdc := hD1_min (compMask7 d) (List.mem_map_of_mem hdF)
          ⟨compMask7 xd, List.mem_map_of_mem hxdF, by
            rw [compMask7_isLt d xd (by have := (hsub d hdF).2; omega) (by have := (hsub xd hxdF).2; omega)]; exact hxdd⟩
          (compMask7 x) (List.mem_map_of_mem hx'.1) hlt_c
        rw [compMask7_isLt d x (by have := (hsub d hdF).2; omega) (by have := (hsub x hx'.1).2; omega)] at hdc
        exact (Bool.and_eq_true _ _ |>.mp hdc).2)
    have hA1_b : 1 ≤ A1 ∧ A1 ≤ 126 := by
      have hge_x0 : x0 ≤ A1 := by
        have := (isSub_iff_and x0 A1).mp (mem_isSub_orAll D1 (List.mem_filter.mpr ⟨hx0F, hx0y1⟩ : x0 ∈ D1))
        have := Nat.and_le_right (n := x0) (m := A1); omega
      have hle_y1 : A1 ≤ y1 := by
        have := (isSub_iff_and A1 y1).mp (hA1_sub_nl y1 hy1F ⟨x0, hx0F, hx0y1⟩)
        have := Nat.and_le_right (n := A1) (m := y1); omega
      exact ⟨by have := (hsub x0 hx0F).1; omega, by have := (hsub y1 hy1F).2; omega⟩
    have hA1_sub_B1 : isSub A1 B1 = true :=
      orAll_isSub D1 B1 (fun x hx => by
        have hx' := List.mem_filter.mp hx
        exact hnm_sub_B1 x hx'.1 ⟨y1, hy1F, hx'.2⟩)
    -- Cut-vertex short-circuit: if B1 in F has strict upper, done!
    by_cases hcutB : B1 ∈ F ∧ ∃ y ∈ F, isLt B1 y = true
    · exact lambda7_cutB_le_157 F hnd hsub hfb B1 hcutB.2.choose hcutB.1 hcutB.2.choose_spec.1 hcutB.2.choose_spec.2 hnm_sub_B1
    · -- Dual cut-vertex short-circuit: if A1 in F has strict lower, flip via compMask7!
      by_cases hcutA : A1 ∈ F ∧ ∃ x ∈ F, isLt x A1 = true
      · have hFc_nd : Fc.Nodup := map_nodup_of_inj hnd (fun u hu v hv he => by
          have := congrArg compMask7 he
          rwa [compMask7_invol u (by have := (hsub u hu).2; omega), compMask7_invol v (by have := (hsub v hv).2; omega)] at this)
        have hFc_sub : ∀ x ∈ Fc, 1 ≤ x ∧ x ≤ 126 := fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact compMask7_mem_b7 (hsub u hu)
        have hres := lambda7_cutB_le_157 Fc hFc_nd hFc_sub hFc_fb (compMask7 A1) (compMask7 hcutA.2.choose)
          (List.mem_map_of_mem hcutA.1) (List.mem_map_of_mem hcutA.2.choose_spec.1)
          (by rw [compMask7_isLt A1 _ (by omega) (by have := (hsub _ hcutA.2.choose_spec.1).2; omega)]; exact hcutA.2.choose_spec.2)
          (fun c hc ⟨z, hz, hcz⟩ => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
            rw [compMask7_isLt u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega)] at hcz
            rw [compMask7_isSub u A1 (by have := (hsub u hu).2; omega) (by omega)]
            exact hA1_sub_nl u hu ⟨v, hv, hcz⟩)
        rwa [sumW7_map_compMask7 F (fun x hx => by have := (hsub x hx).2; omega)] at hres
      · -- Now: if B1 in F then B1 is maximal; if A1 in F then A1 is minimal!
        -- Therefore: every non-maximal x in F satisfies isLt x B1 = true,
        --            and every non-minimal y in F satisfies isLt A1 y = true!
        have hnm_lt_B1 : ∀ x ∈ F, (∃ z ∈ F, isLt x z = true) → isLt x B1 = true := fun x hxF hxU => by
          have hsb := hnm_sub_B1 x hxF hxU
          have hne : x ≠ B1 := fun e => by subst e; exact hcutB ⟨hxF, hxU⟩
          simp [isLt, hsb, hne]
        have hnl_gt_A1 : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true := fun y hyF hyL => by
          have hsa := hA1_sub_nl y hyF hyL
          have hne : A1 ≠ y := fun e => by subst e; exact hcutA ⟨hyF, hyL⟩
          simp [isLt, hsa, hne]
        by_cases hAB_eq : A1 = B1
        · -- Case A1 = B1: height <= 2 with canonical separator s = popCount7 A1!
          rw [← hAB_eq] at hnm_lt_B1
          let s := popCount7 A1
          have hs_b : 1 ≤ s ∧ s ≤ 6 := by
            have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 6)) = true := by decide
            exact decide_eq_true_eq.mp (List.all_eq_true.mp hc A1 (List.mem_range'.mpr ⟨A1 - 1, by omega, by omega⟩))
          let N := F.filter (fun x => isLt x A1)
          let T := F.filter (fun y => isSub A1 y)
          let I := F.filter (fun z => !isLt z A1 && !isSub A1 z)
          have hsp : sumW7 F = sumW7 N + sumW7 T + sumW7 I := by
            have h1 := sumW7_filter_split F (fun x => isLt x A1)
            have h2 := sumW7_filter_split (F.filter (fun x => !isLt x A1)) (fun y => isSub A1 y)
            have hT_eq : (F.filter (fun x => !isLt x A1)).filter (fun y => isSub A1 y) = T := by
              rw [List.filter_filter]; apply List.filter_congr; intro y _
              cases hs : isSub A1 y
              · simp
              · have hnl : isLt y A1 = false := by
                  cases hl : isLt y A1
                  · rfl
                  · exfalso; have := (Bool.and_eq_true _ _ |>.mp hl)
                    exact (bne_iff_ne.mp this.1) (isSub_antisymm this.2 hs)
                simp [hnl]
            have hI_eq : (F.filter (fun x => !isLt x A1)).filter (fun y => !isSub A1 y) = I := by
              rw [List.filter_filter]; apply List.filter_congr; intro z _
              simp [Bool.and_comm]
            change sumW7 N + sumW7 (F.filter (fun x => !isLt x A1)) = sumW7 F at h1
            rw [hT_eq, hI_eq] at h2; omega
          have hN_ac : isAntichainProp N := fun a ha b hb hab => by
            have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
            cases hc : isComp a b; rfl
            exfalso; simp only [isComp, Bool.or_eq_true] at hc
            rcases hc with hab' | hba'
            · have := hnl_gt_A1 b hb'.1 ⟨a, ha'.1, by simp [isLt, hab, hab']⟩
              have := (Bool.and_eq_true _ _ |>.mp this).2
              have := (Bool.and_eq_true _ _ |>.mp hb'.2)
              exact (bne_iff_ne.mp this.1) (isSub_antisymm this.2 ‹_›)
            · have := hnl_gt_A1 a ha'.1 ⟨b, hb'.1, by simp [isLt, hab.symm, hba']⟩
              have := (Bool.and_eq_true _ _ |>.mp this).2
              have := (Bool.and_eq_true _ _ |>.mp ha'.2)
              exact (bne_iff_ne.mp this.1) (isSub_antisymm this.2 ‹_›)
          have hT_ac : isAntichainProp T := fun a ha b hb hab => by
            have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
            cases hc : isComp a b; rfl
            exfalso; simp only [isComp, Bool.or_eq_true] at hc
            rcases hc with hab' | hba'
            · have := hnm_lt_B1 a ha'.1 ⟨b, hb'.1, by simp [isLt, hab, hab']⟩
              have := (Bool.and_eq_true _ _ |>.mp this)
              exact (bne_iff_ne.mp this.1) (isSub_antisymm this.2 ha'.2)
            · have := hnm_lt_B1 b hb'.1 ⟨a, ha'.1, by simp [isLt, hab.symm, hba']⟩
              have := (Bool.and_eq_true _ _ |>.mp this)
              exact (bne_iff_ne.mp this.1) (isSub_antisymm this.2 hb'.2)
          have hI_iso : ∀ z ∈ I, ∀ w ∈ F, w ≠ z → isComp z w = false := fun z hz => by
            have hz' := List.mem_filter.mp hz
            have h1 := Bool.and_eq_true _ _ |>.mp hz'.2
            have hna : isSub A1 z = false := by simpa using h1.2
            have hnb : isSub z A1 = false := by
              cases hs : isSub z A1; rfl
              have hne : z ≠ A1 := fun e => by subst e; simp [isSub_refl] at hna
              have : isLt z A1 = true := by simp [isLt, hne, hs]
              rw [this] at h1; cases h1.1
            exact isolated_outside F A1 A1 hnm_lt_B1 hnl_gt_A1 hz'.1 hnb hna
          have hNI_ac : isAntichainProp (N ++ I) := fun a ha b hb hab => by
            rcases List.mem_append.mp ha with h1 | h1 <;> rcases List.mem_append.mp hb with h2 | h2
            · exact hN_ac a h1 b h2 hab
            · rw [isComp_symm]; exact hI_iso b h2 a (List.mem_filter.mp h1).1 hab
            · exact hI_iso a h1 b (List.mem_filter.mp h2).1 hab.symm
            · exact hI_iso a h1 b (List.mem_filter.mp h2).1 hab.symm
          have hTI_ac : isAntichainProp (T ++ I) := fun a ha b hb hab => by
            rcases List.mem_append.mp ha with h1 | h1 <;> rcases List.mem_append.mp hb with h2 | h2
            · exact hT_ac a h1 b h2 hab
            · rw [isComp_symm]; exact hI_iso b h2 a (List.mem_filter.mp h1).1 hab
            · exact hI_iso a h1 b (List.mem_filter.mp h2).1 hab.symm
            · exact hI_iso a h1 b (List.mem_filter.mp h2).1 hab.symm
          have hndN : N.Nodup := hnd.filter _; have hndT : T.Nodup := hnd.filter _
          have hndNI : (N ++ I).Nodup := List.nodup_append.mpr ⟨hndN, hnd.filter _, fun a ha b hb he => by
            subst he; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb).2).1
            rw [(List.mem_filter.mp ha).2] at h1; cases h1⟩
          have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hnd.filter _, fun a ha b hb he => by
            subst he; have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb).2).2
            rw [(List.mem_filter.mp ha).2] at h1; cases h1⟩
          by_cases hs6 : s = 6
          · have hT15 : sumW7 T ≤ 15 := by
              have hmem : ∀ y ∈ T, y ∈ ([A1] : List Nat) := fun y hy => by
                by_cases he : y = A1
                · simp [he]
                · exfalso
                  have hsub_y : isSub A1 y = true := (List.mem_filter.mp hy).2
                  have hlt_y : isLt A1 y = true := by simp [isLt, Ne.symm he, hsub_y]
                  have hpc_lt := popCount7_lt_of_isLt hA1_b.2 (hsub y (List.mem_filter.mp hy).1).2 hlt_y
                  have hpc_le6 := (popCount7_bounds (hsub y (List.mem_filter.mp hy).1).1 (hsub y (List.mem_filter.mp hy).1).2).2
                  have h6 : popCount7 A1 = 6 := hs6
                  omega
              have hw15 : sumW7 [A1] = 15 := by
                change (match popCount7 A1 with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0) + 0 = 15
                have h6 : popCount7 A1 = 6 := hs6
                rw [h6]; rfl
              exact Nat.le_trans (sumW7_sublist_le T [A1] hndT hmem) (Nat.le_of_eq hw15)
            have := height2_of_T_le_52 N T I hndNI (fun x hx => hsub x (List.mem_filter.mp hx).1)
              (fun z hz => hsub z (List.mem_filter.mp hz).1) hNI_ac (by omega)
            omega
          · have hpc_lt6 : popCount7 A1 < 6 := by
              have hle6 := (popCount7_bounds hA1_b.1 hA1_b.2).2; omega
            have hmiss_bit : ∃ k < 7, A1.testBit k = false := by
              cases h : (List.range 7).any (fun k => !A1.testBit k)
              · exfalso
                have hall : ∀ k < 7, A1.testBit k = true := fun k hk => by
                  have hf := List.any_eq_false.mp h k (List.mem_range.mpr hk)
                  simpa using hf
                have hlen7 : ((List.range 7).filter (fun i => A1.testBit i)).length = 7 := by
                  have : (List.range 7).filter (fun i => A1.testBit i) = List.range 7 :=
                    List.filter_eq_self.mpr (fun k hk => hall k (List.mem_range.mp hk))
                  rw [this, List.length_range]
                rw [popCount7_eq_filter_len, hlen7] at hpc_lt6; omega
              · obtain ⟨k, hk, hkf⟩ := List.any_eq_true.mp h
                exact ⟨k, List.mem_range.mp hk, by simpa using hkf⟩
            obtain ⟨k0, hk0, hA1_f⟩ := hmiss_bit
            let w := A1 ||| (1 <<< k0)
            have hw_lt : isLt A1 w = true := by
              have hsub_w : isSub A1 w = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
                rw [Nat.testBit_and, Nat.testBit_or]
                cases A1.testBit k <;> simp
              have hne_w : A1 ≠ w := fun e => by
                have := congrArg (fun z => z.testBit k0) e
                rw [hA1_f, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft] at this
                simp at this
              simp [isLt, hsub_w, hne_w]
            have hw_b : 1 ≤ w ∧ w ≤ 126 := by
              have hw_ge : A1 ≤ w := by
                have := (isSub_iff_and A1 w).mp (Bool.and_eq_true _ _ |>.mp hw_lt).2
                have := Nat.and_le_right (n := A1) (m := w); omega
              have hw_lt128 : w < 128 := by
                have h1 : A1 < 2 ^ 7 := by omega
                have h2 : 1 <<< k0 < 2 ^ 7 := by
                  rw [Nat.shiftLeft_eq, Nat.one_mul]
                  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk0
                exact Nat.or_lt_two_pow h1 h2
              have hw_ne127 : w ≠ 127 := fun e => by
                have hpc_w : popCount7 w = popCount7 A1 + 1 := by
                  rw [popCount7_eq_filter_len w, popCount7_eq_filter_len A1]
                  have hsub1 : ∀ i ∈ (List.range 7).filter (fun i => A1.testBit i),
                      i ∈ ((List.range 7).filter (fun i => w.testBit i)).erase k0 := fun i hi => by
                    have ⟨hri, hbi⟩ := List.mem_filter.mp hi
                    exact (List.mem_erase_of_ne (fun (e' : i = k0) => by rw [e', hA1_f] at hbi; cases hbi)).mpr
                      (List.mem_filter.mpr ⟨hri, by simp [w, Nat.testBit_or, hbi]⟩)
                  have hsub2 : ∀ i ∈ ((List.range 7).filter (fun i => w.testBit i)).erase k0,
                      i ∈ (List.range 7).filter (fun i => A1.testBit i) := fun i hi => by
                    have hnd_f : ((List.range 7).filter (fun i => w.testBit i)).Nodup :=
                      (List.nodup_range (n := 7)).filter _
                    have hne : i ≠ k0 := fun e => by subst e; exact (List.Nodup.mem_erase_iff hnd_f).mp hi |>.1 rfl
                    have ⟨hri, hwi⟩ := List.mem_filter.mp (List.mem_of_mem_erase hi)
                    refine List.mem_filter.mpr ⟨hri, ?_⟩
                    simp only [w, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft] at hwi
                    have : (i == k0) = false := beq_false_of_ne hne
                    simpa [this] using hwi
                  have hl1 := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) hsub1
                  have hl2 := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _ |>.erase _) hsub2
                  have hk0m : k0 ∈ (List.range 7).filter (fun i => w.testBit i) :=
                    List.mem_filter.mpr ⟨List.mem_range.mpr hk0, by simp [w, Nat.testBit_or]⟩
                  have her := List.length_erase_of_mem hk0m
                  have hpos := List.length_pos_of_mem hk0m; omega
                rw [e] at hpc_w
                have h127 : popCount7 127 = 7 := by decide
                omega
              exact ⟨by omega, by omega⟩
            let p := canonPerm7 A1 w
            have ⟨hp, hpA, _⟩ := canonPerm7_isPerm7_and_maps A1 w hA1_b hw_b hw_lt
            have hres := height2_eq_sep_canon_le_150 s hs_b
              (N.map (permMask7 p)) (T.map (permMask7 p)) (I.map (permMask7 p))
              (map_nodup_of_inj hndN (fun u hu v hv he => permMask7_inj p hp u v (by have := (hsub u (List.mem_filter.mp hu).1).2; omega) (by have := (hsub v (List.mem_filter.mp hv).1).2; omega) he))
              (map_nodup_of_inj hndT (fun u hu v hv he => permMask7_inj p hp u v (by have := (hsub u (List.mem_filter.mp hu).1).2; omega) (by have := (hsub v (List.mem_filter.mp hv).1).2; omega) he))
              (by rw [← List.map_append]; exact map_nodup_of_inj hndNI (fun u hu v hv he => permMask7_inj p hp u v (by rcases List.mem_append.mp hu with h|h <;> (have := (hsub u (List.mem_filter.mp h).1).2; omega)) (by rcases List.mem_append.mp hv with h|h <;> (have := (hsub v (List.mem_filter.mp h).1).2; omega)) he))
              (by rw [← List.map_append]; exact map_nodup_of_inj hndTI (fun u hu v hv he => permMask7_inj p hp u v (by rcases List.mem_append.mp hu with h|h <;> (have := (hsub u (List.mem_filter.mp h).1).2; omega)) (by rcases List.mem_append.mp hv with h|h <;> (have := (hsub v (List.mem_filter.mp h).1).2; omega)) he))
              (fun x hx => by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                have hb := permMask7_mem_b7 p hp (hsub u (List.mem_filter.mp hu).1).1 (hsub u (List.mem_filter.mp hu).1).2
                have hlt' : isLt (permMask7 p u) ((1 <<< s) - 1) = true := by
                  rw [← hpA, permMask7_isLt p hp u A1 (by have := (hsub u (List.mem_filter.mp hu).1).2; omega) (by omega)]
                  exact (List.mem_filter.mp hu).2
                have := (isSub_iff_and (permMask7 p u) ((1 <<< s) - 1)).mp (Bool.and_eq_true _ _ |>.mp hlt').2
                have := Nat.and_le_right (n := permMask7 p u) (m := (1 <<< s) - 1)
                have := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt').1
                exact ⟨hb.1, by omega, hb.2⟩)
              (fun y hy => by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
                have hb := permMask7_mem_b7 p hp (hsub u (List.mem_filter.mp hu).1).1 (hsub u (List.mem_filter.mp hu).1).2
                refine ⟨hb.1, hb.2, ?_⟩
                rw [← hpA, permMask7_isSub p hp A1 u (by omega) (by have := (hsub u (List.mem_filter.mp hu).1).2; omega)]
                exact (List.mem_filter.mp hu).2)
              (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask7_mem_b7 p hp (hsub u (List.mem_filter.mp hu).1).1 (hsub u (List.mem_filter.mp hu).1).2)
              (isAntichainProp_perm7 p hp N (fun u hu => by have := (hsub u (List.mem_filter.mp hu).1).2; omega) hN_ac)
              (isAntichainProp_perm7 p hp T (fun u hu => by have := (hsub u (List.mem_filter.mp hu).1).2; omega) hT_ac)
              (by rw [← List.map_append]; exact isAntichainProp_perm7 p hp (N ++ I) (fun u hu => by rcases List.mem_append.mp hu with h|h <;> (have := (hsub u (List.mem_filter.mp h).1).2; omega)) hNI_ac)
              (by rw [← List.map_append]; exact isAntichainProp_perm7 p hp (T ++ I) (fun u hu => by rcases List.mem_append.mp hu with h|h <;> (have := (hsub u (List.mem_filter.mp h).1).2; omega)) hTI_ac)
            rw [sumW7_map_permMask7 p hp N, sumW7_map_permMask7 p hp T, sumW7_map_permMask7 p hp I] at hres
            omega
        · -- Case A1 < B1: canonical (a, b) with 1 <= a < b <= 6!
          have hAB_lt : isLt A1 B1 = true := by simp [isLt, hAB_eq, hA1_sub_B1]
          let p := canonPerm7 A1 B1
          have ⟨hp, hpA, hpB⟩ := canonPerm7_isPerm7_and_maps A1 B1 hA1_b hB1_b hAB_lt
          let a := popCount7 A1
          let b := popCount7 B1
          have hab_b : 1 ≤ a ∧ a < b ∧ b ≤ 6 :=
            ⟨(popCount7_bounds hA1_b.1 hA1_b.2).1,
             popCount7_lt_of_isLt hA1_b.2 hB1_b.2 hAB_lt,
             (popCount7_bounds hB1_b.1 hB1_b.2).2⟩
          let G := F.map (permMask7 p)
          have hG_nd := map_nodup_of_inj hnd (fun u hu v hv he =>
            permMask7_inj p hp u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega) he)
          have hG_sub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 126 := fun x hx => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact permMask7_mem_b7 p hp (hsub u hu).1 (hsub u hu).2
          have hG_fb := isFishburnProp_perm7 p hp F (fun u hu => by have := (hsub u hu).2; omega) hfb
          have hG_sum : sumW7 G = sumW7 F := sumW7_map_permMask7 p hp F
          rw [← hG_sum]
          let A0 := (1 <<< a) - 1
          let B0 := (1 <<< b) - 1
          have hG_nm : ∀ x ∈ G, (∃ z ∈ G, isLt x z = true) → isLt x B0 = true := fun x hx ⟨z, hz, hxz⟩ => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
            rw [permMask7_isLt p hp u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega)] at hxz
            rw [show B0 = permMask7 p B1 from hpB.symm, permMask7_isLt p hp u B1 (by have := (hsub u hu).2; omega) (by omega)]
            exact hnm_lt_B1 u hu ⟨v, hv, hxz⟩
          have hG_nl : ∀ y ∈ G, (∃ x ∈ G, isLt x y = true) → isLt A0 y = true := fun y hy ⟨x, hx, hxy⟩ => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
            rw [permMask7_isLt p hp v u (by have := (hsub v hv).2; omega) (by have := (hsub u hu).2; omega)] at hxy
            rw [show A0 = permMask7 p A1 from hpA.symm, permMask7_isLt p hp A1 u (by omega) (by have := (hsub u hu).2; omega)]
            exact hnl_gt_A1 u hu ⟨v, hv, hxy⟩
          have hG_mem_of_A1 : a = 1 → A0 ∈ G := fun ha1 => by
            have hx0_sub := mem_isSub_orAll D1 (List.mem_filter.mpr ⟨hx0F, hx0y1⟩ : x0 ∈ D1)
            have hx0_eq : x0 = A1 := by
              by_cases he : x0 = A1; exact he
              exfalso
              have hlt := popCount7_lt_of_isLt (hsub x0 hx0F).2 hA1_b.2 (by simp [isLt, he, show isSub x0 A1 = true from hx0_sub])
              have hge := (popCount7_bounds (hsub x0 hx0F).1 (hsub x0 hx0F).2).1
              have : popCount7 A1 = 1 := ha1; omega
            rw [show A0 = permMask7 p A1 from hpA.symm, ← hx0_eq]
            exact List.mem_map_of_mem hx0F
          have hG_mem_of_B1 : b = 6 → B0 ∈ G := fun hb6 => by
            have hy0_sub := andAll_isSub_mem U1 (List.mem_filter.mpr ⟨hy0F, hx1y0⟩ : y0 ∈ U1)
            have hy0_eq : y0 = B1 := by
              by_cases he : y0 = B1; exact he
              exfalso
              have hlt := popCount7_lt_of_isLt hB1_b.2 (hsub y0 hy0F).2 (by simp [isLt, Ne.symm he, show isSub B1 y0 = true from hy0_sub])
              have hle := (popCount7_bounds (hsub y0 hy0F).1 (hsub y0 hy0F).2).2
              have : popCount7 B1 = 6 := hb6; omega
            rw [show B0 = permMask7 p B1 from hpB.symm, ← hy0_eq]
            exact List.mem_map_of_mem hy0F
          have hG_T_ne : ∃ y ∈ G, isSub B0 y = true :=
            ⟨permMask7 p y0, List.mem_map_of_mem hy0F, by
              rw [show B0 = permMask7 p B1 from hpB.symm, permMask7_isSub p hp B1 y0 (by omega) (by have := (hsub y0 hy0F).2; omega)]
              exact andAll_isSub_mem U1 (List.mem_filter.mpr ⟨hy0F, hx1y0⟩ : y0 ∈ U1)⟩
          by_cases hsum7 : a + b ≤ 7
          · exact lambda7_ab_canon_le_157 G hG_nd hG_sub hG_fb a b ⟨hab_b.1, hab_b.2.1, hab_b.2.2, hsum7⟩
              hG_nm hG_nl hG_mem_of_A1 hG_mem_of_B1 hG_T_ne
          · -- Dual via compMask7: (a, b) |-> (7 - b, 7 - a) with (7 - b) + (7 - a) <= 6 <= 7!
            let Fc := F.map compMask7
            have hFc_nd : Fc.Nodup := map_nodup_of_inj hnd (fun u hu v hv he => by
              have := congrArg compMask7 he
              rwa [compMask7_invol u (by have := (hsub u hu).2; omega), compMask7_invol v (by have := (hsub v hv).2; omega)] at this)
            have hFc_sub : ∀ x ∈ Fc, 1 ≤ x ∧ x ≤ 126 := fun x hx => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact compMask7_mem_b7 (hsub u hu)
            let cA := compMask7 B1; let cB := compMask7 A1
            have hcA_b := compMask7_mem_b7 hB1_b; have hcB_b := compMask7_mem_b7 hA1_b
            have hcAB_lt : isLt cA cB = true := by
              rw [compMask7_isLt B1 A1 (by omega) (by omega)]; exact hAB_lt
            let q := canonPerm7 cA cB
            have ⟨hq, hqA, hqB⟩ := canonPerm7_isPerm7_and_maps cA cB hcA_b hcB_b hcAB_lt
            let Gc := Fc.map (permMask7 q)
            have hGc_nd := map_nodup_of_inj hFc_nd (fun u hu v hv he =>
              permMask7_inj q hq u v (by have := (hFc_sub u hu).2; omega) (by have := (hFc_sub v hv).2; omega) he)
            have hGc_sub : ∀ x ∈ Gc, 1 ≤ x ∧ x ≤ 126 := fun x hx => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact permMask7_mem_b7 q hq (hFc_sub u hu).1 (hFc_sub u hu).2
            have hGc_fb := isFishburnProp_perm7 q hq Fc (fun u hu => by have := (hFc_sub u hu).2; omega) hFc_fb
            have hGc_sum : sumW7 Gc = sumW7 F := by
              rw [sumW7_map_permMask7 q hq Fc, sumW7_map_compMask7 F (fun u hu => by have := (hsub u hu).2; omega)]
            have hpc_cA : popCount7 cA = 7 - b := compMask7_popCount7 B1 (by omega)
            have hpc_cB : popCount7 cB = 7 - a := compMask7_popCount7 A1 (by omega)
            have hres := lambda7_ab_canon_le_157 Gc hGc_nd hGc_sub hGc_fb (7 - b) (7 - a)
              ⟨by omega, by omega, by omega, by omega⟩
              (fun x hx ⟨z, hz, hxz⟩ => by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
                obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
                rw [permMask7_isLt q hq _ _ (by have := (hFc_sub _ hu).2; omega) (by have := (hFc_sub _ hv).2; omega),
                    compMask7_isLt u0 v0 (by have := (hsub u0 hu0).2; omega) (by have := (hsub v0 hv0).2; omega)] at hxz
                rw [show (1 <<< (7 - a)) - 1 = permMask7 q cB from by rw [← hpc_cB]; exact hqB.symm,
                    permMask7_isLt q hq _ _ (by have := (hFc_sub _ hu).2; omega) (by omega),
                    compMask7_isLt u0 A1 (by have := (hsub u0 hu0).2; omega) (by omega)]
                exact hnl_gt_A1 u0 hu0 ⟨v0, hv0, hxz⟩)
              (fun y hy ⟨x, hx, hxy⟩ => by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
                obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
                rw [permMask7_isLt q hq _ _ (by have := (hFc_sub _ hv).2; omega) (by have := (hFc_sub _ hu).2; omega),
                    compMask7_isLt v0 u0 (by have := (hsub v0 hv0).2; omega) (by have := (hsub u0 hu0).2; omega)] at hxy
                rw [show (1 <<< (7 - b)) - 1 = permMask7 q cA from by rw [← hpc_cA]; exact hqA.symm,
                    permMask7_isLt q hq _ _ (by omega) (by have := (hFc_sub _ hu).2; omega),
                    compMask7_isLt B1 u0 (by omega) (by have := (hsub u0 hu0).2; omega)]
                exact hnm_lt_B1 u0 hu0 ⟨v0, hv0, hxy⟩)
              (fun h1 => by
                have hb6 : b = 6 := by omega
                have hy0_sub := andAll_isSub_mem U1 (List.mem_filter.mpr ⟨hy0F, hx1y0⟩ : y0 ∈ U1)
                have hy0_eq : y0 = B1 := by
                  by_cases he : y0 = B1; exact he
                  exfalso; have hlt := popCount7_lt_of_isLt hB1_b.2 (hsub y0 hy0F).2 (by simp [isLt, Ne.symm he, show isSub B1 y0 = true from hy0_sub])
                  have hle := (popCount7_bounds (hsub y0 hy0F).1 (hsub y0 hy0F).2).2
                  have : popCount7 B1 = 6 := hb6; omega
                rw [show (1 <<< (7 - b)) - 1 = permMask7 q cA from by rw [← hpc_cA]; exact hqA.symm]
                exact List.mem_map_of_mem (show cA ∈ Fc from by
                  change compMask7 B1 ∈ Fc; rw [← hy0_eq]; exact List.mem_map_of_mem hy0F))
              (fun h6 => by
                have ha1 : a = 1 := by omega
                have hx0_sub := mem_isSub_orAll D1 (List.mem_filter.mpr ⟨hx0F, hx0y1⟩ : x0 ∈ D1)
                have hx0_eq : x0 = A1 := by
                  by_cases he : x0 = A1; exact he
                  exfalso; have hlt := popCount7_lt_of_isLt (hsub x0 hx0F).2 hA1_b.2 (by simp [isLt, he, show isSub x0 A1 = true from hx0_sub])
                  have hge := (popCount7_bounds (hsub x0 hx0F).1 (hsub x0 hx0F).2).1
                  have : popCount7 A1 = 1 := ha1; omega
                rw [show (1 <<< (7 - a)) - 1 = permMask7 q cB from by rw [← hpc_cB]; exact hqB.symm]
                exact List.mem_map_of_mem (show cB ∈ Fc from by
                  change compMask7 A1 ∈ Fc; rw [← hx0_eq]; exact List.mem_map_of_mem hx0F))
              ⟨permMask7 q (compMask7 x0), List.mem_map_of_mem (List.mem_map_of_mem hx0F), by
                rw [show (1 <<< (7 - a)) - 1 = permMask7 q cB from by rw [← hpc_cB]; exact hqB.symm,
                    permMask7_isSub q hq cB (compMask7 x0) (by omega) (by have := (compMask7_mem_b7 (hsub x0 hx0F)).2; omega),
                    compMask7_isSub A1 x0 (by omega) (by have := (hsub x0 hx0F).2; omega)]
                exact mem_isSub_orAll D1 (List.mem_filter.mpr ⟨hx0F, hx0y1⟩ : x0 ∈ D1)⟩
            rw [hG_sum, ← hGc_sum]; exact hres
  · -- Height <= 1 (antichain): height1_le_157 gives <= 105 <= 157!
    refine height1_le_157 F hnd hsub (fun a ha b hb hab => ?_)
    cases hc : isComp a b
    · rfl
    · exfalso; simp only [isComp, Bool.or_eq_true] at hc
      rcases hc with h1 | h2
      · exact hnon ⟨a, ha, b, hb, by simp [isLt, hab, h1]⟩
      · exact hnon ⟨b, hb, a, ha, by simp [isLt, hab.symm, h2]⟩

-- ============================================================
-- 6. Final unconditional Ramsey theorems: R_4^*(B | M_2) = 7!
-- ============================================================

theorem r4_star_upper_7_unconditional (color : Nat → Nat)
    (hcol : ∀ x ∈ b7Domain, color x < 4)
    (hfree : ∀ a b c d, a ∈ b7Domain → b ∈ b7Domain → c ∈ b7Domain → d ∈ b7Domain →
      color a = color b → color a = color c → color a = color d →
      isInduced2C2 a b c d = false) : False := by
  let c0 := b7Domain.filter (fun x => color x == 0)
  let c1 := b7Domain.filter (fun x => color x == 1)
  let c2 := b7Domain.filter (fun x => color x == 2)
  let c3 := b7Domain.filter (fun x => color x == 3)
  have hcov : ∀ x ∈ b7Domain, x ∈ c0 ∨ x ∈ c1 ∨ x ∈ c2 ∨ x ∈ c3 := fun x hx => by
    have := hcol x hx
    have h4 : color x = 0 ∨ color x = 1 ∨ color x = 2 ∨ color x = 3 := by omega
    rcases h4 with h | h | h | h
    · left; exact List.mem_filter.mpr ⟨hx, by simp [h]⟩
    · right; left; exact List.mem_filter.mpr ⟨hx, by simp [h]⟩
    · right; right; left; exact List.mem_filter.mpr ⟨hx, by simp [h]⟩
    · right; right; right; exact List.mem_filter.mpr ⟨hx, by simp [h]⟩
  have hfb_c : ∀ k, isFishburnProp (b7Domain.filter (fun x => color x == k)) := fun k a ha c hc => by
    have ha' := List.mem_filter.mp ha; have hc' := List.mem_filter.mp hc
    have hca : color a = k := eq_of_beq ha'.2; have hcc : color c = k := eq_of_beq hc'.2
    by_cases hl : ∀ b ∈ b7Domain.filter (fun x => color x == k), isLt a b = true → isLt c b = true
    · exact Or.inl hl
    · right; intro d hd hcd
      by_cases had : isLt a d = true
      · exact had
      · exfalso
        have : ∃ b ∈ b7Domain.filter (fun x => color x == k), isLt a b = true ∧ isLt c b = false := by
          cases hf : (b7Domain.filter (fun x => color x == k)).all (fun b => !isLt a b || isLt c b)
          · have : (b7Domain.filter (fun x => color x == k)).any (fun b => isLt a b && !isLt c b) = true := by
              cases ha2 : (b7Domain.filter (fun x => color x == k)).any (fun b => isLt a b && !isLt c b)
              · exfalso
                have hall : (b7Domain.filter (fun x => color x == k)).all (fun b => !isLt a b || isLt c b) = true :=
                  List.all_eq_true.mpr (fun b hb => by
                    have hbf := List.any_eq_false.mp ha2 b hb
                    cases h1 : isLt a b <;> cases h2 : isLt c b <;> simp_all)
                rw [hall] at hf; cases hf
              · rfl
            obtain ⟨b, hb, hbf⟩ := List.any_eq_true.mp this
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
            exact ⟨b, hb, hbf.1, hbf.2⟩
          · exfalso; apply hl; intro b hb hab
            have hr := List.all_eq_true.mp hf b hb
            simp [hab] at hr; exact hr
        obtain ⟨b, hb, hab, hcb⟩ := this
        have hb' := List.mem_filter.mp hb; have hd' := List.mem_filter.mp hd
        have hno := hfree a b c d ha'.1 hb'.1 hc'.1 hd'.1
          (hca.trans (eq_of_beq hb'.2).symm) (hca.trans hcc.symm) (hca.trans (eq_of_beq hd'.2).symm)
        have hlt_of_sub_lt : ∀ x y z, isSub x y = true → isLt y z = true → isLt x z = true := fun x y z h1 h2 => by
          have h2' := Bool.and_eq_true _ _ |>.mp h2
          simp only [isLt, Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun e => by subst e; exact (bne_iff_ne.mp h2'.1) (isSub_antisymm h2'.2 h1), isSub_trans h1 h2'.2⟩
        have hlt_of_lt_sub : ∀ x y z, isLt x y = true → isSub y z = true → isLt x z = true := fun x y z h1 h2 => by
          have h1' := Bool.and_eq_true _ _ |>.mp h1
          simp only [isLt, Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun e => by subst e; exact (bne_iff_ne.mp h1'.1) (isSub_antisymm h1'.2 h2), isSub_trans h1'.2 h2⟩
        have hnac_ac : isComp a c = false := by
          cases hc_ac : isComp a c
          · rfl
          · exfalso; simp only [isComp, Bool.or_eq_true] at hc_ac
            rcases hc_ac with hac | hca'
            · exact had (hlt_of_sub_lt a c d hac hcd)
            · have := hlt_of_sub_lt c a b hca' hab; rw [hcb] at this; cases this
        have hnac_ad : isComp a d = false := by
          cases hc_ad : isComp a d
          · rfl
          · exfalso; simp only [isComp, Bool.or_eq_true] at hc_ad
            rcases hc_ad with had' | hda'
            · have hne : a ≠ d := fun e => by
                subst e
                have := hlt_of_sub_lt c a b (Bool.and_eq_true _ _ |>.mp hcd).2 hab
                rw [hcb] at this; cases this
              exact had (by simp [isLt, hne, had'])
            · have := hlt_of_sub_lt c a b (isSub_trans (Bool.and_eq_true _ _ |>.mp hcd).2 hda') hab
              rw [hcb] at this; cases this
        have hnac_bc : isComp b c = false := by
          cases hc_bc : isComp b c
          · rfl
          · exfalso; simp only [isComp, Bool.or_eq_true] at hc_bc
            rcases hc_bc with hbc' | hcb'
            · exact had (hlt_of_lt_sub a c d (hlt_of_lt_sub a b c hab hbc') (Bool.and_eq_true _ _ |>.mp hcd).2)
            · have hne : c ≠ b := fun e => by subst e; exact had (hlt_of_lt_sub a c d hab (Bool.and_eq_true _ _ |>.mp hcd).2)
              have : isLt c b = true := by simp [isLt, hne, hcb']
              rw [hcb] at this; cases this
        have hnac_bd : isComp b d = false := by
          cases hc_bd : isComp b d
          · rfl
          · exfalso; simp only [isComp, Bool.or_eq_true] at hc_bd
            rcases hc_bd with hbd' | hdb'
            · exact had (hlt_of_lt_sub a b d hab hbd')
            · have := hlt_of_lt_sub c d b hcd hdb'
              rw [hcb] at this; cases this
        simp [isInduced2C2, hab, hcd, hnac_ac, hnac_ad, hnac_bc, hnac_bd] at hno
  have hsub_c : ∀ k, ∀ x ∈ b7Domain.filter (fun t => color t == k), 1 ≤ x ∧ x ≤ 126 := fun k x hx => by
    have := List.mem_range'.mp (List.mem_filter.mp hx).1; omega
  exact ramsey_b7_contradiction c0 c1 c2 c3 hcov
    (lambda7_le_157 c0 ((List.nodup_range' (s := 1) (n := 126)).filter _) (hsub_c 0) (hfb_c 0))
    (lambda7_le_157 c1 ((List.nodup_range' (s := 1) (n := 126)).filter _) (hsub_c 1) (hfb_c 1))
    (lambda7_le_157 c2 ((List.nodup_range' (s := 1) (n := 126)).filter _) (hsub_c 2) (hfb_c 2))
    (lambda7_le_157 c3 ((List.nodup_range' (s := 1) (n := 126)).filter _) (hsub_c 3) (hfb_c 3))

/-- Exact unconditional theorem: `R_4^*(B | M_2) = 7`.
    Lower bound: `R4StarLower.r4_star_b6_avoiding` (explicit 4-coloring of `B_6`).
    Upper bound: `r4_star_upper_7_unconditional` (every 4-coloring of `B_7` contains induced `M_2`). -/
theorem r4_star_eq_7 :
    (∃ col : Nat → Nat, (∀ x, 1 ≤ x → x ≤ 62 → col x < 4) ∧
      (∀ a b c d, 1 ≤ a → a ≤ 62 → 1 ≤ b → b ≤ 62 → 1 ≤ c → c ≤ 62 → 1 ≤ d → d ≤ 62 →
        col a = col b → col a = col c → col a = col d → isInduced2C2 a b c d = false)) ∧
    (∀ col : Nat → Nat, (∀ x ∈ b7Domain, col x < 4) →
      ∃ a b c d, a ∈ b7Domain ∧ b ∈ b7Domain ∧ c ∈ b7Domain ∧ d ∈ b7Domain ∧
        col a = col b ∧ col a = col c ∧ col a = col d ∧ isInduced2C2 a b c d = true) := by
  constructor
  · exact ⟨R4StarLowerCert.colorOf,
      fun x hx1 hx2 => by
        have hc : (List.range' 1 62).all (fun t => decide (R4StarLowerCert.colorOf t < 4)) = true := by decide
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)),
      fun a b c d ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 hab hac had => by
        have h := R4StarLowerCert.r4_star_b6_avoiding a b c d ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 hab hac had
        have heq : R4StarLowerCert.isInduced2C2 a b c d = isInduced2C2 a b c d := by
          simp [R4StarLowerCert.isInduced2C2, R4StarLowerCert.isIncomp, R4StarLowerCert.isLt, R4StarLowerCert.isSub,
            isInduced2C2, isComp, isLt, isSub]
        rwa [heq] at h⟩
  · intro col hcol
    by_cases hex : ∃ a b c d, a ∈ b7Domain ∧ b ∈ b7Domain ∧ c ∈ b7Domain ∧ d ∈ b7Domain ∧
        col a = col b ∧ col a = col c ∧ col a = col d ∧ isInduced2C2 a b c d = true
    · exact hex
    · exfalso
      exact r4_star_upper_7_unconditional col hcol (fun a b c d ha hb hc hd hab hac had => by
        cases h : isInduced2C2 a b c d
        · rfl
        · exfalso; exact hex ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, h⟩)

end R4Exact

#print axioms R4Exact.ab_1_6_with_A1_B1_le_157
#print axioms R4Exact.lambda7_cutB_le_157
#print axioms R4Exact.lambda7_le_157
#print axioms R4Exact.r4_star_upper_7_unconditional
#print axioms R4Exact.r4_star_eq_7

/-
  R4Cases.lean - Standalone zero-Mathlib Lean 4.37.1 closure of canonical
  height >= 3 interval cases (a, b) in B_7 toward sumW7 F <= 157:
    - `ab_2_4_le_157`: 35 + 6 + 105 = 146 <= 157 (1-line LYM + maxM_2_4_le_6)
    - `ab_1_3_le_157`: 45 + 10 + 60 = 115 or 35 + 10 + 105 = 150 <= 157
    - `ab_1_5_of_M_le_22`: 105 + 30 + 22 = 157
    - `ab_1_6_of_M_le_37`: 105 + 15 + 37 = 157
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4MaxM

namespace R4Exact

-- ============================================================
-- Helper: antichain in B_7 avoiding a fixed mask S (disjoint bits)
-- ============================================================

private theorem lym_avoid_mask3_le_60 (I : List Nat) (hnd : I.Nodup)
    (hsub : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0)
    (hac : isAntichainProp I) : sumW7 I ≤ 60 := by
  let f : Nat → Nat := fun z => z >>> 3
  have hf_lt : ∀ z, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0 → 1 ≤ f z ∧ f z < (1 <<< 4) ∧ f z ≤ 126 := by
    intro z ⟨h1, h2, hdisj⟩
    have hchk : (List.range 127).all (fun t => if t != 0 && (t &&& 7 == 0) then
      decide (1 ≤ t >>> 3 ∧ t >>> 3 < 16 ∧ t >>> 3 ≤ 126) else true) = true := by decide
    have hres := List.all_eq_true.mp hchk z (List.mem_range.mpr (by omega))
    simpa [f, show z ≠ 0 from by omega, hdisj] using hres
  have hw_f : ∀ z, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0 → w7 (f z) = w7 z := by
    intro z ⟨h1, h2, hdisj⟩
    have hchk : (List.range 127).all (fun t => if t != 0 && (t &&& 7 == 0) then w7 (t >>> 3) == w7 t else true) = true := by decide
    have hres := List.all_eq_true.mp hchk z (List.mem_range.mpr (by omega))
    simpa [f, show z ≠ 0 from by omega, hdisj] using hres
  have hsum_f : ∀ (xs : List Nat), (∀ z ∈ xs, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0) → sumW7 (xs.map f) = sumW7 xs := by
    intro xs; induction xs with
    | nil => intro _; simp [sumW7]
    | cons x rest ih =>
      intro hs; simp only [List.map_cons, sumW7, hw_f x (hs x List.mem_cons_self), ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
  have hlow : ∀ z, (z &&& 7) = 0 → ∀ k < 3, z.testBit k = false := fun z hd k hk => by
    have := congrArg (fun t => t.testBit k) hd
    rw [Nat.testBit_and, Nat.zero_testBit] at this
    have h7 : (7 : Nat).testBit k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    simpa [h7] using this
  have hf_inj : ∀ a b, (a &&& 7) = 0 → (b &&& 7) = 0 → f a = f b → a = b := fun a b ha hb he => by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · rw [hlow a ha k hk, hlow b hb k hk]
    · have := congrArg (fun t => t.testBit (k - 3)) he
      simpa [f, Nat.testBit_shiftRight, show 3 + (k - 3) = k from by omega] using this
  have hnd_f : (I.map f).Nodup := by
    induction I with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2 (fun y hy => hsub y (List.mem_cons_of_mem x hy)) (fun a ha b hb hne => hac a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne)⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact (List.nodup_cons.mp hnd).1 ((hf_inj y x (hsub y (List.mem_cons_of_mem x hy)).2.2 (hsub x List.mem_cons_self).2.2 he) ▸ hy)
  have hac_f : isAntichainProp (I.map f) := fun a ha b hb hne => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have hsub_eq : ∀ s t, (s &&& 7) = 0 → (t &&& 7) = 0 → isSub (f s) (f t) = isSub s t := fun s t hs ht => by
      have hiff : ∀ x y, isSub x y = true ↔ ∀ k, x.testBit k = true → y.testBit k = true := fun x y => by
        rw [isSub_iff_and]; constructor
        · intro h k hx; have := congrArg (fun r => r.testBit k) h; rw [Nat.testBit_and, hx, Bool.true_and] at this; exact this
        · intro h; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; cases hx : x.testBit k; rfl; simp [h k hx]
      cases h1 : isSub (f s) (f t) <;> cases h2 : isSub s t
      · rfl
      · exfalso
        have : isSub (f s) (f t) = true := (hiff _ _).mpr fun k hk => by
          rw [Nat.testBit_shiftRight] at hk ⊢; exact (hiff s t).mp h2 (3 + k) hk
        rw [h1] at this; cases this
      · exfalso
        have : isSub s t = true := (hiff _ _).mpr fun k hk => by
          by_cases hk3 : k < 3
          · rw [hlow s hs k hk3] at hk; cases hk
          · have hfs : (f s).testBit (k - 3) = true := by simpa [f, Nat.testBit_shiftRight, show 3 + (k - 3) = k from by omega] using hk
            have hft := (hiff _ _).mp h1 (k - 3) hfs
            simpa [f, Nat.testBit_shiftRight, show 3 + (k - 3) = k from by omega] using hft
        rw [h2] at this; cases this
      · rfl
    have h := hac u hu v hv (fun e => hne (e ▸ rfl))
    simp only [isComp, hsub_eq u v (hsub u hu).2.2 (hsub v hv).2.2, hsub_eq v u (hsub v hv).2.2 (hsub u hu).2.2]
    exact h
  rw [← hsum_f I hsub]
  exact lym_antichain_bq 4 ⟨by decide, by decide⟩ (I.map f) hnd_f
    (fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hf_lt x (hsub x hx)) hac_f

-- ============================================================
-- Exact (2, 4) with A1 = 3 in N (so {1, 2} excluded from N!)
-- ============================================================

theorem ab_2_4_with_A1_le_157 (N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndTI : (T ++ I).Nodup)
    (hA1N : 3 ∈ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 15 = true)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 3 x = true ∧ isLt x 15 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126) (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacN : isAntichainProp N) (hacTI : isAntichainProp (T ++ I)) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hN35 : sumW7 N ≤ 35 := by
    have hmem : ∀ x ∈ N, x ∈ ([3, 4, 8, 5, 9, 6, 10, 12, 13, 14] : List Nat) := fun x hx => by
      have ⟨hx1, _, hlt15⟩ := hbN x hx
      have hlt : x < 15 := by
        have hand := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hlt15).2
        have hle := Nat.and_le_right (n := x) (m := 15)
        have hne : x ≠ 15 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt15).1
        omega
      have hchk : (List.range 15).all (fun t => if t != 0 && (t == 3 || !isComp t 3) then
        [3, 4, 8, 5, 9, 6, 10, 12, 13, 14].contains t else true) = true := by decide
      have hok : (x == 3 || !isComp x 3) = true := by
        by_cases he : x = 3
        · simp [he]
        · simp [hacN x hx 3 hA1N he]
      have hres := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt)
      simpa [show x ≠ 0 from by omega, hok, List.contains_iff_mem] using hres
    have hcert : maxACW7 [3, 4, 8, 5, 9, 6, 10, 12, 13, 14] 10 0 ≤ 35 := by decide
    exact Nat.le_trans (by simpa using maxACW7_sound 10 [3, 4, 8, 5, 9, 6, 10, 12, 13, 14] N (by decide) hndN hmem hacN 0) hcert
  have hM6 := maxM_2_4_le_6 M hndM hbM
  have hTI := lym_antichain7 (T ++ I) hndTI
    (fun z hz => (List.mem_append.mp hz).elim (hbT z) (hbI z)) hacTI
  rw [sumW7_append] at hTI; omega

-- ============================================================
-- Exact (1, 3) with A1 = 1 in N: 45 + 10 + 60 = 115 or 35 + 10 + 105 = 150 <= 157!
-- ============================================================

theorem ab_1_3_with_A1_B1_le_157 (N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup) (hndTI : (T ++ I).Nodup)
    (hA1N : 1 ∈ N) (hB1T : 7 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 7 = true)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 7 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 7 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacN : isAntichainProp N) (hacT : isAntichainProp T)
    (hacTI : isAntichainProp (T ++ I))
    (hNI_ac : isAntichainProp (N ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hM10 := maxM_1_3_le_10 M hndM hbM
  have hmemN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6] : List Nat) := fun x hx => by
    have ⟨hx1, _, hlt7⟩ := hbN x hx
    have hlt : x < 7 := by
      have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hlt7).2
      have hle := Nat.and_le_right (n := x) (m := 7)
      have hne : x ≠ 7 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt7).1
      omega
    have hok : (x == 1 || !isComp x 1) = true := by
      by_cases he : x = 1; simp [he]; simp [hacN x hx 1 hA1N he]
    have hchk : (List.range 7).all (fun t => if t != 0 && (t == 1 || !isComp t 1) then [1, 2, 4, 6].contains t else true) = true := by decide
    have hres := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt)
    simpa [show x ≠ 0 from by omega, hok, List.contains_iff_mem] using hres
  by_cases hall : 2 ∈ N ∧ 4 ∈ N
  · have hN45 : sumW7 N ≤ 45 := by
      have hmem3 : ∀ x ∈ N, x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
        have hm := hmemN x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl|rfl|rfl|rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exfalso; have := hacN 6 hx 2 hall.1 (by decide); simp [isComp, isSub] at this
      exact Nat.le_trans (sumW7_sublist_le N [1, 2, 4] hndN hmem3) (by decide)
    have hT3 : sumW7 T ≤ 3 := by
      have hmemT : ∀ y ∈ T, y ∈ ([7] : List Nat) := fun y hy => by
        by_cases he : y = 7
        · simp [he]
        · exfalso; have := hacT y hy 7 hB1T he; simp [isComp, (hbT y hy).2.2] at this
      exact Nat.le_trans (sumW7_sublist_le T [7] hndT hmemT) (by decide)
    have hI60 : sumW7 I ≤ 60 := by
      have hsubI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ (z &&& 7) = 0 := fun z hz => by
        refine ⟨(hbI z hz).1, (hbI z hz).2, ?_⟩
        have hbit_zero : ∀ (k : Nat), k < 3 → (1 <<< k) ∈ N → z.testBit k = false := fun k hk hbN' => by
          have hne : z ≠ 1 <<< k := fun e => hdisjNI (1 <<< k) hbN' z hz e.symm
          have hnc : isComp (1 <<< k) z = false := hNI_ac (1 <<< k) (List.mem_append_left _ hbN') z (List.mem_append_right _ hz) (Ne.symm hne)
          have hns : isSub (1 <<< k) z = false := (Bool.or_eq_false_iff.mp hnc).1
          cases hzk : z.testBit k
          · rfl
          · exfalso
            have hsub1 : isSub (1 <<< k) z = true := by
              rw [isSub_iff_and]
              apply Nat.eq_of_testBit_eq; intro r
              rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul]
              by_cases hr : r = k
              · subst hr; simp [hzk]
              · simp [Nat.testBit_two_pow_of_ne (Ne.symm hr)]
            rw [hsub1] at hns; cases hns
        have h0 := hbit_zero 0 (by decide) hA1N
        have h1 := hbit_zero 1 (by decide) hall.1
        have h2 := hbit_zero 2 (by decide) hall.2
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk0 : k = 0; subst hk0; simp [h0]
        by_cases hk1 : k = 1; subst hk1; simp [h1]
        by_cases hk2 : k = 2; subst hk2; simp [h2]
        have h7 : (7 : Nat).testBit k = false :=
          Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 3 ≤ k); omega)
        simp [h7]
      exact lym_avoid_mask3_le_60 I hndI hsubI (fun a ha b hb hne =>
        hNI_ac a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) hne)
    omega
  · have hN35 : sumW7 N ≤ 35 := by
      by_cases h2 : 2 ∈ N
      · have hn4 : 4 ∉ N := fun h4 => hall ⟨h2, h4⟩
        have hmem' : ∀ x ∈ N, x ∈ ([1, 2, 6] : List Nat) := fun x hx => by
          have hm := hmemN x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl|rfl|rfl|rfl
          · left; rfl
          · right; left; rfl
          · exact absurd hx hn4
          · right; right; rfl
        exact Nat.le_trans (sumW7_sublist_le N [1, 2, 6] hndN hmem') (by decide)
      · have hmem' : ∀ x ∈ N, x ∈ ([1, 4, 6] : List Nat) := fun x hx => by
          have hm := hmemN x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl|rfl|rfl|rfl
          · left; rfl
          · exact absurd hx h2
          · right; left; rfl
          · right; right; rfl
        exact Nat.le_trans (sumW7_sublist_le N [1, 4, 6] hndN hmem') (by decide)
    have hTI := lym_antichain7 (T ++ I) hndTI
      (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (hbI z)) hacTI
    rw [sumW7_append] at hTI; omega

-- ============================================================
-- Instant bridge lemmas for (1, 5) and (1, 6)
-- ============================================================

theorem ab_1_5_of_M_le_22 (N M T I : List Nat)
    (hndT : T.Nodup) (hndNI : (N ++ I).Nodup)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 31 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacT : isAntichainProp T) (hacNI : isAntichainProp (N ++ I))
    (hM : sumW7 M ≤ 22) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  have hT := lym_above_bp_le 5 ⟨by decide, by decide⟩ T hndT (by simpa using hbT) hacT
  omega

theorem ab_1_6_of_M_le_37 (N M T I : List Nat)
    (hndT : T.Nodup) (hndNI : (N ++ I).Nodup)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 63 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacT : isAntichainProp T) (hacNI : isAntichainProp (N ++ I))
    (hM : sumW7 M ≤ 37) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  have hT := lym_above_bp_le 6 ⟨by decide, by decide⟩ T hndT (by simpa using hbT) hacT
  omega

-- ============================================================
-- Exact (2, 5): 105 + 12 + 30 = 147 <= 157 (works even without B1 in T!)
-- ============================================================

theorem ab_2_5_le_157 (N M T I : List Nat)
    (hndM : M.Nodup) (hndT : T.Nodup) (hndNI : (N ++ I).Nodup)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 3 x = true ∧ isLt x 31 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 31 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hfbM : isFishburnProp M) (hacT : isAntichainProp T) (hacNI : isAntichainProp (N ++ I)) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  have hM12 := maxM_2_5_le_12 M hndM hbM hfbM
  have hT30 := lym_above_bp_le 5 ⟨by decide, by decide⟩ T hndT (by simpa using hbT) hacT
  omega

-- ============================================================
-- Exact (1, 4) with B1 = 15 in T: 105 + 18 + 3 = 126 <= 157!
-- ============================================================

theorem ab_1_4_of_B1_in_T_le_157 (N M T I : List Nat)
    (hndM : M.Nodup) (hndT : T.Nodup) (hndNI : (N ++ I).Nodup)
    (hB1T : 15 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 15 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 15 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hfbM : isFishburnProp M) (hacT : isAntichainProp T) (hacNI : isAntichainProp (N ++ I)) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  have hM18 := maxM_1_4_le_18 M hndM hbM hfbM
  have hT3 : sumW7 T ≤ 3 := by
    have hmemT : ∀ y ∈ T, y ∈ ([15] : List Nat) := fun y hy => by
      by_cases he : y = 15; simp [he]
      exfalso; have := hacT y hy 15 hB1T he; simp [isComp, (hbT y hy).2.2] at this
    exact Nat.le_trans (sumW7_sublist_le T [15] hndT hmemT) (by decide)
  omega

-- ============================================================
-- Exact (1, 5) with B1 = 31 in T: 105 + 47 + 5 = 157 (only 1 missing triple!)
-- ============================================================

theorem ab_1_5_of_B1_in_T_le_157 (N M T I : List Nat)
    (hndM : M.Nodup) (hndT : T.Nodup) (hndNI : (N ++ I).Nodup)
    (hB1T : 31 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126)
    (hbM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 31 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 31 y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hfbM : isFishburnProp M) (hacT : isAntichainProp T) (hacNI : isAntichainProp (N ++ I)) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  have hT5 : sumW7 T ≤ 5 := by
    have hmemT : ∀ y ∈ T, y ∈ ([31] : List Nat) := fun y hy => by
      by_cases he : y = 31; simp [he]
      exfalso; have := hacT y hy 31 hB1T he; simp [isComp, (hbT y hy).2.2] at this
    exact Nat.le_trans (sumW7_sublist_le T [31] hndT hmemT) (by decide)
  -- M is in ({1}, [5]), 14 elements total weight = 50.
  -- It cannot contain BOTH a 2C_2 witness; specifically [3, 13] and [5, 11] form a 2C_2!
  have hM47 : sumW7 M ≤ 47 := by
    let pool : List Nat := [3, 5, 9, 17, 7, 11, 13, 19, 21, 25, 15, 23, 27, 29]
    have hmemM : ∀ x ∈ M, x ∈ pool := fun x hx => by
      have ⟨_, _, hl, hr⟩ := hbM x hx
      have hlt31 : x < 31 := by
        have hand := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hr).2
        have hle := Nat.and_le_right (n := x) (m := 31)
        have hne : x ≠ 31 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1
        omega
      have hchk : (List.range 31).all (fun t => if isLt 1 t && isLt t 31 then pool.contains t else true) = true := by decide
      have hres := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt31)
      simpa [hl, hr, List.contains_iff_mem] using hres
    -- Any induced-2C_2-free subset of pool omits at least one of {3, 11, 5, 13} (all w >= 3)!
    have hno4 : ¬(3 ∈ M ∧ 11 ∈ M ∧ 5 ∈ M ∧ 13 ∈ M) := fun ⟨h3, h11, h5, h13⟩ => by
      have := isFishburnProp_no_induced2C2 M hfbM 3 h3 11 h11 5 h5 13 h13
      have hpat : isInduced2C2 3 11 5 13 = true := by decide
      rw [hpat] at this; cases this
    have hmiss : ∀ (u : Nat), u ∈ ([3, 11, 5, 13] : List Nat) → u ∉ M → sumW7 M ≤ 47 := fun u hu hnu => by
      have hsub' : ∀ x ∈ M, x ∈ pool.erase u := fun x hx =>
        (List.mem_erase_of_ne (fun (e : x = u) => hnu (e ▸ hx))).mpr (hmemM x hx)
      have hchk : ([3, 11, 5, 13] : List Nat).all (fun t => decide (sumW7 (pool.erase t) ≤ 47)) = true := by decide
      have hle := decide_eq_true_eq.mp (List.all_eq_true.mp hchk u hu)
      exact Nat.le_trans (sumW7_sublist_le M (pool.erase u) hndM hsub') hle
    by_cases h3 : 3 ∈ M
    · by_cases h11 : 11 ∈ M
      · by_cases h5 : 5 ∈ M
        · exact hmiss 13 (by simp) (fun h13 => hno4 ⟨h3, h11, h5, h13⟩)
        · exact hmiss 5 (by simp) h5
      · exact hmiss 11 (by simp) h11
    · exact hmiss 3 (by simp) h3
  omega

end R4Exact

#print axioms R4Exact.ab_2_4_with_A1_le_157
#print axioms R4Exact.ab_1_5_of_M_le_22
#print axioms R4Exact.ab_1_6_of_M_le_37
#print axioms R4Exact.ab_2_5_le_157
#print axioms R4Exact.ab_1_4_of_B1_in_T_le_157
#print axioms R4Exact.ab_1_5_of_B1_in_T_le_157

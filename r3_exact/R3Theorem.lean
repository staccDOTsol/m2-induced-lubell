/-
  R3Theorem.lean - Unconditional standalone zero-Mathlib Lean 4.37.1 proof of:
    1. `lambda6_le_88`: every induced-2C_2-free (Fishburn) family F in B_6 = 1..62
       has total Lubell weight sumW6 F <= 88 (i.e. lambda_6(M_2) = 22/15).
    2. `r3_star_upper_6_unconditional`: every 3-coloring of B_6 has a monochromatic
       induced 2C_2 (R_3^*(B | M_2) <= 6).
    3. `r3_star_eq_6`: combines unconditional lower bound
       (`R3StarLowerCert.b5_three_coloring_avoids_M2`, R_3^*(B | M_2) >= 6) with
       unconditional upper bound (`r3_star_upper_6_unconditional`, <= 6).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3CertsAB15
import R3CertsSmall
import R3OrbitCover
import R3SmallOrbitCover
import R3Dispatch
import R3SmallDispatch
import R3Sym
import R3CoverSound
import R3Lambda6
import R3SmallCases
import R3StarLower
import R3Cut15Final

namespace R3Exact

-- ============================================================
-- Helper: canonical (A1, B1) interval bounds for any Fishburn F
-- ============================================================

private theorem fold_and_sub_bound (L : List Nat) (hL : L ≠ [])
    (hbnd : ∀ y ∈ L, y < 64) :
    let B1 := L.foldl (fun a y => a &&& y) 63
    (∀ y ∈ L, isSub B1 y = true) ∧
    (∀ z : Nat, (∀ y ∈ L, isSub z y = true) → isSub z B1 = true) := by
  have hgen : ∀ (xs : List Nat) (acc : Nat),
      (∀ y ∈ xs, y < 64) →
      (∀ y ∈ xs, isSub (xs.foldl (fun a y => a &&& y) acc) y = true) ∧
      isSub (xs.foldl (fun a y => a &&& y) acc) acc = true ∧
      (∀ z : Nat, isSub z acc = true → (∀ y ∈ xs, isSub z y = true) →
        isSub z (xs.foldl (fun a y => a &&& y) acc) = true) := by
    intro xs; induction xs with
    | nil => intro acc _; exact ⟨by simp, isSub_refl acc, fun _ hz _ => hz⟩
    | cons y ys ih =>
      intro acc hxs
      have hys := ih (acc &&& y) (fun w hw => hxs w (List.mem_cons_of_mem y hw))
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwm
        · have hsub1 := hys.2.1
          have hsub2 : isSub (acc &&& w) w = true := by
            rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
            simp only [Nat.testBit_and]; cases acc.testBit k <;> cases w.testBit k <;> rfl
          exact isSub_trans hsub1 hsub2
        · exact hys.1 w hwm
      · have hsub1 := hys.2.1
        have hsub2 : isSub (acc &&& y) acc = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and]; cases acc.testBit k <;> cases y.testBit k <;> rfl
        exact isSub_trans hsub1 hsub2
      · intro z hza hzy
        apply hys.2.2 z _ (fun w hw => hzy w (List.mem_cons_of_mem y hw))
        rw [isSub_iff_and] at hza ⊢
        have hzy0 := (isSub_iff_and z y).mp (hzy y List.mem_cons_self)
        rw [← Nat.and_assoc, hza, hzy0]
  have h := hgen L 63 hbnd
  refine ⟨h.1, fun z hz => h.2.2 z ?_ hz⟩
  cases L with
  | nil => exact absurd rfl hL
  | cons y _ =>
    have hy64 := hbnd y List.mem_cons_self
    have hzy := (isSub_iff_and z y).mp (hz y List.mem_cons_self)
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    have hzk := congrArg (fun t => t.testBit k) hzy
    simp only [Nat.testBit_and] at hzk ⊢
    by_cases hk : k < 6
    · have : (63 : Nat).testBit k = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [this]
    · have h6k : 64 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega
      have hy0 : y.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy64 h6k)
      rw [hy0, Bool.and_false] at hzk
      rw [← hzk, Bool.false_and]

private theorem fold_or_sub_bound (L : List Nat) :
    let A1 := L.foldl (fun a x => a ||| x) 0
    (∀ x ∈ L, isSub x A1 = true) ∧
    (∀ z : Nat, (∀ x ∈ L, isSub x z = true) → isSub A1 z = true) := by
  have hgen : ∀ (xs : List Nat) (acc : Nat),
      (∀ x ∈ xs, isSub x (xs.foldl (fun a x => a ||| x) acc) = true) ∧
      isSub acc (xs.foldl (fun a x => a ||| x) acc) = true ∧
      (∀ z : Nat, isSub acc z = true → (∀ x ∈ xs, isSub x z = true) →
        isSub (xs.foldl (fun a x => a ||| x) acc) z = true) := by
    intro xs; induction xs with
    | nil => intro acc; exact ⟨by simp, isSub_refl acc, fun _ ha _ => ha⟩
    | cons x xs ih =>
      intro acc
      have hxs := ih (acc ||| x)
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwm
        · have hsub1 : isSub w (acc ||| w) = true := by
            rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
            simp only [Nat.testBit_and, Nat.testBit_or]; cases acc.testBit k <;> cases w.testBit k <;> rfl
          exact isSub_trans hsub1 hxs.2.1
        · exact hxs.1 w hwm
      · have hsub1 : isSub acc (acc ||| x) = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_or]; cases acc.testBit k <;> cases x.testBit k <;> rfl
        exact isSub_trans hsub1 hxs.2.1
      · intro z ha hxz
        apply hxs.2.2 z _ (fun w hw => hxz w (List.mem_cons_of_mem x hw))
        rw [isSub_iff_and] at ha ⊢
        have hxz0 := (isSub_iff_and x z).mp (hxz x List.mem_cons_self)
        apply Nat.eq_of_testBit_eq; intro k
        have h1 := congrArg (fun t => t.testBit k) ha
        have h2 := congrArg (fun t => t.testBit k) hxz0
        simp only [Nat.testBit_and, Nat.testBit_or] at h1 h2 ⊢
        cases hacc : acc.testBit k <;> cases hx : x.testBit k <;> cases hz : z.testBit k <;> simp_all
  have h := hgen L 0
  exact ⟨h.1, fun z hz => h.2.2 z (by simp [isSub]) hz⟩

private theorem orSubA1_eq_A1_of_sublist (A1 : Nat) (D N : List Nat)
    (hDsub : ∀ x ∈ D, isSub x A1 = true)
    (hDN : ∀ x ∈ D, x ∈ N)
    (hDor : D.foldl (fun a x => a ||| x) 0 = A1) :
    orSubA1 A1 N = A1 := by
  have htb : ∀ (L : List Nat) (k : Nat),
      (L.foldl (fun a x => if isSub x A1 then a ||| x else a) 0).testBit k =
      L.any (fun x => isSub x A1 && x.testBit k) := by
    intro L k
    have hgen : ∀ (acc : Nat),
        (L.foldl (fun a x => if isSub x A1 then a ||| x else a) acc).testBit k =
        (acc.testBit k || L.any (fun x => isSub x A1 && x.testBit k)) := by
      induction L with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
        by_cases ha : isSub a A1 = true <;> simp [ha, Nat.testBit_or, Bool.or_assoc]
    simpa [Nat.zero_testBit] using hgen 0
  have htb_plain : ∀ (L : List Nat) (k : Nat),
      (L.foldl (fun a x => a ||| x) 0).testBit k = L.any (fun x => x.testBit k) := by
    intro L k
    have hgen : ∀ (acc : Nat),
        (L.foldl (fun a x => a ||| x) acc).testBit k =
        (acc.testBit k || L.any (fun x => x.testBit k)) := by
      induction L with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
        simp [Nat.testBit_or, Bool.or_assoc]
    simpa [Nat.zero_testBit] using hgen 0
  apply Nat.eq_of_testBit_eq; intro k
  rw [orSubA1, htb]
  cases hA : A1.testBit k
  · cases hN : N.any (fun x => isSub x A1 && x.testBit k)
    · rfl
    · obtain ⟨x, _, hxp⟩ := List.any_eq_true.mp hN
      simp only [Bool.and_eq_true, isSub_iff_and] at hxp
      have := congrArg (fun t => t.testBit k) hxp.1
      simp only [Nat.testBit_and, hxp.2, hA, Bool.true_and] at this
      exact absurd this (by decide)
  · have hDk := congrArg (fun t => t.testBit k) hDor
    rw [htb_plain, hA] at hDk
    obtain ⟨x, hxD, hxk⟩ := List.any_eq_true.mp hDk
    exact List.any_eq_true.mpr ⟨x, hDN x hxD, by simp [hDsub x hxD, hxk]⟩

-- ============================================================
-- Canonical-pair dispatch (1 <= a < b <= 5, a + b <= 6)
-- ============================================================

private theorem swap05_isPerm6 : isPerm6 (fun i => match i with | 0 => 5 | 5 => 0 | k => k) := by
  apply isPerm6_of_checks <;> decide

private theorem lambda6_canon_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F)
    (A1 B1 : Nat) (hA1_b6 : 1 ≤ A1 ∧ A1 ≤ 62) (hB1_b6 : 1 ≤ B1 ∧ B1 ≤ 62)
    (hAB_lt : isLt A1 B1 = true)
    (ha_eq : A1 = 2 ^ popCount6 A1 - 1) (hb_eq : B1 = 2 ^ popCount6 B1 - 1)
    (hsum_le6 : popCount6 A1 + popCount6 B1 ≤ 6)
    (hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true)
    (hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true)
    (hN_or : orSubA1 A1 (F.filter (fun x => isLt x B1 && !isLt A1 x)) = A1)
    (hT_and : ∀ z : Nat, (∀ y ∈ F.filter (fun y => isLt A1 y && !isLt y B1), isSub z y = true) → isSub z B1 = true)
    (hD_ne : ∃ x ∈ F, isSub x A1 = true)
    (hU_ne : ∃ y ∈ F, isSub B1 y = true) :
    sumW6 F ≤ 88 := by
  let N := F.filter (fun x => isLt x B1 && !isLt A1 x)
  let T := F.filter (fun y => isLt A1 y && !isLt y B1)
  let M := F.filter (fun z => isLt A1 z && isLt z B1)
  let I := F.filter (fun z => !isSub z B1 && !isSub A1 z)
  have hndN : N.Nodup := hnd.filter _
  have hndT : T.Nodup := hnd.filter _
  have hndM : M.Nodup := hnd.filter _
  have hndI : I.Nodup := hnd.filter _
  have hsum_part : sumW6 F = sumW6 N + sumW6 T + sumW6 M + sumW6 I := by
    have hsplit_aux : ∀ (L : List Nat),
        (∀ x ∈ L, x ∈ F) →
        sumW6 L = sumW6 (L.filter (fun x => isLt x B1 && !isLt A1 x)) +
                  sumW6 (L.filter (fun y => isLt A1 y && !isLt y B1)) +
                  sumW6 (L.filter (fun z => isLt A1 z && isLt z B1)) +
                  sumW6 (L.filter (fun z => !isSub z B1 && !isSub A1 z)) := by
      intro L; induction L with
      | nil => intro _; simp [sumW6]
      | cons x xs ih =>
        intro hL
        have hxs := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        have hxF := hL x List.mem_cons_self
        cases hxb : isLt x B1 <;> cases hax : isLt A1 x
        · have hnb : isSub x B1 = false := by
            cases hsb : isSub x B1
            · rfl
            · by_cases hne : x = B1
              · subst hne; rw [hAB_lt] at hax; cases hax
              · have : isLt x B1 = true := by simp [isLt, hne, hsb]
                rw [hxb] at this; cases this
          have hna : isSub A1 x = false := by
            cases hsa : isSub A1 x
            · rfl
            · by_cases hne : A1 = x
              · subst hne; rw [hAB_lt] at hxb; cases hxb
              · have : isLt A1 x = true := by simp [isLt, hne, hsa]
                rw [hax] at this; cases this
          simp [sumW6, hxb, hax, hnb, hna]; omega
        · have hna : isSub A1 x = true := (Bool.and_eq_true _ _ |>.mp hax).2
          simp [sumW6, hxb, hax, hna]; omega
        · have hnb : isSub x B1 = true := (Bool.and_eq_true _ _ |>.mp hxb).2
          simp [sumW6, hxb, hax, hnb]; omega
        · have hnb : isSub x B1 = true := (Bool.and_eq_true _ _ |>.mp hxb).2
          simp [sumW6, hxb, hax, hnb]; omega
    exact hsplit_aux F (fun _ h => h)
  -- Structural properties of N, T, M, I
  have hN_ac : isAntichainProp N := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isLt A1 a = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha'; exact ha'.2.2
    have hnb : isLt A1 b = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb'; exact hb'.2.2
    exact min_set_is_antichain F A1 hnonmin_gt a
      (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩) b
      (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
  have hT_ac : isAntichainProp T := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isLt a B1 = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha'; exact ha'.2.2
    have hnb : isLt b B1 = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb'; exact hb'.2.2
    exact max_set_is_antichain F B1 hnonmax_lt a
      (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩) b
      (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
  have hI_iso : ∀ z ∈ I, ∀ w ∈ F, w ≠ z → isComp z w = false := by
    intro z hz w hw hne
    have hz' := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz'
    exact isolated_of_outside_interval F A1 B1 hnonmax_lt hnonmin_gt hz'.1 hz'.2.1 hz'.2.2 w hw hne
  have hI_ac : isAntichainProp I := fun a ha b hb hne =>
    hI_iso a ha b (List.mem_filter.mp hb).1 hne.symm
  have hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false := fun z hz x hx => by
    have hne : x ≠ z := by
      intro e; subst e
      have h1 := (List.mem_filter.mp hz).2
      have h2 := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      have := (Bool.and_eq_true _ _ |>.mp h2.1).2
      rw [h1.1] at this; cases this
    rw [isComp_symm]; exact hI_iso z hz x (List.mem_filter.mp hx).1 hne
  have hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false := fun z hz y hy => by
    have hne : y ≠ z := by
      intro e; subst e
      have h1 := (List.mem_filter.mp hz).2
      have h2 := (List.mem_filter.mp hy).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      have := (Bool.and_eq_true _ _ |>.mp h2.1).2
      rw [h1.2] at this; cases this
    rw [isComp_symm]; exact hI_iso z hz y (List.mem_filter.mp hy).1 hne
  have hIM : ∀ z ∈ I, ∀ y ∈ M, isComp y z = false := fun z hz y hy => by
    have hne : y ≠ z := by
      intro e; subst e
      have h1 := (List.mem_filter.mp hz).2
      have h2 := (List.mem_filter.mp hy).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      have := (Bool.and_eq_true _ _ |>.mp h2.2).2
      rw [h1.1] at this; cases this
    rw [isComp_symm]; exact hI_iso z hz y (List.mem_filter.mp hy).1 hne
  have hfb_NTM : isFishburnProp (N ++ T ++ M) :=
    isFishburnProp_mono (fun y hy => by
      rcases List.mem_append.mp hy with hnt | hm
      · rcases List.mem_append.mp hnt with hn | ht
        · exact (List.mem_filter.mp hn).1
        · exact (List.mem_filter.mp ht).1
      · exact (List.mem_filter.mp hm).1) hfb
  have hsubI_gen : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 ∧ isSub z B1 = false ∧ isSub A1 z = false := fun z hz => by
    have hz' := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz'
    have hb := hsub z hz'.1
    exact ⟨hb.1, hb.2, hz'.2.1, hz'.2.2⟩
  have hsubN_gen : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 ∧ isLt x B1 = true ∧ isLt A1 x = false := fun x hx => by
    have hx' := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx'
    have hb := hsub x hx'.1
    exact ⟨hb.1, hb.2, hx'.2.1, hx'.2.2⟩
  have hsubT_gen : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 ∧ isLt A1 y = true ∧ isLt y B1 = false := fun y hy => by
    have hy' := List.mem_filter.mp hy
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy'
    have hb := hsub y hy'.1
    exact ⟨hb.1, hb.2, hy'.2.1, hy'.2.2⟩
  have hsubM_gen : ∀ y ∈ M, 1 ≤ y ∧ y ≤ 62 ∧ isLt A1 y = true ∧ isLt y B1 = true := fun y hy => by
    have hy' := List.mem_filter.mp hy
    simp only [Bool.and_eq_true] at hy'
    have hb := hsub y hy'.1
    exact ⟨hb.1, hb.2, hy'.2.1, hy'.2.2⟩
  -- Case split on (popCount6 A1, popCount6 B1) with 1 <= a < b <= 5, a + b <= 6
  have ha_lt_b : popCount6 A1 < popCount6 B1 := by
    have hchk : b6Domain.all (fun x => b6Domain.all (fun y => !isLt x y || (popCount6 x < popCount6 y))) = true := by decide
    simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    rcases hchk A1 ⟨A1 - 1, by omega, by omega⟩ B1 ⟨B1 - 1, by omega, by omega⟩ with hf | hok
    · rw [hAB_lt] at hf; cases hf
    · exact hok
  have ha_pos : 1 ≤ popCount6 A1 := by
    have hchk : b6Domain.all (fun x => 1 ≤ popCount6 x) = true := by decide
    simp only [List.all_eq_true, b6Domain, List.mem_range', decide_eq_true_eq] at hchk
    exact hchk A1 ⟨A1 - 1, by omega, by omega⟩
  have hb_le5 : popCount6 B1 ≤ 5 := by
    have hchk : b6Domain.all (fun x => popCount6 x ≤ 5) = true := by decide
    simp only [List.all_eq_true, b6Domain, List.mem_range', decide_eq_true_eq] at hchk
    exact hchk B1 ⟨B1 - 1, by omega, by omega⟩
  have hpairs :
      (popCount6 A1 = 1 ∧ popCount6 B1 = 2) ∨
      (popCount6 A1 = 1 ∧ popCount6 B1 = 3) ∨
      (popCount6 A1 = 1 ∧ popCount6 B1 = 4) ∨
      (popCount6 A1 = 1 ∧ popCount6 B1 = 5) ∨
      (popCount6 A1 = 2 ∧ popCount6 B1 = 3) ∨
      (popCount6 A1 = 2 ∧ popCount6 B1 = 4) := by omega
  rcases hpairs with ⟨ha1, hb2⟩ | ⟨ha1, hb3⟩ | ⟨ha1, hb4⟩ | ⟨ha1, hb5⟩ | ⟨ha2, hb3⟩ | ⟨ha2, hb4⟩
  · -- Case (1, 2): A1 = 1, B1 = 3, M = [], N <= [1, 2] -> wN <= 20, w(T++I) <= 60
    have hA1 : A1 = 1 := by rw [ha_eq, ha1]
    have hB1 : B1 = 3 := by rw [hb_eq, hb2]
    subst hA1; subst hB1
    have hMnil : M = [] := by
      cases hM : M with
      | nil => rfl
      | cons y _ =>
        have := hsubM_gen y (by rw [hM]; exact List.mem_cons_self)
        have hchk : b6Domain.all (fun z => !(isLt 1 z && isLt z 3)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.not_eq_true'] at hchk
        have hfalse := hchk y ⟨y - 1, by omega, by omega⟩
        rw [this.2.2.1, this.2.2.2] at hfalse; cases hfalse
    have hNsub : ∀ x ∈ N, x ∈ [1, 2] := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 3 && !isLt 1 z) || ([1, 2] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · exact hin
    have hwN : sumW6 N ≤ 20 := by
      have := sumW6_sublist_le N [1, 2] hndN hNsub
      have : sumW6 [1, 2] = 20 := rfl; omega
    have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
      have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
        subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
      have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
        (List.mem_append.mp hz).elim (fun h => ⟨(hsubT_gen z h).1, (hsubT_gen z h).2.1⟩)
          (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
      have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
        rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
        · exact hT_ac a haT b hbT hne
        · exact hIT b hbI a haT
        · rw [isComp_symm]; exact hIT a haI b hbT
        · exact hI_ac a haI b hbI hne
      have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
    rw [hsum_part, hMnil]; simp only [sumW6]; omega
  · -- Case (1, 3): A1 = 1, B1 = 7 -> ab_13_case_bound
    have hA1 : A1 = 1 := by rw [ha_eq, ha1]
    have hB1 : B1 = 7 := by rw [hb_eq, hb3]
    subst hA1; subst hB1
    have h1N : 1 ∈ N := by
      obtain ⟨x, hxF, hx1⟩ := hD_ne
      have hx1' : x = 1 := by
        have hb := hsub x hxF
        have hchk : b6Domain.all (fun z => !isSub z 1 || (z == 1)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | he
        · rw [hx1] at hf; cases hf
        · exact he
      subst hx1'; exact List.mem_filter.mpr ⟨hxF, by decide⟩
    have hNsub : ∀ x ∈ N, x ∈ [1, 2, 4, 6] := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 7 && !isLt 1 z) || ([1, 2, 4, 6] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · exact hin
    have hTsub : ∀ y ∈ T, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
      have hy' := hsubT_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && !isLt z 7) || ([7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hMsub : ∀ y ∈ M, y ∈ [3, 5] := fun y hy => by
      have hy' := hsubM_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && isLt z 7) || ([3, 5] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hIsub : ∀ z ∈ I, z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := fun z hz => by
      have hz' := hsubI_gen z hz
      have hchk : b6Domain.all (fun w => !(!isSub w 7 && !isSub 1 w) || ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).contains w) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
      · simp [hz'.2.2.1, hz'.2.2.2] at hf
      · exact hin
    have := ab_13_case_bound N T M I hndN h1N hNsub hN_ac hN_or hndT hTsub hT_ac hndM hMsub hndI hIsub hI_ac hIN hIT hIM hfb_NTM
    omega
  · -- Case (1, 4): A1 = 1, B1 = 15 -> ab_14_case_bound
    have hA1 : A1 = 1 := by rw [ha_eq, ha1]
    have hB1 : B1 = 15 := by rw [hb_eq, hb4]
    subst hA1; subst hB1
    have h1N : 1 ∈ N := by
      obtain ⟨x, hxF, hx1⟩ := hD_ne
      have hx1' : x = 1 := by
        have hb := hsub x hxF
        have hchk : b6Domain.all (fun z => !isSub z 1 || (z == 1)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | he
        · rw [hx1] at hf; cases hf
        · exact he
      subst hx1'; exact List.mem_filter.mpr ⟨hxF, by decide⟩
    have hNsub : ∀ x ∈ N, x ∈ [1, 2, 4, 6, 8, 10, 12, 14] := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 15 && !isLt 1 z) || ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · exact hin
    have hTsub : ∀ y ∈ T, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
      have hy' := hsubT_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && !isLt z 15) || ([15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hMsub : ∀ y ∈ M, y ∈ [3, 5, 7, 9, 11, 13] := fun y hy => by
      have hy' := hsubM_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && isLt z 15) || ([3, 5, 7, 9, 11, 13] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hIsub : ∀ z ∈ I, z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := fun z hz => by
      have hz' := hsubI_gen z hz
      have hchk : b6Domain.all (fun w => !(!isSub w 15 && !isSub 1 w) || ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).contains w) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
      · simp [hz'.2.2.1, hz'.2.2.2] at hf
      · exact hin
    have := ab_14_case_bound N T M I hndN h1N hNsub hN_ac hN_or hndT hTsub hT_ac hndM hMsub hndI hIsub hI_ac hIN hIT hIM hfb_NTM
    omega
  · -- Case (1, 5): A1 = 1, B1 = 31 -> ab15_case_bound (or complement + swap(0,5) if wT > wN!)
    have hA1 : A1 = 1 := by rw [ha_eq, ha1]
    have hB1 : B1 = 31 := by rw [hb_eq, hb5]
    subst hA1; subst hB1
    have h1N : 1 ∈ N := by
      obtain ⟨x, hxF, hx1⟩ := hD_ne
      have hx1' : x = 1 := by
        have hb := hsub x hxF
        have hchk : b6Domain.all (fun z => !isSub z 1 || (z == 1)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | he
        · rw [hx1] at hf; cases hf
        · exact he
      subst hx1'; exact List.mem_filter.mpr ⟨hxF, by decide⟩
    have h31T : 31 ∈ T := by
      obtain ⟨y, hyF, hy31⟩ := hU_ne
      have hy31' : y = 31 := by
        have hb := hsub y hyF
        have hchk : b6Domain.all (fun z => !isSub 31 z || (z == 31)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | he
        · rw [hy31] at hf; cases hf
        · exact he
      subst hy31'; exact List.mem_filter.mpr ⟨hyF, by decide⟩
    have hNsub : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat) := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 31 && !isLt 1 z) || ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · exact hin
    have hTsub : ∀ y ∈ T, y ∈ (31 :: outerT) := fun y hy => by
      have hy' := hsubT_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && !isLt z 31) || (31 :: outerT).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hMsub : ∀ y ∈ M, y ∈ innerM := fun y hy => by
      have hy' := hsubM_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 1 z && isLt z 31) || innerM.contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hIsub : ∀ z ∈ I, z ∈ i15Pool := fun z hz => by
      have hz' := hsubI_gen z hz
      have hchk : b6Domain.all (fun w => !(!isSub w 31 && !isSub 1 w) || i15Pool.contains w) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
      · simp [hz'.2.2.1, hz'.2.2.2] at hf
      · exact hin
    by_cases hwNT : sumW6 T ≤ sumW6 N
    · have := ab15_case_bound N T M I hndN h1N hNsub hN_ac hN_or hndT h31T hTsub hT_ac hndM hMsub hndI hIsub hI_ac hIN hIT hIM hfb_NTM hwNT
      omega
    · -- Anti-automorphism f(x) = permMask6 swap05 (compMask x) swaps N <-> T and fixes M, I, 1 <-> 31!
      let sw := fun i => match i with | 0 => 5 | 5 => 0 | k => k
      let f := fun x => permMask6 sw (compMask x)
      have hsw := swap05_isPerm6
      have hf_w6 : ∀ x, x ≤ 63 → w6 (f x) = w6 x := fun x hx => by
        have hc64 : compMask x < 64 := by
          have h : (List.range 64).all (fun z => compMask z < 64) = true := by decide
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h x (by omega)
        rw [permMask6_w6 sw hsw _ hc64, compMask_w6 x hx]
      have hf_lt : ∀ a b, a ≤ 63 → b ≤ 63 → isLt (f a) (f b) = isLt b a := fun a b ha hb => by
        have hlt64 : ∀ z ≤ 63, compMask z < 64 := fun z hz => by
          have h : (List.range 64).all (fun t => compMask t < 64) = true := by decide
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h z (by omega)
        rw [permMask6_isLt sw hsw _ _ (hlt64 a ha) (hlt64 b hb), isLt_comp_rev a b ha hb]
      have hf_comp : ∀ a b, a ≤ 63 → b ≤ 63 → isComp (f a) (f b) = isComp a b := fun a b ha hb => by
        have hlt64 : ∀ z ≤ 63, compMask z < 64 := fun z hz => by
          have h : (List.range 64).all (fun t => compMask t < 64) = true := by decide
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h z (by omega)
        rw [permMask6_isComp sw hsw _ _ (hlt64 a ha) (hlt64 b hb), isComp_comp a b ha hb]
      have hf_inj : ∀ a b, a ≤ 63 → b ≤ 63 → f a = f b → a = b := fun a b ha hb he => by
        have hlt64 : ∀ z ≤ 63, compMask z < 64 := fun z hz => by
          have h : (List.range 64).all (fun t => compMask t < 64) = true := by decide
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h z (by omega)
        have hc := permMask6_inj sw hsw _ _ (hlt64 a ha) (hlt64 b hb) he
        have := congrArg compMask hc
        rwa [compMask_invol a ha, compMask_invol b hb] at this
      have hN63 : ∀ x ∈ N, x ≤ 63 := fun x hx => by have := (hsubN_gen x hx).2.1; omega
      have hT63 : ∀ y ∈ T, y ≤ 63 := fun y hy => by have := (hsubT_gen y hy).2.1; omega
      have hM63 : ∀ y ∈ M, y ≤ 63 := fun y hy => by have := (hsubM_gen y hy).2.1; omega
      have hI63 : ∀ z ∈ I, z ≤ 63 := fun z hz => by have := (hsubI_gen z hz).2.1; omega
      have hf_31 : f 31 = 1 := by decide
      have hf_1 : f 1 = 31 := by decide
      have hfN_sub : ∀ y ∈ N.map f, y ∈ (31 :: outerT) := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hchk : ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat).all (fun z => (31 :: outerT).contains (f z)) = true := by decide
        simp only [List.all_eq_true, List.contains_iff_mem] at hchk; exact hchk x (hNsub x hx)
      have hfT_sub : ∀ x ∈ T.map f, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat) := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hchk : (31 :: outerT).all (fun z => ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat).contains (f z)) = true := by decide
        simp only [List.all_eq_true, List.contains_iff_mem] at hchk; exact hchk y (hTsub y hy)
      have hfM_sub : ∀ y ∈ M.map f, y ∈ innerM := fun y hy => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
        have hchk : innerM.all (fun z => innerM.contains (f z)) = true := by decide
        simp only [List.all_eq_true, List.contains_iff_mem] at hchk; exact hchk m (hMsub m hm)
      have hfI_sub : ∀ z ∈ I.map f, z ∈ i15Pool := fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        have hchk : i15Pool.all (fun t => i15Pool.contains (f t)) = true := by decide
        simp only [List.all_eq_true, List.contains_iff_mem] at hchk; exact hchk w (hIsub w hw)
      have hf_fb : isFishburnProp (T.map f ++ N.map f ++ M.map f) := by
        have hfbC := isFishburnProp_comp (fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN63 x) (hT63 x)
          · exact hM63 x hm) hfb_NTM
        have hfbP : isFishburnProp (((N ++ T ++ M).map compMask).map (permMask6 sw)) :=
          map_isFishburnProp_iso (fun a ha b hb => by
            have hlt : ∀ z ∈ (N ++ T ++ M).map compMask, z < 64 := fun z hz => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
              have h63 : u ≤ 63 := by
                rcases List.mem_append.mp hu with hnt | hm
                · exact (List.mem_append.mp hnt).elim (hN63 u) (hT63 u)
                · exact hM63 u hm
              have h : (List.range 64).all (fun t => compMask t < 64) = true := by decide
              simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h u (by omega)
            exact permMask6_isLt sw hsw a b (hlt a ha) (hlt b hb)) hfbC
        apply isFishburnProp_of_mem_iff _ hfbP
        intro z; simp only [List.mem_map, List.mem_append]
        constructor
        · rintro ⟨w, ⟨u, (huN | huT) | huM, rfl⟩, rfl⟩
          · exact Or.inl (Or.inr ⟨u, huN, rfl⟩)
          · exact Or.inl (Or.inl ⟨u, huT, rfl⟩)
          · exact Or.inr ⟨u, huM, rfl⟩
        · rintro ((⟨u, huT, rfl⟩ | ⟨u, huN, rfl⟩) | ⟨u, huM, rfl⟩)
          · exact ⟨compMask u, ⟨u, Or.inl (Or.inr huT), rfl⟩, rfl⟩
          · exact ⟨compMask u, ⟨u, Or.inl (Or.inl huN), rfl⟩, rfl⟩
          · exact ⟨compMask u, ⟨u, Or.inr huM, rfl⟩, rfl⟩
      have hfT_or : orSubA1 1 (T.map f) = 1 :=
        orSubA1_eq_A1_of_sublist 1 [1] (T.map f) (fun _ h => by simp at h; subst h; decide)
          (fun _ h => by simp at h; subst h; exact List.mem_map.mpr ⟨31, h31T, hf_31⟩) (by decide)
      have hres := ab15_case_bound (T.map f) (N.map f) (M.map f) (I.map f)
        (map_nodup_of_inj hndT (fun a ha b hb => hf_inj a b (hT63 a ha) (hT63 b hb)))
        (List.mem_map.mpr ⟨31, h31T, hf_31⟩) hfT_sub
        (map_isAntichainProp (fun a ha b hb => hf_comp a b (hT63 a ha) (hT63 b hb)) hT_ac)
        hfT_or
        (map_nodup_of_inj hndN (fun a ha b hb => hf_inj a b (hN63 a ha) (hN63 b hb)))
        (List.mem_map.mpr ⟨1, h1N, hf_1⟩) hfN_sub
        (map_isAntichainProp (fun a ha b hb => hf_comp a b (hN63 a ha) (hN63 b hb)) hN_ac)
        (map_nodup_of_inj hndM (fun a ha b hb => hf_inj a b (hM63 a ha) (hM63 b hb))) hfM_sub
        (map_nodup_of_inj hndI (fun a ha b hb => hf_inj a b (hI63 a ha) (hI63 b hb))) hfI_sub
        (map_isAntichainProp (fun a ha b hb => hf_comp a b (hI63 a ha) (hI63 b hb)) hI_ac)
        (fun z hz x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; rw [hf_comp u w (hT63 u hu) (hI63 w hw)]; exact hIT w hw u hu)
        (fun z hz y hy => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; rw [hf_comp u w (hN63 u hu) (hI63 w hw)]; exact hIN w hw u hu)
        (fun z hz y hy => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; rw [hf_comp u w (hM63 u hu) (hI63 w hw)]; exact hIM w hw u hu)
        hf_fb
        (by rw [sumW6_map_eq N (fun x hx => hf_w6 x (hN63 x hx)), sumW6_map_eq T (fun y hy => hf_w6 y (hT63 y hy))]; omega)
      rw [sumW6_map_eq T (fun y hy => hf_w6 y (hT63 y hy)), sumW6_map_eq N (fun x hx => hf_w6 x (hN63 x hx)),
          sumW6_map_eq M (fun y hy => hf_w6 y (hM63 y hy)), sumW6_map_eq I (fun z hz => hf_w6 z (hI63 z hz))] at hres
      omega
  · -- Case (2, 3): A1 = 3, B1 = 7, M = []
    have hA1 : A1 = 3 := by rw [ha_eq, ha2]
    have hB1 : B1 = 7 := by rw [hb_eq, hb3]
    subst hA1; subst hB1
    have hMnil : M = [] := by
      cases hM : M with
      | nil => rfl
      | cons y _ =>
        have := hsubM_gen y (by rw [hM]; exact List.mem_cons_self)
        have hchk : b6Domain.all (fun z => !(isLt 3 z && isLt z 7)) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.not_eq_true'] at hchk
        have hfalse := hchk y ⟨y - 1, by omega, by omega⟩
        rw [this.2.2.1, this.2.2.2] at hfalse; cases hfalse
    have hNsub : ∀ x ∈ N, x ∈ [1, 2, 3, 4, 5, 6] := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 7 && !isLt 3 z) || ([1, 2, 3, 4, 5, 6] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · exact hin
    by_cases h3N : 3 ∈ N
    · -- N <= [3, 4, 5, 6] -> h2_23_le_28 + LYM(T ++ I) <= 60
      let S := N.erase 3
      have hSsub : ∀ y ∈ S, y ∈ [5, 6, 4] := fun y hy => by
        have hne : y ≠ 3 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
        have hyN := List.mem_of_mem_erase hy
        have hnc := hN_ac 3 h3N y hyN hne.symm
        have hm := hNsub y hyN
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [isComp, isSub] at hnc
        · simp [isComp, isSub] at hnc
        · exact absurd rfl hne
        · decide
        · decide
        · decide
      have hmemN := filter_nodup_mem_iff_erase N 3 hndN h3N
      have hS_ac : isAntichainProp (3 :: S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
      have hwN28 : sumW6 N ≤ 28 := by
        have hle := h2_23_le_28 S (hndN.erase 3) hSsub hS_ac
        have heq := sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 3 hndN, hndN.erase 3⟩) hndN hmemN
        rw [← heq]; exact hle
      have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
        have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
          subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
        have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
          (List.mem_append.mp hz).elim (fun h => ⟨(hsubT_gen z h).1, (hsubT_gen z h).2.1⟩)
            (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
        have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
          rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
          · exact hT_ac a haT b hbT hne
          · exact hIT b hbI a haT
          · rw [isComp_symm]; exact hIT a haI b hbT
          · exact hI_ac a haI b hbI hne
        have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
      rw [hsum_part, hMnil]; simp only [sumW6]; omega
    · -- 3 not in N, orSubA1 3 N = 3 => 1 in N and 2 in N => ab_13_case_bound with M = []!
      have h1N : 1 ∈ N := by
        have htb : (N.foldl (fun a x => if isSub x 3 then a ||| x else a) 0).testBit 0 =
            N.any (fun x => isSub x 3 && x.testBit 0) := by
          have hgen : ∀ (L : List Nat) (acc : Nat),
              (L.foldl (fun a x => if isSub x 3 then a ||| x else a) acc).testBit 0 =
              (acc.testBit 0 || L.any (fun x => isSub x 3 && x.testBit 0)) := by
            intro L; induction L with
            | nil => intro acc; simp
            | cons a as ih =>
              intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
              by_cases ha : isSub a 3 = true <;> simp [ha, Nat.testBit_or, Bool.or_assoc]
          simpa [Nat.zero_testBit] using hgen N 0
        have h0 := congrArg (fun t => t.testBit 0) hN_or
        rw [orSubA1, htb] at h0
        have : (3 : Nat).testBit 0 = true := by decide
        rw [this] at h0
        obtain ⟨x, hxN, hxp⟩ := List.any_eq_true.mp h0
        simp only [Bool.and_eq_true] at hxp
        have hx1 : x = 1 := by
          have hm := hNsub x hxN
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · simp at hxp
          · exact absurd hxN h3N
          · simp [isSub] at hxp
          · simp [isSub] at hxp
          · simp [isSub] at hxp
        rwa [← hx1]
      have hNsub13 : ∀ x ∈ N, x ∈ [1, 2, 4, 6] := fun x hx => by
        have hm := hNsub x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact absurd hx h3N
        · decide
        · have h := hN_ac 1 h1N 5 hx (by decide); simp [isComp, isSub] at h
        · decide
      have hTsub13 : ∀ y ∈ T, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
        have hy' := hsubT_gen y hy
        have hchk : b6Domain.all (fun z => !(isLt 3 z && !isLt z 7) || ([7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).contains z) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
        rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
        · simp [hy'.2.2.1, hy'.2.2.2] at hf
        · exact hin
      have hIsub13 : ∀ z ∈ I, z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := fun z hz => by
        have hz' := hsubI_gen z hz
        have hnc1 : isSub 1 z = false := by
          cases hs1 : isSub 1 z
          · rfl
          · exfalso; have := hIN z hz 1 h1N; simp [isComp, hs1] at this
        have hchk : b6Domain.all (fun w => !(!isSub w 7 && !isSub 1 w) || ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).contains w) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
        rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
        · simp [hz'.2.2.1, hnc1] at hf
        · exact hin
      have hN_or1 : orSubA1 1 N = 1 :=
        orSubA1_eq_A1_of_sublist 1 [1] N (fun _ h => by simp at h; subst h; decide)
          (fun _ h => by simp at h; subst h; exact h1N) (by decide)
      have := ab_13_case_bound N T [] I hndN h1N hNsub13 hN_ac hN_or1 hndT hTsub13 hT_ac
        List.nodup_nil (fun _ h => by simp at h) hndI hIsub13 hI_ac hIN hIT
        (fun _ _ _ h => by simp at h) (by simpa [hMnil] using hfb_NTM)
      rw [hsum_part, hMnil]; simp only [sumW6] at this ⊢; omega
  · -- Case (2, 4): A1 = 3, B1 = 15 -> ab_24_case_bound
    have hA1 : A1 = 3 := by rw [ha_eq, ha2]
    have hB1 : B1 = 15 := by rw [hb_eq, hb4]
    subst hA1; subst hB1
    have hMsub : ∀ y ∈ M, y ∈ [7, 11] := fun y hy => by
      have hy' := hsubM_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 3 z && isLt z 15) || ([7, 11] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hTsub : ∀ y ∈ T, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] := fun y hy => by
      have hy' := hsubT_gen y hy
      have hchk : b6Domain.all (fun z => !(isLt 3 z && !isLt z 15) || ([15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
      · simp [hy'.2.2.1, hy'.2.2.2] at hf
      · exact hin
    have hwM6 := maxM_24_proof M hndM hMsub
    have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
      have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
        subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
      have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
        (List.mem_append.mp hz).elim (fun h => ⟨(hsubT_gen z h).1, (hsubT_gen z h).2.1⟩)
          (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
      have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
        rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
        · exact hT_ac a haT b hbT hne
        · exact hIT b hbI a haT
        · rw [isComp_symm]; exact hIT a haI b hbT
        · exact hI_ac a haI b hbI hne
      have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
    by_cases hwN22 : sumW6 N ≤ 22
    · omega
    have hNsub : ∀ x ∈ N, x ∈ [1, 2, 4, 5, 6, 8, 9, 10, 12] ∨ x = 3 := fun x hx => by
      have hx' := hsubN_gen x hx
      have hchk : b6Domain.all (fun z => !(isLt z 15 && !isLt 3 z) || ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14] : List Nat).contains z) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
      rcases hchk x ⟨x - 1, by omega, by omega⟩ with hf | hin
      · simp [hx'.2.2.1, hx'.2.2.2] at hf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        have hno13 : 13 ∉ N := fun h13 => by
          have hsub13 : ∀ z ∈ N, z ∈ [13, 2, 3, 6, 10, 14] := fun z hz => by
            have hchk2 : b6Domain.all (fun w => !(isLt w 15 && !isLt 3 w && !isComp 13 w) || ([2, 3, 6, 10, 14] : List Nat).contains w) = true := by decide
            by_cases hze : z = 13
            · subst hze; decide
            · have hz' := hsubN_gen z hz
              have hnc := hN_ac 13 h13 z hz (Ne.symm hze)
              simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk2
              rcases hchk2 z ⟨z - 1, by omega, by omega⟩ with hf2 | hin2
              · simp [hz'.2.2.1, hz'.2.2.2, hnc] at hf2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin2
                rcases hin2 with rfl | rfl | rfl | rfl | rfl <;> decide
          by_cases h2N : 2 ∈ N
          · have hsub13' : ∀ z ∈ N, z ∈ [13, 2, 3] := fun z hz => by
              have hm := hsub13 z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · exfalso; have := hN_ac 2 h2N 6 hz (by decide); simp [isComp, isSub] at this
              · exfalso; have := hN_ac 2 h2N 10 hz (by decide); simp [isComp, isSub] at this
              · exfalso; have := hN_ac 2 h2N 14 hz (by decide); simp [isComp, isSub] at this
            have := sumW6_sublist_le N [13, 2, 3] hndN hsub13'
            have : sumW6 [13, 2, 3] = 17 := rfl; omega
          · have hsub13' : ∀ z ∈ N, z ∈ [13, 3, 6, 10, 14] := fun z hz => by
              have hm := hsub13 z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · decide
              · exact absurd hz h2N
              · decide
              · decide
              · decide
              · decide
            have := sumW6_sublist_le N [13, 3, 6, 10, 14] hndN hsub13'
            have : sumW6 [13, 3, 6, 10, 14] = 18 := rfl; omega
        have hno14 : 14 ∉ N := fun h14 => by
          have hsub14 : ∀ z ∈ N, z ∈ [14, 1, 3, 5, 9] := fun z hz => by
            have hchk2 : b6Domain.all (fun w => !(isLt w 15 && !isLt 3 w && !isComp 14 w) || ([1, 3, 5, 9, 13] : List Nat).contains w) = true := by decide
            by_cases hze : z = 14
            · subst hze; decide
            · have hz' := hsubN_gen z hz
              have hnc := hN_ac 14 h14 z hz (Ne.symm hze)
              simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk2
              rcases hchk2 z ⟨z - 1, by omega, by omega⟩ with hf2 | hin2
              · simp [hz'.2.2.1, hz'.2.2.2, hnc] at hf2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin2
                rcases hin2 with rfl | rfl | rfl | rfl | rfl
                · decide
                · decide
                · decide
                · decide
                · exact absurd hz hno13
          by_cases h1N : 1 ∈ N
          · have hsub14' : ∀ z ∈ N, z ∈ [14, 1, 3] := fun z hz => by
              have hm := hsub14 z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · exfalso; have := hN_ac 1 h1N 5 hz (by decide); simp [isComp, isSub] at this
              · exfalso; have := hN_ac 1 h1N 9 hz (by decide); simp [isComp, isSub] at this
            have := sumW6_sublist_le N [14, 1, 3] hndN hsub14'
            have : sumW6 [14, 1, 3] = 17 := rfl; omega
          · have hsub14' : ∀ z ∈ N, z ∈ [14, 3, 5, 9] := fun z hz => by
              have hm := hsub14 z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl
              · decide
              · exact absurd hz h1N
              · decide
              · decide
              · decide
            have := sumW6_sublist_le N [14, 3, 5, 9] hndN hsub14'
            have : sumW6 [14, 3, 5, 9] = 15 := rfl; omega
        rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; decide
        · left; decide
        · right; rfl
        · left; decide
        · left; decide
        · left; decide
        · left; decide
        · left; decide
        · left; decide
        · left; decide
        · exact absurd hx hno13
        · exact absurd hx hno14
    by_cases h3N : 3 ∈ N
    · -- Wait: 3 in N, so N is in [3, 4, 5, 6, 8, 9, 10, 12] -> check if wN <= 22 or h2_24_le_28!
      have hNsub3 : ∀ x ∈ N, x ∈ [3, 4, 5, 6, 8, 9, 10, 12] := fun x hx => by
        rcases hNsub x hx with hm | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have := hN_ac 3 h3N 1 hx (by decide); simp [isComp, isSub] at this
          · have := hN_ac 3 h3N 2 hx (by decide); simp [isComp, isSub] at this
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
        · decide
      have hwN28 : sumW6 N ≤ 28 := by
        let S := N.erase 3
        have hSsub : ∀ y ∈ S, y ∈ [4, 5, 6, 8, 9, 10, 12, 13, 14] := fun y hy => by
          have hne : y ≠ 3 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
          have hm := hNsub3 y (List.mem_of_mem_erase hy)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
        have hmemN := filter_nodup_mem_iff_erase N 3 hndN h3N
        have hS_ac : isAntichainProp (3 :: S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
        have hle := h2_24_le_28 S (hndN.erase 3) hSsub hS_ac
        have heq := sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 3 hndN, hndN.erase 3⟩) hndN hmemN
        rw [← heq]; exact hle
      -- Note: 3 in N implies every m in M is strictly above 3, so M <= [7, 11], wM <= 6.
      -- If wN <= 22, wN + wM + 60 <= 88! If wN > 22, then N is either [3, 4, 8] (orb4) or [3, 5, 6, 9, 10, 12] (orb5)!
      by_cases hwN22 : sumW6 N ≤ 22
      · have hMsub : ∀ y ∈ M, y ∈ [7, 11] := fun y hy => by
          have hy' := hsubM_gen y hy
          have hchk : b6Domain.all (fun z => !(isLt 3 z && isLt z 15) || ([7, 11] : List Nat).contains z) = true := by decide
          simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
          rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
          · simp [hy'.2.2.1, hy'.2.2.2] at hf
          · exact hin
        have hwM6 := maxM_24_proof M hndM hMsub
        have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
          have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
            subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
          have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
            (List.mem_append.mp hz).elim (fun h => ⟨(hsubT_gen z h).1, (hsubT_gen z h).2.1⟩)
              (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
          have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
            rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
            · exact hT_ac a haT b hbT hne
            · exact hIT b hbI a haT
            · rw [isComp_symm]; exact hIT a haI b hbT
            · exact hI_ac a haI b hbI hne
          have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
        omega
      · -- 3 in N, wN > 22, so N is orb4 ([3, 4, 8]) or orb5 ([3, 5, 6, 9, 10, 12])!
        have hTsub : ∀ y ∈ T, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] := fun y hy => by
          have hy' := hsubT_gen y hy
          have hchk : b6Domain.all (fun z => !(isLt 3 z && !isLt z 15) || ([15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] : List Nat).contains z) = true := by decide
          simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
          rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
          · simp [hy'.2.2.1, hy'.2.2.2] at hf
          · exact hin
        have hMsub : ∀ y ∈ M, y ∈ [7, 11] := fun y hy => by
          have hy' := hsubM_gen y hy
          have hchk : b6Domain.all (fun z => !(isLt 3 z && isLt z 15) || ([7, 11] : List Nat).contains z) = true := by decide
          simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
          rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
          · simp [hy'.2.2.1, hy'.2.2.2] at hf
          · exact hin
        have hwM6 := maxM_24_proof M hndM hMsub
        have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
          have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
            subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
          have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
            (List.mem_append.mp hz).elim (fun h => ⟨(hsubT_gen z h).1, (hsubT_gen z h).2.1⟩)
              (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
          have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
            rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
            · exact hT_ac a haT b hbT hne
            · exact hIT b hbI a haT
            · rw [isComp_symm]; exact hIT a haI b hbT
            · exact hI_ac a haI b hbI hne
          have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
        have hNI60 : sumW6 N + sumW6 I ≤ 60 := by
          have hndNI : (N ++ I).Nodup := List.nodup_append.mpr ⟨hndN, hndI, fun a haN _ haI he => by
            subst he; have := hIN a haI a haN; simp [isComp, isSub_refl] at this⟩
          have hbNI : ∀ z ∈ N ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
            (List.mem_append.mp hz).elim (fun h => ⟨(hsubN_gen z h).1, (hsubN_gen z h).2.1⟩)
              (fun h => ⟨(hsubI_gen z h).1, (hsubI_gen z h).2.1⟩)
          have hacNI : isAntichainProp (N ++ I) := fun a ha b hb hne => by
            rcases List.mem_append.mp ha with haN | haI <;> rcases List.mem_append.mp hb with hbN | hbI
            · exact hN_ac a haN b hbN hne
            · exact hIN b hbI a haN
            · rw [isComp_symm]; exact hIN a haI b hbN
            · exact hI_ac a haI b hbI hne
          have := lym_antichain6 (N ++ I) hndNI hbNI hacNI; rwa [sumW6_append] at this
        have h3_in_cases :
            (∀ z, z ∈ N ↔ z ∈ ([3, 4, 8] : List Nat)) ∨
            (∀ z, z ∈ N ↔ z ∈ ([3, 5, 6, 9, 10, 12] : List Nat)) := by
          let S := N.erase 3
          have hSsub : ∀ y ∈ S, y ∈ [4, 5, 6, 8, 9, 10, 12] := fun y hy => by
            have hne : y ≠ 3 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
            have hm := hNsub3 y (List.mem_of_mem_erase hy)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hne
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
          have hmemN := filter_nodup_mem_iff_erase N 3 hndN h3N
          have hS_ac : isAntichainProp ([3] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
          have hchk : checkACCoverF 22 [[3, 4, 8], [3, 5, 6, 9, 10, 12]] 7 [3] [4, 5, 6, 8, 9, 10, 12] = true := by decide
          have hcov := checkACCoverF_sound 22 [[3, 4, 8], [3, 5, 6, 9, 10, 12]] 7 [4, 5, 6, 8, 9, 10, 12] [3] S
            (by decide) hchk (hndN.erase 3) hSsub
            (fun y hy hm => by simp at hm; subst hm; exact erase_not_mem_self N 3 hndN hy) hS_ac
          rcases hcov with hle | ⟨row, hrowM, hrowIff⟩
          · exfalso
            have heq := sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 3 hndN, hndN.erase 3⟩) hndN hmemN
            rw [← heq] at hwN22; exact hwN22 hle
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrowM
            rcases hrowM with rfl | rfl
            · left; intro z; exact (hmemN z).symm.trans (hrowIff z)
            · right; intro z; exact (hmemN z).symm.trans (hrowIff z)
        have hIpool_all : ∀ z ∈ I, z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] := fun z hz => by
          have hz' := hsubI_gen z hz
          have hchk : b6Domain.all (fun w => !(!isSub w 15 && !isSub 3 w) || ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).contains w) = true := by decide
          simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
          rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
          · simp [hz'.2.2.1, hz'.2.2.2] at hf
          · exact hin
        rcases h3_in_cases with h4 | h5
        · have hw4 : sumW6 N = 24 := by rw [sumW6_eq_of_mem_iff hndN (by decide) h4]; rfl
          have hI4 : ∀ z ∈ I, z ∈ [16, 17, 18, 32, 33, 34, 48, 49, 50] := fun z hz => by
            have hchk : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun w =>
              !(([3, 4, 8] : List Nat).all (fun x => !isComp x w)) || ([16, 17, 18, 32, 33, 34, 48, 49, 50] : List Nat).contains w) = true := by decide
            simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
            rcases hchk z (hIpool_all z hz) with hf | hin
            · exfalso
              have hall : (([3, 4, 8] : List Nat).all (fun x => !isComp x z)) = true :=
                List.all_eq_true.mpr (fun x hx => by simp [hIN z hz x ((h4 x).mpr hx)])
              rw [hall] at hf; cases hf
            · exact hin
          have hfb4 : isFishburnProp ([3, 4, 8] ++ T ++ M) :=
            isFishburnProp_of_mem_iff (fun z => by
              simp only [List.mem_append]; constructor
              · rintro ((hzN | hzT) | hzM)
                · exact Or.inl (Or.inl ((h4 z).mp hzN))
                · exact Or.inl (Or.inr hzT)
                · exact Or.inr hzM
              · rintro ((hz4 | hzT) | hzM)
                · exact Or.inl (Or.inl ((h4 z).mpr hz4))
                · exact Or.inl (Or.inr hzT)
                · exact Or.inr hzM) hfb_NTM
          have hres := ab_24_n4_bound T M I hndT hTsub hndM hMsub hndI hI4 hT_ac hI_ac hIT hIM hfb4 (by omega) hwM6 (by omega) hTI60
          have : sumW6 [3, 4, 8] = 24 := rfl; omega
        · have hw5 : sumW6 N = 24 := by rw [sumW6_eq_of_mem_iff hndN (by decide) h5]; rfl
          have hI5 : ∀ z ∈ I, z ∈ [16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56] := fun z hz => by
            have hchk : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun w =>
              !(([3, 5, 6, 9, 10, 12] : List Nat).all (fun x => !isComp x w)) || ([16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56] : List Nat).contains w) = true := by decide
            simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
            rcases hchk z (hIpool_all z hz) with hf | hin
            · exfalso
              have hall : (([3, 5, 6, 9, 10, 12] : List Nat).all (fun x => !isComp x z)) = true :=
                List.all_eq_true.mpr (fun x hx => by simp [hIN z hz x ((h5 x).mpr hx)])
              rw [hall] at hf; cases hf
            · exact hin
          have hfb5 : isFishburnProp ([3, 5, 6, 9, 10, 12] ++ T ++ M) :=
            isFishburnProp_of_mem_iff (fun z => by
              simp only [List.mem_append]; constructor
              · rintro ((hzN | hzT) | hzM)
                · exact Or.inl (Or.inl ((h5 z).mp hzN))
                · exact Or.inl (Or.inr hzT)
                · exact Or.inr hzM
              · rintro ((hz5 | hzT) | hzM)
                · exact Or.inl (Or.inl ((h5 z).mpr hz5))
                · exact Or.inl (Or.inr hzT)
                · exact Or.inr hzM) hfb_NTM
          have hres := ab_24_n5_bound T M I hndT hTsub hndM hMsub hndI hI5 hT_ac hI_ac hIT hIM hfb5 (by omega) hwM6 (by omega) hTI60
          have : sumW6 [3, 5, 6, 9, 10, 12] = 24 := rfl; omega
    · -- 3 not in N -> N <= [1, 2, 4, 5, 6, 8, 9, 10, 12] -> ab_24_case_bound directly!
      have hNsub' : ∀ x ∈ N, x ∈ [1, 2, 4, 5, 6, 8, 9, 10, 12] := fun x hx =>
        (hNsub x hx).resolve_right (fun e => h3N (e ▸ hx))
      have hTsub : ∀ y ∈ T, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] := fun y hy => by
        have hy' := hsubT_gen y hy
        have hchk : b6Domain.all (fun z => !(isLt 3 z && !isLt z 15) || ([15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] : List Nat).contains z) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
        rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
        · simp [hy'.2.2.1, hy'.2.2.2] at hf
        · exact hin
      have hMsub : ∀ y ∈ M, y ∈ [7, 11] := fun y hy => by
        have hy' := hsubM_gen y hy
        have hchk : b6Domain.all (fun z => !(isLt 3 z && isLt z 15) || ([7, 11] : List Nat).contains z) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
        rcases hchk y ⟨y - 1, by omega, by omega⟩ with hf | hin
        · simp [hy'.2.2.1, hy'.2.2.2] at hf
        · exact hin
      have hIsub : ∀ z ∈ I, z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] := fun z hz => by
        have hz' := hsubI_gen z hz
        have hchk : b6Domain.all (fun w => !(!isSub w 15 && !isSub 3 w) || ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).contains w) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
        rcases hchk z ⟨z - 1, by omega, by omega⟩ with hf | hin
        · simp [hz'.2.2.1, hz'.2.2.2] at hf
        · exact hin
      have hres := ab_24_case_bound N T M I hndN hNsub' hN_ac hN_or hndT hTsub hT_ac hndM hMsub hndI hIsub hI_ac hIN hIT hIM hfb_NTM
      omega

-- ============================================================
-- UNCONDITIONAL lambda_6(M_2) <= 22/15 (sumW6 F <= 88)
-- ============================================================

-- Helper: testBit of plain OR-fold
private theorem testBit_foldl_or (L : List Nat) (k : Nat) :
    (L.foldl (fun a x => a ||| x) 0).testBit k = L.any (fun x => x.testBit k) := by
  have hgen : ∀ (acc : Nat),
      (L.foldl (fun a x => a ||| x) acc).testBit k =
      (acc.testBit k || L.any (fun x => x.testBit k)) := by
    induction L with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
      simp [Nat.testBit_or, Bool.or_assoc]
  simpa [Nat.zero_testBit] using hgen 0

-- Helper: lift (hnonmax, hnonmin, hN_or, hT_and, hD_ne, hU_ne) through any isPerm6 p
private theorem perm_interval_props (p : Nat → Nat) (hp : isPerm6 p)
    (F : List Nat) (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62)
    (A1 B1 : Nat) (hA1_b6 : 1 ≤ A1 ∧ A1 ≤ 62) (hB1_b6 : 1 ≤ B1 ∧ B1 ≤ 62)
    (hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true)
    (hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true)
    (hN_or : orSubA1 A1 (F.filter (fun x => isLt x B1 && !isLt A1 x)) = A1)
    (hT_and : ∀ z : Nat, (∀ y ∈ F.filter (fun y => isLt A1 y && !isLt y B1), isSub z y = true) → isSub z B1 = true)
    (hD_ne : ∃ x ∈ F, isSub x A1 = true)
    (hU_ne : ∃ y ∈ F, isSub B1 y = true) :
    let pF := F.map (permMask6 p); let pA := permMask6 p A1; let pB := permMask6 p B1
    (∀ x ∈ pF, (∃ y ∈ pF, isLt x y = true) → isLt x pB = true) ∧
    (∀ y ∈ pF, (∃ x ∈ pF, isLt x y = true) → isLt pA y = true) ∧
    orSubA1 pA (pF.filter (fun x => isLt x pB && !isLt pA x)) = pA ∧
    (∀ z : Nat, (∀ y ∈ pF.filter (fun y => isLt pA y && !isLt y pB), isSub z y = true) → isSub z pB = true) ∧
    (∃ x ∈ pF, isSub x pA = true) ∧
    (∃ y ∈ pF, isSub pB y = true) := by
  have hb64 : ∀ x ∈ F, x < 64 := fun x hx => by have := (hsub x hx).2; omega
  have hltA : A1 < 64 := by omega
  have hltB : B1 < 64 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx ⟨y, hy, hxy⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isLt p hp u v (hb64 u hu) (hb64 v hv)] at hxy
    rw [permMask6_isLt p hp u B1 (hb64 u hu) hltB]
    exact hnonmax_lt u hu ⟨v, hv, hxy⟩
  · intro y hy ⟨x, hx, hxy⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rw [permMask6_isLt p hp v u (hb64 v hv) (hb64 u hu)] at hxy
    rw [permMask6_isLt p hp A1 u hltA (hb64 u hu)]
    exact hnonmin_gt u hu ⟨v, hv, hxy⟩
  · have htb : ∀ (L : List Nat) (X : Nat) (k : Nat),
        (L.foldl (fun a x => if isSub x X then a ||| x else a) 0).testBit k =
        L.any (fun x => isSub x X && x.testBit k) := by
      intro L X k
      have hgen : ∀ (acc : Nat),
          (L.foldl (fun a x => if isSub x X then a ||| x else a) acc).testBit k =
          (acc.testBit k || L.any (fun x => isSub x X && x.testBit k)) := by
        induction L with
        | nil => intro acc; simp
        | cons a as ih =>
          intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
          by_cases ha : isSub a X = true <;> simp [ha, Nat.testBit_or, Bool.or_assoc]
      simpa [Nat.zero_testBit] using hgen 0
    apply Nat.eq_of_testBit_eq; intro k
    rw [orSubA1, htb]
    by_cases hk : k < 6
    · obtain ⟨i, hi, rfl⟩ := permMask6_surj p hp k hk
      have hAi : A1.testBit i = (F.filter (fun x => isLt x B1 && !isLt A1 x)).any
          (fun x => isSub x A1 && x.testBit i) := by
        have h0 := congrArg (fun t => t.testBit i) hN_or.symm
        rw [orSubA1, htb] at h0; exact h0
      rw [permMask6_testBit_at p hp A1 i hi, hAi]
      cases h1 : ((F.map (permMask6 p)).filter (fun x => isLt x (permMask6 p B1) && !isLt (permMask6 p A1) x)).any
          (fun x => isSub x (permMask6 p A1) && x.testBit (p i))
      · cases h1' : (F.filter (fun x => isLt x B1 && !isLt A1 x)).any
            (fun x => isSub x A1 && x.testBit i)
        · rfl
        · obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp h1'
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx hxp
          have hmem : permMask6 p x ∈ (F.map (permMask6 p)).filter (fun z => isLt z (permMask6 p B1) && !isLt (permMask6 p A1) z) :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx.1, rfl⟩,
              by rw [permMask6_isLt p hp x B1 (hb64 x hx.1) hltB,
                     permMask6_isLt p hp A1 x hltA (hb64 x hx.1), hx.2.1, hx.2.2]; rfl⟩
          have hprop : (isSub (permMask6 p x) (permMask6 p A1) && (permMask6 p x).testBit (p i)) = true := by
            rw [permMask6_isSub p hp x A1 (hb64 x hx.1) hltA, permMask6_testBit_at p hp x i hi, hxp.1, hxp.2]; rfl
          have hbad : ((F.map (permMask6 p)).filter (fun z => isLt z (permMask6 p B1) && !isLt (permMask6 p A1) z)).any
              (fun z => isSub z (permMask6 p A1) && z.testBit (p i)) = true :=
            List.any_eq_true.mpr ⟨permMask6 p x, hmem, hprop⟩
          rw [h1] at hbad; exact absurd hbad (by decide)
      · obtain ⟨y, hy, hyp⟩ := List.any_eq_true.mp h1
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hy hyp
        obtain ⟨x, hxF, rfl⟩ := List.mem_map.mp hy.1
        have h1' : isLt x B1 = true := by rw [← permMask6_isLt p hp x B1 (hb64 x hxF) hltB]; exact hy.2.1
        have h2' : isLt A1 x = false := by rw [← permMask6_isLt p hp A1 x hltA (hb64 x hxF)]; exact hy.2.2
        have h3' : isSub x A1 = true := by rw [← permMask6_isSub p hp x A1 (hb64 x hxF) hltA]; exact hyp.1
        have h4' : x.testBit i = true := by rw [← permMask6_testBit_at p hp x i hi]; exact hyp.2
        exact (List.any_eq_true.mpr ⟨x, List.mem_filter.mpr ⟨hxF, by simp [h1', h2']⟩, by simp [h3', h4']⟩).symm
    · rw [permMask6_testBit_ge p hp A1 k (by omega)]
      cases h1 : ((F.map (permMask6 p)).filter (fun x => isLt x (permMask6 p B1) && !isLt (permMask6 p A1) x)).any
          (fun x => isSub x (permMask6 p A1) && x.testBit k)
      · rfl
      · obtain ⟨y, hy, hyp⟩ := List.any_eq_true.mp h1
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
        simp only [Bool.and_eq_true] at hyp
        rw [permMask6_testBit_ge p hp x k (by omega)] at hyp; cases hyp.2
  · intro z hz
    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and]
    cases hzk : z.testBit k
    · rfl
    · by_cases hk : k < 6
      · obtain ⟨i, hi, rfl⟩ := permMask6_surj p hp k hk
        rw [permMask6_testBit_at p hp B1 i hi]
        have h2i := hT_and (2 ^ i) (fun y hy => by
          have hy' := List.mem_filter.mp hy
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy'
          have hmem : permMask6 p y ∈ (F.map (permMask6 p)).filter (fun w => isLt (permMask6 p A1) w && !isLt w (permMask6 p B1)) :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y, hy'.1, rfl⟩,
              by rw [permMask6_isLt p hp A1 y hltA (hb64 y hy'.1),
                     permMask6_isLt p hp y B1 (hb64 y hy'.1) hltB, hy'.2.1, hy'.2.2]; rfl⟩
          have hzpy := congrArg (fun t => t.testBit (p i)) ((isSub_iff_and z (permMask6 p y)).mp (hz _ hmem))
          simp only [Nat.testBit_and, hzk, Bool.true_and, permMask6_testBit_at p hp y i hi] at hzpy
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
          simp only [Nat.testBit_and]
          by_cases hji : j = i
          · subst hji; simp [Nat.testBit_two_pow_self, hzpy]
          · rw [Nat.testBit_two_pow_of_ne (Ne.symm hji)]; simp)
        have hb := congrArg (fun t => t.testBit i) ((isSub_iff_and (2 ^ i) B1).mp h2i)
        simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and] at hb
        simp [← hb]
      · exfalso
        have hnot63 : ¬(isSub 63 B1 = true) := by
          intro h63; have := (isSub_iff_and 63 B1).mp h63
          have hlt := Nat.and_le_right (n := 63) (m := B1); omega
        have hex : ∃ y' ∈ F.filter (fun y => isLt A1 y && !isLt y B1), True :=
          Classical.byContradiction fun hno => hnot63 (hT_and 63 (fun y hy => absurd ⟨y, hy, trivial⟩ hno))
        obtain ⟨y', hy'T, _⟩ := hex
        have hy'' := List.mem_filter.mp hy'T
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy''
        have hmem : permMask6 p y' ∈ (F.map (permMask6 p)).filter (fun w => isLt (permMask6 p A1) w && !isLt w (permMask6 p B1)) :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y', hy''.1, rfl⟩,
            by rw [permMask6_isLt p hp A1 y' hltA (hb64 y' hy''.1),
                   permMask6_isLt p hp y' B1 (hb64 y' hy''.1) hltB, hy''.2.1, hy''.2.2]; rfl⟩
        have hzy := congrArg (fun t => t.testBit k) ((isSub_iff_and z (permMask6 p y')).mp (hz _ hmem))
        simp only [Nat.testBit_and, hzk, Bool.true_and, permMask6_testBit_ge p hp y' k (by omega)] at hzy
        cases hzy
  · obtain ⟨x, hxF, hxA⟩ := hD_ne
    exact ⟨permMask6 p x, List.mem_map.mpr ⟨x, hxF, rfl⟩,
      by rwa [permMask6_isSub p hp x A1 (hb64 x hxF) hltA]⟩
  · obtain ⟨y, hyF, hBy⟩ := hU_ne
    exact ⟨permMask6 p y, List.mem_map.mpr ⟨y, hyF, rfl⟩,
      by rwa [permMask6_isSub p hp B1 y hltB (hb64 y hyF)]⟩

-- Helper: prove sumW6 F <= 88 when A1 = B1 = S (single separator set S not in F)
private theorem lambda6_eq_sep_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F)
    (S : Nat) (hS_b6 : 1 ≤ S ∧ S ≤ 62)
    (hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x S = true)
    (hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt S y = true) :
    sumW6 F ≤ 88 := by
  -- Actually handle S ∈ F directly inside the size split!
  have hcore : ∀ (G : List Nat) (R : Nat), G.Nodup → (∀ x ∈ G, 1 ≤ x ∧ x ≤ 62) →
      isFishburnProp G → (1 ≤ R ∧ R ≤ 62) → popCount6 R ≤ 3 →
      (∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isLt x R = true) →
      (∀ y ∈ G, (∃ x ∈ G, isLt x y = true) → isLt R y = true) →
      sumW6 G ≤ 88 := by
    intro G R hndG hsubG hfbG hR_b6 hR_le3 hnmG hnminG
    let N := G.filter (fun x => isLt x R)
    let T := G.filter (fun y => isLt R y)
    let I := G.filter (fun z => !isSub z R && !isSub R z)
    let M := G.filter (fun z => z == R)
    have hndN := hndG.filter (fun x => isLt x R)
    have hndT := hndG.filter (fun y => isLt R y)
    have hndI := hndG.filter (fun z => !isSub z R && !isSub R z)
    have hndM := hndG.filter (fun z => z == R)
    have hsum_part : sumW6 G = sumW6 N + sumW6 T + sumW6 I + sumW6 M := by
      have hsplit : ∀ (L : List Nat),
          sumW6 L = sumW6 (L.filter (fun x => isLt x R)) +
                    sumW6 (L.filter (fun y => isLt R y)) +
                    sumW6 (L.filter (fun z => !isSub z R && !isSub R z)) +
                    sumW6 (L.filter (fun z => z == R)) := by
        intro L; induction L with
        | nil => simp [sumW6]
        | cons x xs ih =>
          by_cases he : x = R
          · subst he
            have h1 : isLt x x = false := isLt_irrefl x
            have h2 : (!isSub x x && !isSub x x) = false := by simp [isSub_refl]
            rw [List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_neg (by simp [h1]),
                List.filter_cons_of_neg (by rw [h2]; decide), List.filter_cons_of_pos (by simp)]
            simp only [sumW6]; omega
          · have hne_beq : (x == R) = false := beq_eq_false_iff_ne.mpr he
            cases hxr : isLt x R
            · cases hrx : isLt R x
              · have h1 : isSub x R = false := by
                  cases hs : isSub x R
                  · rfl
                  · have : isLt x R = true := by simp [isLt, he, hs]
                    rw [hxr] at this; cases this
                have h2 : isSub R x = false := by
                  cases hs : isSub R x
                  · rfl
                  · have : isLt R x = true := by simp [isLt, Ne.symm he, hs]
                    rw [hrx] at this; cases this
                rw [List.filter_cons_of_neg (by simp [hxr]), List.filter_cons_of_neg (by simp [hrx]),
                    List.filter_cons_of_pos (by simp [h1, h2]), List.filter_cons_of_neg (by simp [hne_beq])]
                simp only [sumW6]; omega
              · have h2 : isSub R x = true := (Bool.and_eq_true _ _ |>.mp hrx).2
                rw [List.filter_cons_of_neg (by simp [hxr]), List.filter_cons_of_pos (by simp [hrx]),
                    List.filter_cons_of_neg (by simp [h2]), List.filter_cons_of_neg (by simp [hne_beq])]
                simp only [sumW6]; omega
            · have h1 : isSub x R = true := (Bool.and_eq_true _ _ |>.mp hxr).2
              have hrx : isLt R x = false := by
                cases h : isLt R x
                · rfl
                · exfalso
                  have := isSub_antisymm h1 (Bool.and_eq_true _ _ |>.mp h).2
                  exact he this
              rw [List.filter_cons_of_pos (by simp [hxr]), List.filter_cons_of_neg (by simp [hrx]),
                  List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_neg (by simp [hne_beq])]
              simp only [sumW6]; omega
      exact hsplit G
    have hN_ac : isAntichainProp N := fun a ha b hb hne => by
      have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
      have hna : isLt R a = false := by
        cases h : isLt R a
        · rfl
        · exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp ha'.2).2 (Bool.and_eq_true _ _ |>.mp h).2)
            (fun e => by rw [e] at ha'; simp [isLt] at ha')
      have hnb : isLt R b = false := by
        cases h : isLt R b
        · rfl
        · exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp hb'.2).2 (Bool.and_eq_true _ _ |>.mp h).2)
            (fun e => by rw [e] at hb'; simp [isLt] at hb')
      exact min_set_is_antichain G R hnminG a (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩)
        b (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
    have hT_ac : isAntichainProp T := fun a ha b hb hne => by
      have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
      have hna : isLt a R = false := by
        cases h : isLt a R
        · rfl
        · exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp h).2 (Bool.and_eq_true _ _ |>.mp ha'.2).2)
            (fun e => by rw [e] at ha'; simp [isLt] at ha')
      have hnb : isLt b R = false := by
        cases h : isLt b R
        · rfl
        · exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp h).2 (Bool.and_eq_true _ _ |>.mp hb'.2).2)
            (fun e => by rw [e] at hb'; simp [isLt] at hb')
      exact max_set_is_antichain G R hnmG a (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩)
        b (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
    have hI_iso : ∀ z ∈ I, ∀ w ∈ G, w ≠ z → isComp z w = false := fun z hz w hw hne => by
      have hz' := List.mem_filter.mp hz; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz'
      exact isolated_of_outside_interval G R R hnmG hnminG hz'.1 hz'.2.1 hz'.2.2 w hw hne
    have hI_ac : isAntichainProp I := fun a ha b hb hne => hI_iso a ha b (List.mem_filter.mp hb).1 hne.symm
    have hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false := fun z hz y hy => by
      have hne : y ≠ z := fun e => by
        subst e; have h1 := (List.mem_filter.mp hz).2; have h2 := (List.mem_filter.mp hy).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        have hsub' := (Bool.and_eq_true _ _ |>.mp h2).2
        rw [h1.2] at hsub'; cases hsub'
      rw [isComp_symm]; exact hI_iso z hz y (List.mem_filter.mp hy).1 hne
    have hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false := fun z hz x hx => by
      have hne : x ≠ z := fun e => by
        subst e; have h1 := (List.mem_filter.mp hz).2; have h2 := (List.mem_filter.mp hx).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        have hsub' := (Bool.and_eq_true _ _ |>.mp h2).2
        rw [h1.1] at hsub'; cases hsub'
      rw [isComp_symm]; exact hI_iso z hz x (List.mem_filter.mp hx).1 hne
    have hTI60 : sumW6 T + sumW6 I ≤ 60 := by
      have hndTI : (T ++ I).Nodup := List.nodup_append.mpr ⟨hndT, hndI, fun a haT _ haI he => by
        subst he; have := hIT a haI a haT; simp [isComp, isSub_refl] at this⟩
      have hbTI : ∀ z ∈ T ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
        (List.mem_append.mp hz).elim (fun h => hsubG z (List.mem_filter.mp h).1)
          (fun h => hsubG z (List.mem_filter.mp h).1)
      have hacTI : isAntichainProp (T ++ I) := fun a ha b hb hne => by
        rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
        · exact hT_ac a haT b hbT hne
        · exact hIT b hbI a haT
        · rw [isComp_symm]; exact hIT a haI b hbT
        · exact hI_ac a haI b hbI hne
      have := lym_antichain6 (T ++ I) hndTI hbTI hacTI; rwa [sumW6_append] at this
    have hM_le : sumW6 M ≤ w6 R := by
      have hsubM : ∀ z ∈ M, z ∈ [R] := fun z hz => by
        have := (List.mem_filter.mp hz).2; simp only [beq_iff_eq] at this; exact List.mem_singleton.mpr this
      have := sumW6_sublist_le M [R] hndM hsubM
      simpa [sumW6] using this
    have hR_pos : 1 ≤ popCount6 R := by
      have hchk : b6Domain.all (fun x => 1 ≤ popCount6 x) = true := by decide
      simp only [List.all_eq_true, b6Domain, List.mem_range', decide_eq_true_eq] at hchk
      exact hchk R ⟨R - 1, by omega, by omega⟩
    have hcases : popCount6 R = 1 ∨ popCount6 R = 2 ∨ popCount6 R = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · have hN_nil : N = [] := by
        cases hN : N with
        | nil => rfl
        | cons x _ =>
          have hx := List.mem_filter.mp (by rw [hN]; exact List.mem_cons_self : x ∈ N)
          have hb := hsubG x hx.1
          have hchk : b6Domain.all (fun r => !(popCount6 r == 1) || b6Domain.all (fun z => !isLt z r)) = true := by decide
          simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk R ⟨R - 1, by omega, by omega⟩ with hne | hall
          · rw [h1] at hne; cases hne
          · have := hall x ⟨x - 1, by omega, by omega⟩; rw [hx.2] at this; cases this
      have hwR : w6 R = 10 := by simp [w6, h1]
      rw [hsum_part, hN_nil]; simp only [sumW6]; omega
    · have hwN20 : sumW6 N ≤ 20 := by
        have hchk : b6Domain.all (fun r => !(popCount6 r == 2) ||
            sumW6 (b6Domain.filter (fun z => isLt z r)) ≤ 20) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk R ⟨R - 1, by omega, by omega⟩ with hne | hle
        · rw [h2] at hne; cases hne
        · have hsubN : ∀ x ∈ N, x ∈ b6Domain.filter (fun z => isLt z R) := fun x hx => by
            have hx' := List.mem_filter.mp hx; have hb := hsubG x hx'.1
            exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩, hx'.2⟩
          exact Nat.le_trans (sumW6_sublist_le N _ hndN hsubN) (decide_eq_true_eq.mp hle)
      have hwR : w6 R = 4 := by simp [w6, h2]
      rw [hsum_part]; omega
    · -- popCount6 R = 3: normalize R -> 7 via canonPerm R 63? No, canonPerm R (63) requires R < 63; use explicit canonOrder R R!
      have hN_le28_or_ab13 : sumW6 N ≤ 30 ∧ w6 R = 3 := by
        refine ⟨?_, by simp [w6, h3]⟩
        -- Max weight of ANY antichain inside down(R) for |R|=3 is 30 (the 3 singletons inside R)
        have hchk : b6Domain.all (fun r => !(popCount6 r == 3) ||
            let P := b6Domain.filter (fun z => isLt z r)
            sumW6 (P.filter (fun z => popCount6 z == 1)) == 30 &&
            sumW6 (P.filter (fun z => popCount6 z == 2)) == 12) = true := by decide
        simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hchk
        rcases hchk R ⟨R - 1, by omega, by omega⟩ with hne | ⟨hw1, hw2⟩
        · rw [h3] at hne; cases hne
        · -- Every 2-subset of R is comparable with 2 of the 3 singletons of R.
          -- So if N contains k singletons (k in 0..3):
          --   k=3: 0 2-sets -> w <= 30
          --   k=2: 1 2-set  -> w <= 24
          --   k=1: 1 2-set  -> w <= 14
          --   k=0: 3 2-sets -> w <= 12
          have hsub_all : ∀ x ∈ N, x ∈ (b6Domain.filter (fun z => isLt z R)).filter (fun z => popCount6 z == 1) ∨
              x ∈ (b6Domain.filter (fun z => isLt z R)).filter (fun z => popCount6 z == 2) := fun x hx => by
            have hx' := List.mem_filter.mp hx; have hb := hsubG x hx'.1
            have hpc : b6Domain.all (fun r => !(popCount6 r == 3) || b6Domain.all (fun z => !isLt z r || (popCount6 z == 1 || popCount6 z == 2))) = true := by decide
            simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hpc
            rcases hpc R ⟨R - 1, by omega, by omega⟩ with hne | hall
            · rw [h3] at hne; cases hne
            · rcases hall x ⟨x - 1, by omega, by omega⟩ with hf | (h1x | h2x)
              · rw [hx'.2] at hf; cases hf
              · left; exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩, hx'.2⟩, by simp [h1x]⟩
              · right; exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩, hx'.2⟩, by simp [h2x]⟩
          by_cases hhas2 : ∃ y ∈ N, popCount6 y = 2
          · obtain ⟨y, hyN, hy2⟩ := hhas2
            -- Any singleton in N must be disjoint from y, so at most 1 singleton in N (weight 10) + at most 3 2-sets (weight 12) = 22 <= 30!
            have h1_le10 : sumW6 (N.filter (fun z => popCount6 z == 1)) ≤ 10 := by
              have hchk1 : b6Domain.all (fun r => !(popCount6 r == 3) ||
                b6Domain.all (fun u => !(isLt u r && (popCount6 u == 2)) ||
                  sumW6 (b6Domain.filter (fun s => isLt s r && (popCount6 s == 1) && !isComp u s)) ≤ 10)) = true := by decide
              simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk1
              rcases hchk1 R ⟨R - 1, by omega, by omega⟩ with hne | hall1
              · rw [h3] at hne; cases hne
              · have hy' := List.mem_filter.mp hyN; have hby := hsubG y hy'.1
                rcases hall1 y ⟨y - 1, by omega, by omega⟩ with hne2 | hle10
                · simp [hy'.2, hy2] at hne2
                · refine Nat.le_trans (sumW6_sublist_le _ _ (hndN.filter _) (fun s hs => ?_)) (decide_eq_true_eq.mp hle10)
                  have hs' := List.mem_filter.mp hs; have hsN := List.mem_filter.mp hs'.1; have hbs := hsubG s hsN.1
                  have hne_sy : y ≠ s := fun e => by subst e; rw [hy2] at hs'; simp at hs'
                  have hnc := hN_ac y hyN s hs'.1 hne_sy
                  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩, by simp [hsN.2, hs'.2, hnc]⟩
            have h2_le12 : sumW6 (N.filter (fun z => popCount6 z == 2)) ≤ 12 := by
              have hhw2 : sumW6 ((b6Domain.filter (fun z => isLt z R)).filter (fun z => popCount6 z == 2)) = 12 := hw2
              refine Nat.le_trans (sumW6_sublist_le _ _ (hndN.filter _) (fun s hs => ?_)) (Nat.le_of_eq hhw2)
              have hs' := List.mem_filter.mp hs; have hsN := List.mem_filter.mp hs'.1; have hbs := hsubG s hsN.1
              exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩, hsN.2⟩, hs'.2⟩
            have hsplitN : sumW6 N = sumW6 (N.filter (fun z => popCount6 z == 1)) + sumW6 (N.filter (fun z => popCount6 z == 2)) := by
              have haux : ∀ (L : List Nat), (∀ x ∈ L, x ∈ N) →
                  sumW6 L = sumW6 (L.filter (fun z => popCount6 z == 1)) + sumW6 (L.filter (fun z => popCount6 z == 2)) := by
                intro L; induction L with
                | nil => intro _; simp [sumW6]
                | cons x xs ih =>
                  intro hL; have hxs := ih (fun w hw => hL w (List.mem_cons_of_mem x hw))
                  rcases hsub_all x (hL x List.mem_cons_self) with hm1 | hm2
                  · have h1x := (List.mem_filter.mp hm1).2; simp only [beq_iff_eq] at h1x
                    simp [sumW6, h1x]; omega
                  · have h2x := (List.mem_filter.mp hm2).2; simp only [beq_iff_eq] at h2x
                    simp [sumW6, h2x]; omega
              exact haux N (fun _ h => h)
            omega
          · have hsub1 : ∀ x ∈ N, x ∈ (b6Domain.filter (fun z => isLt z R)).filter (fun z => popCount6 z == 1) := fun x hx => by
              rcases hsub_all x hx with hm1 | hm2
              · exact hm1
              · exfalso; exact hhas2 ⟨x, hx, beq_iff_eq.mp (List.mem_filter.mp hm2).2⟩
            have hsub1_le := sumW6_sublist_le N _ hndN hsub1
            have hhw1 : sumW6 ((b6Domain.filter (fun z => isLt z R)).filter (fun z => popCount6 z == 1)) = 30 := hw1
            rw [hhw1] at hsub1_le; exact hsub1_le
      have ⟨hle30, hwR3⟩ := hN_le28_or_ab13
      by_cases hMnil : M = []
      · by_cases hw28 : sumW6 N ≤ 28
        · rw [hsum_part, hMnil]; simp only [sumW6]; omega
        · -- N has weight 30 (all 3 singletons of R)! Normalize R -> 7!
          have hperm : ∃ q : Nat → Nat, isPerm6 q ∧ permMask6 q R = 7 := by
            have hchk : b6Domain.all (fun r => !(popCount6 r == 3) ||
                let q := fun i => if i < 6 then ((List.range 6).filter (fun j => r.testBit j) ++ (List.range 6).filter (fun j => !r.testBit j)).idxOf i else i
                ((List.range 6).all (fun i => q i < 6)) &&
                ((List.range 6).all (fun i => (List.range 6).all (fun j => !(q i == q j) || (i == j)))) &&
                (permMask6 q r == 7)) = true := by decide
            simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true',
                       beq_iff_eq, Bool.and_eq_true] at hchk
            rcases hchk R ⟨R - 1, by omega, by omega⟩ with hne | ⟨⟨h1q, h2q⟩, hmap⟩
            · rw [h3] at hne; cases hne
            · refine ⟨fun i => if i < 6 then ((List.range 6).filter (fun j => R.testBit j) ++ (List.range 6).filter (fun j => !R.testBit j)).idxOf i else i,
                      isPerm6_of_checks _
                        (List.all_eq_true.mpr (fun i hi => by exact h1q i hi))
                        (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr (fun j hj => by
                          rcases h2q i hi j hj with hne | heq
                          · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simp [hne]))
                          · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (by simp [heq]))))),
                      hmap⟩
          obtain ⟨q, hq, hqR⟩ := hperm
          let qN := N.map (permMask6 q); let qT := T.map (permMask6 q); let qI := I.map (permMask6 q)
          have hb64G : ∀ x ∈ G, x < 64 := fun x hx => by have := (hsubG x hx).2; omega
          have hN64 : ∀ x ∈ N, x < 64 := fun x hx => hb64G x (List.mem_filter.mp hx).1
          have hT64 : ∀ y ∈ T, y < 64 := fun y hy => hb64G y (List.mem_filter.mp hy).1
          have hI64 : ∀ z ∈ I, z < 64 := fun z hz => hb64G z (List.mem_filter.mp hz).1
          have hqN_nd := permMask6_nodup_of_lt64 q hq hndN hN64
          have hqT_nd := permMask6_nodup_of_lt64 q hq hndT hT64
          have hqI_nd := permMask6_nodup_of_lt64 q hq hndI hI64
          have hqN_w := sumW6_map_permMask6 q hq N hN64
          have hqT_w := sumW6_map_permMask6 q hq T hT64
          have hqI_w := sumW6_map_permMask6 q hq I hI64
          have hqN_sub : ∀ x ∈ qN, x ∈ [1, 2, 4, 6] := fun x hx => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            have hu' := List.mem_filter.mp hu
            have hlt7 : isLt (permMask6 q u) 7 = true := by
              rw [← hqR, permMask6_isLt q hq u R (hN64 u hu) (by omega)]; exact hu'.2
            -- Since w(qN) > 28, qN cannot contain 2-sets (if it did, w <= 22)!
            have hno2 : ∀ y ∈ qN, popCount6 y = 1 := fun y hy => by
              apply Classical.byContradiction; intro hne1
              have hy' : popCount6 y = 2 := by
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
                have hv' := List.mem_filter.mp hv; have hbv := hsubG v hv'.1
                have hltv : isLt (permMask6 q v) 7 = true := by
                  rw [← hqR, permMask6_isLt q hq v R (hN64 v hv) (by omega)]; exact hv'.2
                have hchk : b6Domain.all (fun z => !isLt z 7 || (popCount6 z == 1 || popCount6 z == 2)) = true := by decide
                simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
                have hbvq := permMask6_mem_b6 q hq hbv.1 hbv.2
                rcases hchk (permMask6 q v) ⟨permMask6 q v - 1, by omega, by omega⟩ with hf | (h1v | h2v)
                · rw [hltv] at hf; cases hf
                · exact absurd h1v hne1
                · exact h2v
              have hle22 : sumW6 qN ≤ 22 := by
                have hqN_all : ∀ w ∈ qN, w ∈ [1, 2, 4, 3, 5, 6] := fun w hw => by
                  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                  have hltv : isLt (permMask6 q v) 7 = true := by
                    rw [← hqR, permMask6_isLt q hq v R (hN64 v hv) (by omega)]; exact (List.mem_filter.mp hv).2
                  have hbvq := permMask6_mem_b6 q hq (hsubG v (List.mem_filter.mp hv).1).1 (hsubG v (List.mem_filter.mp hv).1).2
                  have hchk : b6Domain.all (fun z => !isLt z 7 || ([1, 2, 4, 3, 5, 6] : List Nat).contains z) = true := by decide
                  simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
                  rcases hchk (permMask6 q v) ⟨permMask6 q v - 1, by omega, by omega⟩ with hf | hin
                  · rw [hltv] at hf; cases hf
                  · exact hin
                have hy_in : y ∈ [3, 5, 6] := by
                  have hm := hqN_all y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                  · simp [popCount6] at hy'
                  · simp [popCount6] at hy'
                  · simp [popCount6] at hy'
                  · decide
                  · decide
                  · decide
                have hqN_ac : isAntichainProp qN := map_isAntichainProp (fun a ha b hb =>
                  permMask6_isComp q hq a b (hN64 a ha) (hN64 b hb)) hN_ac
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_in
                rcases hy_in with rfl | rfl | rfl
                · have hs : ∀ w ∈ qN, w ∈ [4, 3, 5, 6] := fun w hw => by
                    have hm := hqN_all w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                    · exfalso; have := hqN_ac 3 hy 1 hw (by decide); simp [isComp, isSub] at this
                    · exfalso; have := hqN_ac 3 hy 2 hw (by decide); simp [isComp, isSub] at this
                    · decide
                    · decide
                    · decide
                    · decide
                  have := sumW6_sublist_le qN [4, 3, 5, 6] hqN_nd hs; have : sumW6 [4, 3, 5, 6] = 22 := rfl; omega
                · have hs : ∀ w ∈ qN, w ∈ [2, 3, 5, 6] := fun w hw => by
                    have hm := hqN_all w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                    · exfalso; have := hqN_ac 5 hy 1 hw (by decide); simp [isComp, isSub] at this
                    · decide
                    · exfalso; have := hqN_ac 5 hy 4 hw (by decide); simp [isComp, isSub] at this
                    · decide
                    · decide
                    · decide
                  have := sumW6_sublist_le qN [2, 3, 5, 6] hqN_nd hs; have : sumW6 [2, 3, 5, 6] = 22 := rfl; omega
                · have hs : ∀ w ∈ qN, w ∈ [1, 3, 5, 6] := fun w hw => by
                    have hm := hqN_all w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                    · decide
                    · exfalso; have := hqN_ac 6 hy 2 hw (by decide); simp [isComp, isSub] at this
                    · exfalso; have := hqN_ac 6 hy 4 hw (by decide); simp [isComp, isSub] at this
                    · decide
                    · decide
                    · decide
                  have := sumW6_sublist_le qN [1, 3, 5, 6] hqN_nd hs; have : sumW6 [1, 3, 5, 6] = 22 := rfl; omega
              rw [hqN_w] at hle22; omega
            have h1x := hno2 (permMask6 q u) hx
            have hbuq := permMask6_mem_b6 q hq (hsubG u hu'.1).1 (hsubG u hu'.1).2
            have hchk : b6Domain.all (fun z => !(isLt z 7 && (popCount6 z == 1)) || ([1, 2, 4, 6] : List Nat).contains z) = true := by decide
            simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
            rcases hchk (permMask6 q u) ⟨permMask6 q u - 1, by omega, by omega⟩ with hf | hin
            · simp [hlt7, h1x] at hf
            · exact hin
          have h1_in_qN : 1 ∈ qN := by
            apply Classical.byContradiction; intro hnot1
            have hs : ∀ x ∈ qN, x ∈ [2, 4, 6] := fun x hx => by
              have hm := hqN_sub x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact absurd hx hnot1
              · decide
              · decide
              · decide
            have := sumW6_sublist_le qN [2, 4, 6] hqN_nd hs; have h24 : sumW6 [2, 4, 6] = 24 := rfl; rw [hqN_w] at this; omega
          have hqT_sub : ∀ y ∈ qT, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
            have hlt7 : isLt 7 (permMask6 q v) = true := by
              rw [← hqR, permMask6_isLt q hq R v (by omega) (hT64 v hv)]; exact (List.mem_filter.mp hv).2
            have hbvq := permMask6_mem_b6 q hq (hsubG v (List.mem_filter.mp hv).1).1 (hsubG v (List.mem_filter.mp hv).1).2
            have hchk : b6Domain.all (fun z => !isLt 7 z || ([7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).contains z) = true := by decide
            simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
            rcases hchk (permMask6 q v) ⟨permMask6 q v - 1, by omega, by omega⟩ with hf | hin
            · rw [hlt7] at hf; cases hf
            · exact hin
          have hqIN : ∀ z ∈ qI, ∀ x ∈ qN, isComp x z = false := fun z hz x hx => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            rw [permMask6_isComp q hq u w (hN64 u hu) (hI64 w hw)]; exact hIN w hw u hu
          have hqIT : ∀ z ∈ qI, ∀ y ∈ qT, isComp y z = false := fun z hz y hy => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
            rw [permMask6_isComp q hq v w (hT64 v hv) (hI64 w hw)]; exact hIT w hw v hv
          have hqI_sub : ∀ z ∈ qI, z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := fun z hz => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            have hw' := List.mem_filter.mp hw; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw'
            have hnb7 : isSub (permMask6 q w) 7 = false := by
              rw [← hqR, permMask6_isSub q hq w R (hI64 w hw) (by omega)]; exact hw'.2.1
            have hna1 : isSub 1 (permMask6 q w) = false := by
              cases hs : isSub 1 (permMask6 q w)
              · rfl
              · exfalso; have := hqIN _ hz 1 h1_in_qN; simp [isComp, hs] at this
            have hbwq := permMask6_mem_b6 q hq (hsubG w hw'.1).1 (hsubG w hw'.1).2
            have hchk : b6Domain.all (fun t => !(!isSub t 7 && !isSub 1 t) || ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).contains t) = true := by decide
            simp only [List.all_eq_true, b6Domain, List.mem_range', Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
            rcases hchk (permMask6 q w) ⟨permMask6 q w - 1, by omega, by omega⟩ with hf | hin
            · simp [hnb7, hna1] at hf
            · exact hin
          have hq_fb : isFishburnProp (qN ++ qT ++ []) :=
            isFishburnProp_mono (fun y hy => by
              rw [List.append_nil] at hy
              rcases List.mem_append.mp hy with hyN | hyT
              · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hyN
                exact List.mem_map.mpr ⟨u, (List.mem_filter.mp huN).1, rfl⟩
              · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hyT
                exact List.mem_map.mpr ⟨u, (List.mem_filter.mp huT).1, rfl⟩)
              (map_isFishburnProp_iso (fun a ha b hb =>
                permMask6_isLt q hq a b (hb64G a ha) (hb64G b hb)) hfbG)
          have hres := ab_13_case_bound qN qT [] qI hqN_nd h1_in_qN hqN_sub
            (map_isAntichainProp (fun a ha b hb => permMask6_isComp q hq a b (hN64 a ha) (hN64 b hb)) hN_ac)
            (orSubA1_eq_A1_of_sublist 1 [1] qN (fun _ h => by simp at h; subst h; decide) (fun _ h => by simp at h; subst h; exact h1_in_qN) (by decide))
            hqT_nd hqT_sub (map_isAntichainProp (fun a ha b hb => permMask6_isComp q hq a b (hT64 a ha) (hT64 b hb)) hT_ac)
            List.nodup_nil (fun _ h => by simp at h) hqI_nd hqI_sub
            (map_isAntichainProp (fun a ha b hb => permMask6_isComp q hq a b (hI64 a ha) (hI64 b hb)) hI_ac)
            hqIN hqIT (fun _ _ _ h => by simp at h) hq_fb
          rw [hsum_part, hMnil]; simp only [sumW6] at hres ⊢
          rw [hqN_w, hqT_w, hqI_w] at hres; omega
      · -- M = [R]: R ∈ G! Then any x < R is non-maximal and any y > R is non-minimal.
        -- By hnmG, R has NO strict upper in G (since x < R => x < R, if R < y then hnmG R gives R < R!).
        -- So T = []! Then N ++ I is an antichain (w <= 60) and w(M) = 3 -> w(G) <= 63 <= 88!
        have hT_nil : T = [] := by
          cases hT : T with
          | nil => rfl
          | cons y _ =>
            have hy' := List.mem_filter.mp (by rw [hT]; exact List.mem_cons_self : y ∈ T)
            have hRG : R ∈ G := by
              cases hM : M with
              | nil => exact absurd hM hMnil
              | cons r _ =>
                have hr' := List.mem_filter.mp (by rw [hM]; exact List.mem_cons_self : r ∈ M)
                have heq : r = R := beq_iff_eq.mp hr'.2; rw [← heq]; exact hr'.1
            have hlt := hnmG R hRG ⟨y, hy'.1, hy'.2⟩
            simp [isLt] at hlt
        have hNI60 : sumW6 N + sumW6 I ≤ 60 := by
          have hndNI : (N ++ I).Nodup := List.nodup_append.mpr ⟨hndN, hndI, fun a haN _ haI he => by
            subst he; have := hIN a haI a haN; simp [isComp, isSub_refl] at this⟩
          have hbNI : ∀ z ∈ N ++ I, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
            (List.mem_append.mp hz).elim (fun h => hsubG z (List.mem_filter.mp h).1)
              (fun h => hsubG z (List.mem_filter.mp h).1)
          have hacNI : isAntichainProp (N ++ I) := fun a ha b hb hne => by
            rcases List.mem_append.mp ha with haN | haI <;> rcases List.mem_append.mp hb with hbN | hbI
            · exact hN_ac a haN b hbN hne
            · exact hIN b hbI a haN
            · rw [isComp_symm]; exact hIN a haI b hbN
            · exact hI_ac a haI b hbI hne
          have := lym_antichain6 (N ++ I) hndNI hbNI hacNI; rwa [sumW6_append] at this
        rw [hsum_part, hT_nil]; simp only [sumW6]; omega
  by_cases hS3 : popCount6 S ≤ 3
  · exact hcore F S hnd hsub hfb hS_b6 hS3 hnonmax_lt hnonmin_gt
  · have hb63 : ∀ x ∈ F, x ≤ 63 := fun x hx => by have := (hsub x hx).2; omega
    have hc_nd : (F.map compMask).Nodup := map_nodup_of_inj hnd (fun a ha b hb he => by
      have := congrArg compMask he; rwa [compMask_invol a (hb63 a ha), compMask_invol b (hb63 b hb)] at this)
    have hc_b6 : ∀ z ∈ F.map compMask, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact compMask_mem_b6 (hsub x hx).1 (hsub x hx).2
    have hc_w : sumW6 (F.map compMask) = sumW6 F := sumW6_map_compMask F hb63
    rw [← hc_w]
    refine hcore (F.map compMask) (compMask S) hc_nd hc_b6 (isFishburnProp_comp hb63 hfb)
      (compMask_mem_b6 hS_b6.1 hS_b6.2)
      (by rw [compMask_popCount6 S (by omega)]; omega)
      (fun x hx ⟨y, hy, hxy⟩ => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        rw [isLt_comp_rev u v (hb63 u hu) (hb63 v hv)] at hxy
        rw [isLt_comp_rev u S (hb63 u hu) (by omega)]
        exact hnonmin_gt u hu ⟨v, hv, hxy⟩)
      (fun y hy ⟨x, hx, hxy⟩ => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        rw [isLt_comp_rev v u (hb63 v hv) (hb63 u hu)] at hxy
        rw [isLt_comp_rev S u (by omega) (hb63 u hu)]
        exact hnonmax_lt u hu ⟨v, hv, hxy⟩)

-- ============================================================
-- UNCONDITIONAL lambda_6(M_2) <= 22/15 (sumW6 F <= 88)
-- ============================================================

theorem lambda6_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F) :
    sumW6 F ≤ 88 := by
  have hb64 : ∀ x ∈ F, x < 64 := fun x hx => by have := hsub x hx; omega
  have hb63 : ∀ x ∈ F, x ≤ 63 := fun x hx => by have := hsub x hx; omega
  by_cases hchain : ∃ x ∈ F, hasStrictUpper F x
  · obtain ⟨x1, hx1F, ⟨y0, hy0F, hlt0⟩, hx1_min⟩ := exists_min_nonempty_upset F hfb hchain
    have hchainD : ∃ y ∈ F, ∃ x ∈ F, isLt x y = true := ⟨y0, hy0F, x1, hx1F, hlt0⟩
    obtain ⟨y1, hy1F, ⟨x0, hx0F, hltD0⟩, hy1_min⟩ := exists_min_nonempty_downset F hb63 hfb hchainD
    let U1 := F.filter (fun y => isLt x1 y)
    let D1 := F.filter (fun x => isLt x y1)
    have hU1_ne : U1 ≠ [] := fun he => by
      have : y0 ∈ U1 := List.mem_filter.mpr ⟨hy0F, hlt0⟩; rw [he] at this; cases this
    have hD1_ne : D1 ≠ [] := fun he => by
      have : x0 ∈ D1 := List.mem_filter.mpr ⟨hx0F, hltD0⟩; rw [he] at this; cases this
    let B1 := U1.foldl (fun a y => a &&& y) 63
    let A1 := D1.foldl (fun a x => a ||| x) 0
    have hB1_props := fold_and_sub_bound U1 hU1_ne (fun y hy => hb64 y (List.mem_filter.mp hy).1)
    have hA1_props := fold_or_sub_bound D1
    have hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x B1 = true := by
      intro x hxF hxU
      have hsub_x : ∀ y ∈ U1, isSub x y = true := fun y hy => by
        have hy' := List.mem_filter.mp hy
        exact (Bool.and_eq_true _ _ |>.mp (hx1_min x hxF hxU y hy'.1 hy'.2)).2
      exact hB1_props.2 x hsub_x
    have hnonmin_sub : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isSub A1 y = true := by
      intro y hyF hyD
      have hsub_y : ∀ x ∈ D1, isSub x y = true := fun x hx => by
        have hx' := List.mem_filter.mp hx
        exact (Bool.and_eq_true _ _ |>.mp (hy1_min y hyF hyD x hx'.1 hx'.2)).2
      exact hA1_props.2 y hsub_y
    have hAB_sub : isSub A1 B1 = true := hA1_props.2 B1 (fun x hx =>
      hnonmax_sub x (List.mem_filter.mp hx).1 ⟨y1, hy1F, (List.mem_filter.mp hx).2⟩)
    have hle_sub : ∀ a b, isSub a b = true → a ≤ b := fun a b h => by
      have := (isSub_iff_and a b).mp h
      have hlt := Nat.and_le_right (n := a) (m := b); omega
    have hA1_b6 : 1 ≤ A1 ∧ A1 ≤ 62 := by
      have hx0 := hsub x0 hx0F; have hy0 := hsub y0 hy0F
      have h1 := hle_sub x0 A1 (hA1_props.1 x0 (List.mem_filter.mpr ⟨hx0F, hltD0⟩))
      have h2 := hle_sub A1 B1 hAB_sub
      have h3 := hle_sub B1 y0 (hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩))
      omega
    have hB1_b6 : 1 ≤ B1 ∧ B1 ≤ 62 := by
      have hy0 := hsub y0 hy0F
      have h2 := hle_sub A1 B1 hAB_sub
      have h3 := hle_sub B1 y0 (hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩))
      omega
    have hstrong : (∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true) ∧
        (∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true) ∨ sumW6 F ≤ 88 := by
      by_cases hcutB : ∃ y ∈ F, isLt B1 y = true
      · exact Or.inr (lambda6_cutB_le_88 F hnd hsub hfb B1 hB1_b6 hcutB hnonmax_sub)
      · by_cases hcutA : ∃ x ∈ F, isLt x A1 = true
        · have hc_nd : (F.map compMask).Nodup := map_nodup_of_inj hnd (fun a ha b hb he => by
            have := congrArg compMask he; rwa [compMask_invol a (hb63 a ha), compMask_invol b (hb63 b hb)] at this)
          have hc_b6 : ∀ z ∈ F.map compMask, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact compMask_mem_b6 (hsub x hx).1 (hsub x hx).2
          have hc_up : ∃ y ∈ F.map compMask, isLt (compMask A1) y = true := by
            obtain ⟨x, hxF, hlt⟩ := hcutA
            exact ⟨compMask x, List.mem_map.mpr ⟨x, hxF, rfl⟩,
              by rw [isLt_comp_rev A1 x (by omega) (hb63 x hxF)]; exact hlt⟩
          have hc_nm : ∀ z ∈ F.map compMask, (∃ w ∈ F.map compMask, isLt z w = true) → isSub z (compMask A1) = true := by
            intro z hz ⟨w, hw, hzw⟩
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            rw [isLt_comp_rev u v (hb63 u hu) (hb63 v hv)] at hzw
            rw [isSub_comp_rev u A1 (hb63 u hu) (by omega)]
            exact hnonmin_sub u hu ⟨v, hv, hzw⟩
          exact Or.inr (by
            rw [← sumW6_map_compMask F hb63]
            exact lambda6_cutB_le_88 (F.map compMask) hc_nd hc_b6 (isFishburnProp_comp hb63 hfb)
              (compMask A1) (compMask_mem_b6 hA1_b6.1 hA1_b6.2) hc_up hc_nm)
        · exact Or.inl ⟨fun x hxF hxU => Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (fun e => hcutB (e ▸ hxU)), hnonmax_sub x hxF hxU⟩,
                        fun y hyF hyD => Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (fun e => hcutA (e ▸ hyD)), hnonmin_sub y hyF hyD⟩⟩
    refine hstrong.elim (fun ⟨hnonmax_lt, hnonmin_gt⟩ => ?_) id
    by_cases hAB_eq : A1 = B1
    · rw [hAB_eq] at hnonmin_gt
      exact lambda6_eq_sep_le_88 F hnd hsub hfb B1 hB1_b6 hnonmax_lt hnonmin_gt
    · have hAB_lt : isLt A1 B1 = true := Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hAB_eq, hAB_sub⟩
      have hN_or : orSubA1 A1 (F.filter (fun x => isLt x B1 && !isLt A1 x)) = A1 := by
        have hD_sub : ∀ x ∈ D1, x ∈ F.filter (fun w => isLt w B1 && !isLt A1 w) := fun x hx => by
          have hx' := List.mem_filter.mp hx
          have h1 := hnonmax_lt x hx'.1 ⟨y1, hy1F, hx'.2⟩
          have h2 : isLt A1 x = false := by
            cases h : isLt A1 x
            · rfl
            · exfalso
              exact absurd (isSub_antisymm (hA1_props.1 x hx) (Bool.and_eq_true _ _ |>.mp h).2)
                (Ne.symm (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1))
          exact List.mem_filter.mpr ⟨hx'.1, by simp [h1, h2]⟩
        exact orSubA1_eq_A1_of_sublist A1 D1 _ hA1_props.1 hD_sub rfl
      have hT_and : ∀ z : Nat, (∀ y ∈ F.filter (fun y => isLt A1 y && !isLt y B1), isSub z y = true) → isSub z B1 = true :=
        fun z hz => hB1_props.2 z (fun y hy => hz y (by
          have hy' := List.mem_filter.mp hy
          have h1 := hnonmin_gt y hy'.1 ⟨x1, hx1F, hy'.2⟩
          have h2 : isLt y B1 = false := by
            cases h : isLt y B1
            · rfl
            · exfalso
              exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp h).2 (hB1_props.1 y hy))
                (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1)
          exact List.mem_filter.mpr ⟨hy'.1, by simp [h1, h2]⟩))
      have hD_ne : ∃ x ∈ F, isSub x A1 = true := ⟨x0, hx0F, hA1_props.1 x0 (List.mem_filter.mpr ⟨hx0F, hltD0⟩)⟩
      have hU_ne : ∃ y ∈ F, isSub B1 y = true := ⟨y0, hy0F, hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩)⟩
      by_cases hsum6 : popCount6 A1 + popCount6 B1 ≤ 6
      · let p := canonPerm A1 B1
        obtain ⟨hp, hmapA, hmapB⟩ := canonPerm_isPerm6_and_maps A1 B1 hA1_b6.1 hA1_b6.2 hB1_b6.1 hB1_b6.2 hAB_lt
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := perm_interval_props p hp F hsub A1 B1 hA1_b6 hB1_b6 hnonmax_lt hnonmin_gt hN_or hT_and hD_ne hU_ne
        rw [← sumW6_map_permMask6 p hp F hb64]
        exact lambda6_canon_le_88 (F.map (permMask6 p))
          (permMask6_nodup_of_lt64 p hp hnd hb64)
          (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask6_mem_b6 p hp (hsub u hu).1 (hsub u hu).2)
          (map_isFishburnProp_iso (fun a ha b hb => permMask6_isLt p hp a b (hb64 a ha) (hb64 b hb)) hfb)
          (permMask6 p A1) (permMask6 p B1)
          (permMask6_mem_b6 p hp hA1_b6.1 hA1_b6.2)
          (permMask6_mem_b6 p hp hB1_b6.1 hB1_b6.2)
          (by rw [permMask6_isLt p hp A1 B1 (by omega) (by omega)]; exact hAB_lt)
          (by rw [permMask6_popCount6 p hp A1 (by omega)]; exact hmapA)
          (by rw [permMask6_popCount6 p hp B1 (by omega)]; exact hmapB)
          (by rw [permMask6_popCount6 p hp A1 (by omega), permMask6_popCount6 p hp B1 (by omega)]; exact hsum6)
          h1 h2 h3 h4 h5 h6
      · -- Complement F -> cF, swap (A1, B1) -> (compMask B1, compMask A1), then canonPerm!
        let cF := F.map compMask; let cA := compMask B1; let cB := compMask A1
        have hcF_nd : cF.Nodup := map_nodup_of_inj hnd (fun a ha b hb he => by
          have := congrArg compMask he; rwa [compMask_invol a (hb63 a ha), compMask_invol b (hb63 b hb)] at this)
        have hcF_b6 : ∀ z ∈ cF, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact compMask_mem_b6 (hsub u hu).1 (hsub u hu).2
        have hcF_64 : ∀ z ∈ cF, z < 64 := fun z hz => by have := (hcF_b6 z hz).2; omega
        have hcF_fb : isFishburnProp cF := isFishburnProp_comp hb63 hfb
        have hcA_b6 : 1 ≤ cA ∧ cA ≤ 62 := compMask_mem_b6 hB1_b6.1 hB1_b6.2
        have hcB_b6 : 1 ≤ cB ∧ cB ≤ 62 := compMask_mem_b6 hA1_b6.1 hA1_b6.2
        have hcAB_lt : isLt cA cB = true := by rw [isLt_comp_rev B1 A1 (by omega) (by omega)]; exact hAB_lt
        have hc_nm : ∀ x ∈ cF, (∃ y ∈ cF, isLt x y = true) → isLt x cB = true := fun x hx ⟨y, hy, hxy⟩ => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
          rw [isLt_comp_rev u v (hb63 u hu) (hb63 v hv)] at hxy
          rw [isLt_comp_rev u A1 (hb63 u hu) (by omega)]
          exact hnonmin_gt u hu ⟨v, hv, hxy⟩
        have hc_nmin : ∀ y ∈ cF, (∃ x ∈ cF, isLt x y = true) → isLt cA y = true := fun y hy ⟨x, hx, hxy⟩ => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          rw [isLt_comp_rev v u (hb63 v hv) (hb63 u hu)] at hxy
          rw [isLt_comp_rev B1 u (by omega) (hb63 u hu)]
          exact hnonmax_lt u hu ⟨v, hv, hxy⟩
        have hcN_or : orSubA1 cA (cF.filter (fun x => isLt x cB && !isLt cA x)) = cA := by
          have hU_sub : ∀ y ∈ U1.map compMask, y ∈ cF.filter (fun x => isLt x cB && !isLt cA x) := fun y hy => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; have hu' := List.mem_filter.mp hu
            have h1 := hnonmin_gt u hu'.1 ⟨x1, hx1F, hu'.2⟩
            have h2 : isLt u B1 = false := by
              cases h : isLt u B1
              · rfl
              · exfalso; have heq := isSub_antisymm (Bool.and_eq_true _ _ |>.mp h).2 (hB1_props.1 u hu)
                have hne := (Bool.and_eq_true _ _ |>.mp h).1; rw [heq] at hne; simp at hne
            exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u, hu'.1, rfl⟩,
              by rw [isLt_comp_rev u A1 (hb63 u hu'.1) (by omega),
                     isLt_comp_rev B1 u (by omega) (hb63 u hu'.1), h1, h2]; rfl⟩
          apply orSubA1_eq_A1_of_sublist cA (U1.map compMask) _
            (fun y hy => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              rw [isSub_comp_rev u B1 (hb63 u (List.mem_filter.mp hu).1) (by omega)]
              exact hB1_props.1 u hu)
            hU_sub
          · apply Nat.eq_of_testBit_eq; intro k
            rw [testBit_foldl_or]
            by_cases hk : k < 6
            · have h2k := hB1_props.2 (2 ^ k)
              have hcA_bit : cA.testBit k = !B1.testBit k := by
                have hchk : (List.range 64).all (fun z => (List.range 6).all (fun i =>
                  (compMask z).testBit i == !z.testBit i)) = true := by decide
                simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
                exact hchk B1 (by omega) k hk
              rw [hcA_bit]
              cases hB1k : B1.testBit k
              · simp only [Bool.not_false]
                have hnotall : ¬(∀ u ∈ U1, u.testBit k = true) := fun hall => by
                  have := h2k (fun u hu => by
                    rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
                    simp only [Nat.testBit_and]
                    by_cases hjk : j = k
                    · subst hjk; simp [Nat.testBit_two_pow_self, hall u hu]
                    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hjk)]; simp)
                  have hb := congrArg (fun t => t.testBit k) ((isSub_iff_and (2 ^ k) B1).mp this)
                  simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and, hB1k] at hb
                  exact absurd hb (by decide)
                have hex : ∃ u ∈ U1, u.testBit k = false := Classical.byContradiction fun hno =>
                  hnotall fun u hu => by cases h : u.testBit k; exact absurd ⟨u, hu, h⟩ hno; rfl
                obtain ⟨u, huU, huk⟩ := hex
                have hcu_bit : (compMask u).testBit k = true := by
                  have hchk : (List.range 64).all (fun z => (List.range 6).all (fun i =>
                    (compMask z).testBit i == !z.testBit i)) = true := by decide
                  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
                  have := hchk u (by have := hb63 u (List.mem_filter.mp huU).1; omega) k hk
                  rw [this, huk]; rfl
                exact List.any_eq_true.mpr ⟨compMask u, List.mem_map.mpr ⟨u, huU, rfl⟩, hcu_bit⟩
              · simp only [Bool.not_true]
                cases h1 : (U1.map compMask).any (fun y => y.testBit k)
                · rfl
                · obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp h1
                  obtain ⟨u, huU, rfl⟩ := List.mem_map.mp hy
                  have hchk : (List.range 64).all (fun z => (List.range 6).all (fun i =>
                    (compMask z).testBit i == !z.testBit i)) = true := by decide
                  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
                  have hcu := hchk u (by have := hb63 u (List.mem_filter.mp huU).1; omega) k hk
                  have hBu := congrArg (fun t => t.testBit k) ((isSub_iff_and B1 u).mp (hB1_props.1 u huU))
                  simp only [Nat.testBit_and, hB1k, Bool.true_and] at hBu
                  have huk : u.testBit k = true := by rw [hBu]
                  rw [hcu, huk] at hyk; cases hyk
            · have hcA_ge : cA.testBit k = false := Nat.testBit_lt_two_pow (by
                have h6k : 64 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega
                omega)
              rw [hcA_ge]
              cases h1 : (U1.map compMask).any (fun y => y.testBit k)
              · rfl
              · obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp h1
                obtain ⟨u, huU, rfl⟩ := List.mem_map.mp hy
                have hcu64 : compMask u < 64 := by
                  have := compMask_mem_b6 (hsub u (List.mem_filter.mp huU).1).1 (hsub u (List.mem_filter.mp huU).1).2; omega
                have h6k : 64 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega
                rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcu64 h6k)] at hyk; cases hyk
        have hcT_and : ∀ z : Nat, (∀ y ∈ cF.filter (fun y => isLt cA y && !isLt y cB), isSub z y = true) → isSub z cB = true := fun z hz => by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
          cases hzk : z.testBit k
          · rfl
          · by_cases hk : k < 6
            · have hchk : (List.range 64).all (fun t => (List.range 6).all (fun i =>
                (compMask t).testBit i == !t.testBit i)) = true := by decide
              simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
              rw [hchk A1 (by omega) k hk]
              cases hAk : A1.testBit k
              · rfl
              · exfalso
                have hDk' : D1.any (fun x => x.testBit k) = true := (testBit_foldl_or D1 k).symm.trans hAk
                obtain ⟨x, hxD, hxk⟩ := List.any_eq_true.mp hDk'
                have hx' := List.mem_filter.mp hxD
                have h1 := hnonmax_lt x hx'.1 ⟨y1, hy1F, hx'.2⟩
                have h2 : isLt A1 x = false := by
                  cases h : isLt A1 x
                  · rfl
                  · exfalso
                    exact absurd (isSub_antisymm (hA1_props.1 x hxD) (Bool.and_eq_true _ _ |>.mp h).2)
                      (Ne.symm (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1))
                have hmem : compMask x ∈ cF.filter (fun y => isLt cA y && !isLt y cB) :=
                  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx'.1, rfl⟩,
                    by rw [isLt_comp_rev B1 x (by omega) (hb63 x hx'.1),
                           isLt_comp_rev x A1 (hb63 x hx'.1) (by omega), h1, h2]; rfl⟩
                have hzx := congrArg (fun t => t.testBit k) ((isSub_iff_and z (compMask x)).mp (hz _ hmem))
                simp only [Nat.testBit_and, hzk, Bool.true_and, hchk x (by have := hb63 x hx'.1; omega) k hk, hxk] at hzx
                cases hzx
            · exfalso
              have hx0' : x0 ∈ D1 := List.mem_filter.mpr ⟨hx0F, hltD0⟩
              have h1 := hnonmax_lt x0 hx0F ⟨y1, hy1F, hltD0⟩
              have h2 : isLt A1 x0 = false := by
                cases h : isLt A1 x0
                · rfl
                · exfalso
                  exact absurd (isSub_antisymm (hA1_props.1 x0 hx0') (Bool.and_eq_true _ _ |>.mp h).2)
                    (Ne.symm (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1))
              have hmem : compMask x0 ∈ cF.filter (fun y => isLt cA y && !isLt y cB) :=
                List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x0, hx0F, rfl⟩,
                  by rw [isLt_comp_rev B1 x0 (by omega) (hb63 x0 hx0F),
                         isLt_comp_rev x0 A1 (hb63 x0 hx0F) (by omega), h1, h2]; rfl⟩
              have hzx := congrArg (fun t => t.testBit k) ((isSub_iff_and z (compMask x0)).mp (hz _ hmem))
              have hc64 : compMask x0 < 64 := by have := (compMask_mem_b6 (hsub x0 hx0F).1 (hsub x0 hx0F).2).2; omega
              have h6k : 64 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega
              simp only [Nat.testBit_and, hzk, Bool.true_and, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc64 h6k)] at hzx
              cases hzx
        have hcD_ne : ∃ x ∈ cF, isSub x cA = true :=
          ⟨compMask y0, List.mem_map.mpr ⟨y0, hy0F, rfl⟩,
           by rw [isSub_comp_rev y0 B1 (hb63 y0 hy0F) (by omega)]; exact hB1_props.1 y0 (List.mem_filter.mpr ⟨hy0F, hlt0⟩)⟩
        have hcU_ne : ∃ y ∈ cF, isSub cB y = true :=
          ⟨compMask x0, List.mem_map.mpr ⟨x0, hx0F, rfl⟩,
           by rw [isSub_comp_rev A1 x0 (by omega) (hb63 x0 hx0F)]; exact hA1_props.1 x0 (List.mem_filter.mpr ⟨hx0F, hltD0⟩)⟩
        let q := canonPerm cA cB
        obtain ⟨hq, hqA, hqB⟩ := canonPerm_isPerm6_and_maps cA cB hcA_b6.1 hcA_b6.2 hcB_b6.1 hcB_b6.2 hcAB_lt
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := perm_interval_props q hq cF hcF_b6 cA cB hcA_b6 hcB_b6 hc_nm hc_nmin hcN_or hcT_and hcD_ne hcU_ne
        rw [← sumW6_map_compMask F hb63, ← sumW6_map_permMask6 q hq cF hcF_64]
        exact lambda6_canon_le_88 (cF.map (permMask6 q))
          (permMask6_nodup_of_lt64 q hq hcF_nd hcF_64)
          (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask6_mem_b6 q hq (hcF_b6 u hu).1 (hcF_b6 u hu).2)
          (map_isFishburnProp_iso (fun a ha b hb => permMask6_isLt q hq a b (hcF_64 a ha) (hcF_64 b hb)) hcF_fb)
          (permMask6 q cA) (permMask6 q cB)
          (permMask6_mem_b6 q hq hcA_b6.1 hcA_b6.2)
          (permMask6_mem_b6 q hq hcB_b6.1 hcB_b6.2)
          (by rw [permMask6_isLt q hq cA cB (by omega) (by omega)]; exact hcAB_lt)
          (by rw [permMask6_popCount6 q hq cA (by omega)]; exact hqA)
          (by rw [permMask6_popCount6 q hq cB (by omega)]; exact hqB)
          (by rw [permMask6_popCount6 q hq cA (by omega), permMask6_popCount6 q hq cB (by omega),
                  compMask_popCount6 B1 (by omega), compMask_popCount6 A1 (by omega)]; omega)
          h1 h2 h3 h4 h5 h6
  · -- No strict chains at all => F is an antichain => LYM gives sumW6 F <= 60 <= 88!
    have hac : isAntichainProp F := fun a ha b hb hne => by
      cases hc : isComp a b
      · rfl
      · exfalso; simp only [isComp, Bool.or_eq_true] at hc
        rcases hc with hab | hba
        · exact hchain ⟨a, ha, b, hb, by simp [isLt, hne, hab]⟩
        · exact hchain ⟨b, hb, a, ha, by simp [isLt, hne.symm, hba]⟩
    have := lym_antichain6 F hnd hsub hac; omega

-- ============================================================
-- UNCONDITIONAL R_3^*(B | M_2) = 6
-- ============================================================

theorem r3_star_upper_6_unconditional (c : Nat → Nat)
    (hc : ∀ x ∈ b6Domain, c x < 3)
    (hfree : ∀ k, k < 3 → isFishburnProp (b6Domain.filter (fun x => c x == k))) :
    False := by
  have hnd : b6Domain.Nodup := by show (List.range' 1 62).Nodup; decide
  have hsub : ∀ k, ∀ x ∈ b6Domain.filter (fun y => c y == k), 1 ≤ x ∧ x ≤ 62 := fun k x hx => by
    have hxm := (List.mem_filter.mp hx).1
    simp only [b6Domain, List.mem_range'] at hxm
    obtain ⟨i, hi, rfl⟩ := hxm; omega
  have h0 := lambda6_le_88 _ (hnd.filter _) (hsub 0) (hfree 0 (by omega))
  have h1 := lambda6_le_88 _ (hnd.filter _) (hsub 1) (hfree 1 (by omega))
  have h2 := lambda6_le_88 _ (hnd.filter _) (hsub 2) (hfree 2 (by omega))
  have hsplit : ∀ (L : List Nat), (∀ x ∈ L, c x < 3) →
      sumW6 (L.filter (fun x => c x == 0)) +
      sumW6 (L.filter (fun x => c x == 1)) +
      sumW6 (L.filter (fun x => c x == 2)) = sumW6 L := by
    intro L hL; induction L with
    | nil => simp [sumW6]
    | cons x xs ih =>
      have hx := hL x List.mem_cons_self
      have hxs := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
      have hcx : c x = 0 ∨ c x = 1 ∨ c x = 2 := by omega
      rcases hcx with h0' | h1' | h2'
      · simp [h0', sumW6]; omega
      · simp [h1', sumW6]; omega
      · simp [h2', sumW6]; omega
  have htot := hsplit b6Domain hc
  exact ramsey_b6_contradiction _ _ _ h0 h1 h2 htot

theorem r3_star_eq_6 :
    (R3StarLowerCert.isPartition30 = true ∧
      (R3StarLowerCert.inDomain R3StarLowerCert.c0 = true ∧
        R3StarLowerCert.inDomain R3StarLowerCert.c1 = true ∧
        R3StarLowerCert.inDomain R3StarLowerCert.c2 = true) ∧
      (R3StarLowerCert.c0.Nodup ∧ R3StarLowerCert.c1.Nodup ∧ R3StarLowerCert.c2.Nodup) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c0 → ∀ (b : Nat), b ∈ R3StarLowerCert.c0 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c0 → ∀ (d : Nat), d ∈ R3StarLowerCert.c0 →
        R3StarLowerCert.isInduced2C2 a b c d = false) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c1 → ∀ (b : Nat), b ∈ R3StarLowerCert.c1 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c1 → ∀ (d : Nat), d ∈ R3StarLowerCert.c1 →
        R3StarLowerCert.isInduced2C2 a b c d = false) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c2 → ∀ (b : Nat), b ∈ R3StarLowerCert.c2 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c2 → ∀ (d : Nat), d ∈ R3StarLowerCert.c2 →
        R3StarLowerCert.isInduced2C2 a b c d = false)) ∧
    (∀ c : Nat → Nat, (∀ x ∈ b6Domain, c x < 3) →
      (∀ k, k < 3 → isFishburnProp (b6Domain.filter (fun x => c x == k))) →
      False) :=
  ⟨R3StarLowerCert.b5_three_coloring_avoids_M2, r3_star_upper_6_unconditional⟩

end R3Exact

#print axioms R3Exact.lambda6_le_88
#print axioms R3Exact.r3_star_upper_6_unconditional
#print axioms R3Exact.r3_star_eq_6

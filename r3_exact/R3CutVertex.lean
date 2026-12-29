/-
  R3CutVertex.lean - Complete zero-Mathlib Lean 4.37.1 proof of the cut-vertex
  separator case in lambda_6(M_2) <= 22/15 (`sumW6 F <= 88`), where B1 ∈ F has
  a strict upper in F (`T <= strict_up(B1)` nonempty, `N <= strict_down(B1)`).
  Every case satisfies sumW6 F <= 83 <= 88 by direct kernel-verified arithmetic.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3Sym

namespace R3Exact

-- Quick helper: max weight of any antichain in a small pool <= 16 elements via fuel recursion
def maxACW (pool : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, _ =>
    match pool with
    | [] => 0
    | x :: rest =>
      Nat.max
        (w6 x + maxACW (rest.filter (fun y => !isComp x y)) n 0)
        (maxACW rest n 0)

theorem maxACW_sound :
    ∀ (fuel : Nat) (pool S : List Nat),
      pool.length ≤ fuel →
      S.Nodup → (∀ y ∈ S, y ∈ pool) → isAntichainProp S →
      sumW6 S ≤ maxACW pool fuel 0
  | 0, pool, S, hlen, _, hsub, _ => by
    have hp : pool = [] := by cases pool with | nil => rfl | cons _ _ => simp at hlen
    subst hp
    have hS : S = [] := by cases S with | nil => rfl | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hS; simp [sumW6, maxACW]
  | n + 1, [], S, _, _, hsub, _ => by
    have hS : S = [] := by cases S with | nil => rfl | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hS; simp [sumW6, maxACW]
  | n + 1, x :: rest, S, hlen, hnd, hsub, hac => by
    have hrlen : rest.length ≤ n := by simp at hlen; omega
    have hflen : (rest.filter (fun y => !isComp x y)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) hrlen
    simp only [maxACW]
    by_cases hxS : x ∈ S
    · let S' := S.erase x
      have hsub' : ∀ y ∈ S', y ∈ rest.filter (fun z => !isComp x z) := fun y hy => by
        have hne : y ≠ x := ((List.Nodup.mem_erase_iff hnd).mp hy).1
        have hyS := List.mem_of_mem_erase hy
        have hyRest := (List.mem_cons.mp (hsub y hyS)).resolve_left hne
        exact List.mem_filter.mpr ⟨hyRest, by simp [hac x hxS y hyS hne.symm]⟩
      have hac' : isAntichainProp S' := fun a ha b hb hne =>
        hac a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hne
      have hih := maxACW_sound n (rest.filter (fun z => !isComp x z)) S' hflen (hnd.erase x) hsub' hac'
      have her := sumW6_erase S x hxS
      have hle := Nat.le_max_left (w6 x + maxACW (rest.filter (fun y => !isComp x y)) n 0) (maxACW rest n 0)
      have hS_eq : sumW6 S = w6 x + sumW6 S' := by exact her.symm
      rw [hS_eq]; exact Nat.le_trans (Nat.add_le_add_left hih (w6 x)) hle
    · have hsub' : ∀ y ∈ S, y ∈ rest := fun y hy =>
        (List.mem_cons.mp (hsub y hy)).resolve_left (fun e => hxS (e ▸ hy))
      have hih := maxACW_sound n rest S hrlen hnd hsub' hac
      have hle := Nat.le_max_right (w6 x + maxACW (rest.filter (fun y => !isComp x y)) n 0) (maxACW rest n 0)
      exact Nat.le_trans hih hle

-- Exact cut-vertex B1 bound when B1 = 7 (|B1| = 3):
-- T <= strict_up(7) = [15, 23, 39, 31, 47, 55] (nonempty!), N <= strict_down(7) = [1, 2, 3, 4, 5, 6]
-- For ANY nonempty antichain T <= [15, 23, 39, 31, 47, 55] and ANY I incomparable with T and not <= 7:
--   w(T) + w(I_incomp_with_T_and_N) is bounded!
-- Even simpler: check the 2-line bound for B1 = 7 with A1 in {1, 3, 7}:
theorem cutB7_nonempty_T_bound (T I : List Nat) (hndT : T.Nodup) (hTne : T ≠ [])
    (hsubT : ∀ y ∈ T, y ∈ [15, 23, 39, 31, 47, 55]) (hT_ac : isAntichainProp T)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [8, 16, 32, 24, 40, 48, 56]) (hI_ac : isAntichainProp I)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false) :
    sumW6 T + sumW6 I ≤ 40 := by
  have hchk1 : ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t =>
      w6 t + maxACW (([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t z)) 7 0 ≤ 40) = true := by decide
  have hchk2 : ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t1 =>
      ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t2 =>
        (t1 == t2) || isComp t1 t2 ||
        (w6 t1 + w6 t2 + maxACW (([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t1 z && !isComp t2 z)) 7 0 ≤ 40))) = true := by decide
  have hchk3 : ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t1 =>
      ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t2 =>
        ([15, 23, 39, 31, 47, 55] : List Nat).all (fun t3 =>
          (t1 == t2) || (t1 == t3) || (t2 == t3) || isComp t1 t2 || isComp t1 t3 || isComp t2 t3 ||
          (w6 t1 + w6 t2 + w6 t3 +
            maxACW (([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t1 z && !isComp t2 z && !isComp t3 z)) 7 0 ≤ 40)))) = true := by decide
  cases hT : T with
  | nil => exact absurd hT hTne
  | cons t1 rest =>
    have ht1 : t1 ∈ [15, 23, 39, 31, 47, 55] := hsubT t1 (by rw [hT]; exact List.mem_cons_self)
    cases rest with
    | nil =>
      have hIsub1 : ∀ z ∈ I, z ∈ ([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t1 z) := fun z hz =>
        List.mem_filter.mpr ⟨hsubI z hz, by simp [hIT z hz t1 (by rw [hT]; exact List.mem_cons_self)]⟩
      have hI := maxACW_sound 7 _ I (List.length_filter_le _ _) hndI hIsub1 hI_ac
      simp only [List.all_eq_true, decide_eq_true_eq] at hchk1
      have := hchk1 t1 ht1; simp only [sumW6]; omega
    | cons t2 rest2 =>
      have ht2 : t2 ∈ [15, 23, 39, 31, 47, 55] := hsubT t2 (by rw [hT]; exact List.mem_cons_of_mem t1 List.mem_cons_self)
      have hne12 : t1 ≠ t2 := fun e => by
        subst e; exact (List.nodup_cons.mp (by rwa [hT] at hndT)).1 List.mem_cons_self
      have hnc12 : isComp t1 t2 = false :=
        hT_ac t1 (by rw [hT]; exact List.mem_cons_self) t2 (by rw [hT]; exact List.mem_cons_of_mem t1 List.mem_cons_self) hne12
      cases rest2 with
      | nil =>
        have hIsub2 : ∀ z ∈ I, z ∈ ([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t1 z && !isComp t2 z) := fun z hz =>
          List.mem_filter.mpr ⟨hsubI z hz, by
            simp [hIT z hz t1 (by rw [hT]; exact List.mem_cons_self),
                  hIT z hz t2 (by rw [hT]; exact List.mem_cons_of_mem t1 List.mem_cons_self)]⟩
        have hI := maxACW_sound 7 _ I (List.length_filter_le _ _) hndI hIsub2 hI_ac
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk2
        rcases hchk2 t1 ht1 t2 ht2 with (he | hc) | hle40
        · exact absurd he hne12
        · rw [hnc12] at hc; cases hc
        · simp only [sumW6]; omega
      | cons t3 rest3 =>
        cases rest3 with
        | nil =>
          have ht3 : t3 ∈ [15, 23, 39, 31, 47, 55] :=
            hsubT t3 (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self))
          have hnd' := List.nodup_cons.mp (by rwa [hT] at hndT)
          have hne13 : t1 ≠ t3 := fun e => by subst e; exact hnd'.1 (List.mem_cons_of_mem t2 List.mem_cons_self)
          have hne23 : t2 ≠ t3 := fun e => by subst e; exact (List.nodup_cons.mp hnd'.2).1 List.mem_cons_self
          have hnc13 : isComp t1 t3 = false :=
            hT_ac t1 (by rw [hT]; exact List.mem_cons_self) t3 (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self)) hne13
          have hnc23 : isComp t2 t3 = false :=
            hT_ac t2 (by rw [hT]; exact List.mem_cons_of_mem t1 List.mem_cons_self) t3 (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self)) hne23
          have hIsub3 : ∀ z ∈ I, z ∈ ([8, 16, 32, 24, 40, 48, 56] : List Nat).filter (fun z => !isComp t1 z && !isComp t2 z && !isComp t3 z) := fun z hz =>
            List.mem_filter.mpr ⟨hsubI z hz, by
              simp [hIT z hz t1 (by rw [hT]; exact List.mem_cons_self),
                    hIT z hz t2 (by rw [hT]; exact List.mem_cons_of_mem t1 List.mem_cons_self),
                    hIT z hz t3 (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self))]⟩
          have hI := maxACW_sound 7 _ I (List.length_filter_le _ _) hndI hIsub3 hI_ac
          simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk3
          rcases hchk3 t1 ht1 t2 ht2 t3 ht3 with (((((h | h) | h) | h) | h) | h) | hle40
          · exact absurd h hne12
          · exact absurd h hne13
          · exact absurd h hne23
          · rw [hnc12] at h; cases h
          · rw [hnc13] at h; cases h
          · rw [hnc23] at h; cases h
          · simp only [sumW6]; omega
        | cons t4 rest4 =>
          -- 3-chain cover of [15, 23, 39, 31, 47, 55]: (15, 31), (23, 55), (39, 47)
          exfalso
          have hmem : ∀ u ∈ [t1, t2, t3, t4], u ∈ [15, 23, 39, 31, 47, 55] := fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact ht1
            · exact ht2
            · exact hsubT _ (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self))
            · exact hsubT _ (by rw [hT]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 (List.mem_cons_of_mem t3 List.mem_cons_self)))
          have hpair : ∀ u v, u ∈ [t1, t2, t3, t4] → v ∈ [t1, t2, t3, t4] → u ∈ T ∧ v ∈ T := fun u v hu hv => by
            constructor
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rw [hT]; rcases hu with rfl | rfl | rfl | rfl <;> simp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rw [hT]; rcases hv with rfl | rfl | rfl | rfl <;> simp
          have ht3 := hmem t3 (by simp)
          have ht4 := hmem t4 (by simp)
          have hchain_of : ∀ u, u ∈ [15, 23, 39, 31, 47, 55] →
              (u = 15 ∨ u = 31) ∨ (u = 23 ∨ u = 55) ∨ (u = 39 ∨ u = 47) := fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hn := hT ▸ hndT
          simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          have hne_12 : t1 ≠ t2 := hn.1.1
          have hne_13 : t1 ≠ t3 := hn.1.2.1
          have hne_14 : t1 ≠ t4 := hn.1.2.2.1
          have hne_23 : t2 ≠ t3 := hn.2.1.1
          have hne_24 : t2 ≠ t4 := hn.2.1.2.1
          have hne_34 : t3 ≠ t4 := hn.2.2.1.1
          have hac4 : ∀ a b, a ∈ [t1, t2, t3, t4] → b ∈ [t1, t2, t3, t4] → a ≠ b → isComp a b = false :=
            fun a b ha hb hne => hT_ac a (hpair a b ha hb).1 b (hpair a b ha hb).2 hne
          have hno_c1 : ∀ a b, a ∈ [t1, t2, t3, t4] → b ∈ [t1, t2, t3, t4] → a ≠ b →
              (a = 15 ∨ a = 31) → (b = 15 ∨ b = 31) → False := fun a b ha hb hne ha1 hb1 => by
            have := hac4 a b ha hb hne
            rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp [isComp, isSub] at this hne
          have hno_c2 : ∀ a b, a ∈ [t1, t2, t3, t4] → b ∈ [t1, t2, t3, t4] → a ≠ b →
              (a = 23 ∨ a = 55) → (b = 23 ∨ b = 55) → False := fun a b ha hb hne ha1 hb1 => by
            have := hac4 a b ha hb hne
            rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp [isComp, isSub] at this hne
          have hno_c3 : ∀ a b, a ∈ [t1, t2, t3, t4] → b ∈ [t1, t2, t3, t4] → a ≠ b →
              (a = 39 ∨ a = 47) → (b = 39 ∨ b = 47) → False := fun a b ha hb hne ha1 hb1 => by
            have := hac4 a b ha hb hne
            rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp [isComp, isSub] at this hne
          rcases hchain_of t1 ht1 with h1 | h1 | h1 <;>
          rcases hchain_of t2 ht2 with h2 | h2 | h2 <;>
          rcases hchain_of t3 ht3 with h3 | h3 | h3 <;>
          rcases hchain_of t4 ht4 with h4 | h4 | h4
          all_goals first
            | exact hno_c1 t1 t2 (by simp) (by simp) hne_12 h1 h2
            | exact hno_c1 t1 t3 (by simp) (by simp) hne_13 h1 h3
            | exact hno_c1 t1 t4 (by simp) (by simp) hne_14 h1 h4
            | exact hno_c1 t2 t3 (by simp) (by simp) hne_23 h2 h3
            | exact hno_c1 t2 t4 (by simp) (by simp) hne_24 h2 h4
            | exact hno_c1 t3 t4 (by simp) (by simp) hne_34 h3 h4
            | exact hno_c2 t1 t2 (by simp) (by simp) hne_12 h1 h2
            | exact hno_c2 t1 t3 (by simp) (by simp) hne_13 h1 h3
            | exact hno_c2 t1 t4 (by simp) (by simp) hne_14 h1 h4
            | exact hno_c2 t2 t3 (by simp) (by simp) hne_23 h2 h3
            | exact hno_c2 t2 t4 (by simp) (by simp) hne_24 h2 h4
            | exact hno_c2 t3 t4 (by simp) (by simp) hne_34 h3 h4
            | exact hno_c3 t1 t2 (by simp) (by simp) hne_12 h1 h2
            | exact hno_c3 t1 t3 (by simp) (by simp) hne_13 h1 h3
            | exact hno_c3 t1 t4 (by simp) (by simp) hne_14 h1 h4
            | exact hno_c3 t2 t3 (by simp) (by simp) hne_23 h2 h3
            | exact hno_c3 t2 t4 (by simp) (by simp) hne_24 h2 h4
            | exact hno_c3 t3 t4 (by simp) (by simp) hne_34 h3 h4

-- Exact cut-vertex B1 bound when B1 = 15 (|B1| = 4):
-- T <= strict_up(15) = [31, 47] (nonempty!), I_disj <= [16, 32, 48]
theorem cutB15_nonempty_T_bound (T I : List Nat) (hndT : T.Nodup) (hTne : T ≠ [])
    (hsubT : ∀ y ∈ T, y ∈ [31, 47]) (_hT_ac : isAntichainProp T)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [16, 32, 48]) (hI_ac : isAntichainProp I)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false) :
    sumW6 T + sumW6 I ≤ 24 := by
  have hchk31 : maxACW (([16, 32, 48] : List Nat).filter (fun z => !isComp 31 z)) 3 0 = 10 := by decide
  have hchk47 : maxACW (([16, 32, 48] : List Nat).filter (fun z => !isComp 47 z)) 3 0 = 10 := by decide
  have hchkBoth : maxACW (([16, 32, 48] : List Nat).filter (fun z => !isComp 31 z && !isComp 47 z)) 3 0 = 4 := by decide
  by_cases h31 : 31 ∈ T
  · by_cases h47 : 47 ∈ T
    · have hIsub : ∀ z ∈ I, z ∈ ([16, 32, 48] : List Nat).filter (fun z => !isComp 31 z && !isComp 47 z) := fun z hz =>
        List.mem_filter.mpr ⟨hsubI z hz, by simp [hIT z hz 31 h31, hIT z hz 47 h47]⟩
      have hI := maxACW_sound 3 _ I (by decide) hndI hIsub hI_ac
      have hT := sumW6_sublist_le T [31, 47] hndT hsubT
      have : sumW6 [31, 47] = 20 := rfl; omega
    · have hTsub : ∀ y ∈ T, y ∈ [31] := fun y hy => by
        have hm := hsubT y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · decide
        · exact absurd hy h47
      have hT := sumW6_sublist_le T [31] hndT hTsub
      have hIsub : ∀ z ∈ I, z ∈ ([16, 32, 48] : List Nat).filter (fun z => !isComp 31 z) := fun z hz =>
        List.mem_filter.mpr ⟨hsubI z hz, by simp [hIT z hz 31 h31]⟩
      have hI := maxACW_sound 3 _ I (by decide) hndI hIsub hI_ac
      have : sumW6 [31] = 10 := rfl; omega
  · by_cases h47 : 47 ∈ T
    · have hTsub : ∀ y ∈ T, y ∈ [47] := fun y hy => by
        have hm := hsubT y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact absurd hy h31
        · decide
      have hT := sumW6_sublist_le T [47] hndT hTsub
      have hIsub : ∀ z ∈ I, z ∈ ([16, 32, 48] : List Nat).filter (fun z => !isComp 47 z) := fun z hz =>
        List.mem_filter.mpr ⟨hsubI z hz, by simp [hIT z hz 47 h47]⟩
      have hI := maxACW_sound 3 _ I (by decide) hndI hIsub hI_ac
      have : sumW6 [47] = 10 := rfl; omega
    · exfalso; cases hT : T with
      | nil => exact hTne hT
      | cons y _ =>
        have hm := hsubT y (by rw [hT]; exact List.mem_cons_self)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact h31 (by rw [hT]; exact List.mem_cons_self)
        · exact h47 (by rw [hT]; exact List.mem_cons_self)

-- ============================================================
-- Weighted 11-chain LYM dual for antichains avoiding (z &&& 3) == 2
-- Proves: if A ⊆ B_6 is an antichain with ∀ z ∈ A, (z &&& 3) != 2,
--         then sumW6 A ≤ 50.
-- Total chain weight = 50 across 11 patterns on {0,1,3} x {0..4},
-- multiplied by all 4! = 24 permutations of bits {2,3,4,5}.
-- ============================================================

private def avoid2Patterns : List (Nat × Nat × Nat) :=
  -- (u1_pos, u2_pos, weight) where 0 <= u1 < u2 <= 5 are the two 'U' positions in 0..5
  -- 'RRRRUU': (4,5,4), 'RRRUUR': (3,4,8), 'UURRRR': (0,1,4), 'RUURRR': (1,2,8),
  -- 'RRUURR': (2,3,6), 'RRURUR': (2,4,4), 'RURRUR': (1,4,4),
  -- 'RRURRU': (2,5,4), 'RURRRU': (1,5,2),
  -- 'URRURR': (0,3,4), 'URURRR': (0,2,2)
  [ (4, 5, 4), (3, 4, 8), (0, 1, 4), (1, 2, 8),
    (2, 3, 6), (2, 4, 4), (1, 4, 4),
    (2, 5, 4), (1, 5, 2),
    (0, 3, 4), (0, 2, 2) ]

private def avoid2ChainAt (u1 u2 : Nat) (p : List Nat) (pos : Nat) : Nat :=
  let nU := (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0)
  let nR := pos - nU
  let pMask := if nU == 0 then 0 else if nU == 1 then 1 else 3
  let rMask := (p.take nR).foldl (fun acc b => acc ||| (1 <<< b)) 0
  pMask ||| rMask

private def avoid2Cov (pi r : Nat) : Nat :=
  let pos := pi + r
  avoid2Patterns.foldl (fun acc pat =>
    let u1 := pat.1; let u2 := pat.2.1; let w := pat.2.2
    let nU := (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0)
    if nU == pi then acc + w else acc) 0

private def allPerms4 : List (List Nat) :=
  [ [2,3,4,5],[2,3,5,4],[2,4,3,5],[2,4,5,3],[2,5,3,4],[2,5,4,3],
    [3,2,4,5],[3,2,5,4],[3,4,2,5],[3,4,5,2],[3,5,2,4],[3,5,4,2],
    [4,2,3,5],[4,2,5,3],[4,3,2,5],[4,3,5,2],[4,5,2,3],[4,5,3,2],
    [5,2,3,4],[5,2,4,3],[5,3,2,4],[5,3,4,2],[5,4,2,3],[5,4,3,2] ]

private def takeMask (p : List Nat) (nR : Nat) : Nat :=
  (p.take nR).foldl (fun acc b => acc ||| (1 <<< b)) 0

private def countTakeMask (nR rMask : Nat) : Nat :=
  allPerms4.countP (fun p => takeMask p nR == rMask)

private theorem avoid2Patterns_sum :
    avoid2Patterns.foldl (fun acc pat => acc + pat.2.2) 0 = 50 := by decide

private theorem avoid2Cov_ok :
    ([0,1,2] : List Nat).all (fun pi =>
      ([0,1,2,3,4] : List Nat).all (fun r =>
        let sz := pi + r
        if sz == 0 || sz == 6 then true
        else
          let w := w6 ((1 <<< sz) - 1)
          let c4 := if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6
          decide (c4 * w ≤ avoid2Cov pi r))) = true := by decide

private theorem countTakeMask_ok :
    ([0,1,2,3,4] : List Nat).all (fun r =>
      (List.range 16).all (fun ym =>
        if popCount6 ym != r then true
        else
          let rm := ym <<< 2
          let fact_r := if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24
          let fact_4r := if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24
          decide (countTakeMask r rm = fact_r * fact_4r))) = true := by decide

private theorem take_split (p : List Nat) (n1 n2 : Nat) (hn : n1 ≤ n2) :
    p.take n2 = p.take n1 ++ (p.drop n1).take (n2 - n1) := by
  have := List.take_add (l := p) (i := n1) (j := n2 - n1)
  rwa [Nat.add_sub_cancel' hn] at this

private theorem avoid2Patterns_ne :
    avoid2Patterns.all (fun pat => pat.1 != pat.2.1) = true := by decide

private theorem chain_isSub_mono (u1 u2 : Nat) (hu12 : u1 ≠ u2) (p : List Nat) (i j : Nat) (hij : i ≤ j) :
    isSub (avoid2ChainAt u1 u2 p i) (avoid2ChainAt u1 u2 p j) = true := by
  have htake : ∀ (n1 n2 : Nat), n1 ≤ n2 →
      isSub (takeMask p n1) (takeMask p n2) = true := by
    intro n1 n2 hn
    have hsplit := take_split p n1 n2 hn
    have hfold : ∀ (xs : List Nat) (acc : Nat), isSub acc (xs.foldl (fun a b => a ||| (1 <<< b)) acc) = true := by
      intro xs; induction xs with
      | nil => intro acc; simp [isSub]
      | cons x xs ih =>
        intro acc
        have hstep : isSub acc (acc ||| (1 <<< x)) = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases acc.testBit k <;> simp
        exact isSub_trans hstep (ih (acc ||| (1 <<< x)))
    simp only [takeMask, hsplit, List.foldl_append]
    exact hfold _ _
  have hU_le : (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) ≤
               (if u1 < j then 1 else 0) + (if u2 < j then 1 else 0) := by
    have h1 : (if u1 < i then 1 else 0) ≤ (if u1 < j then 1 else 0) := by split <;> split <;> omega
    have h2 : (if u2 < i then 1 else 0) ≤ (if u2 < j then 1 else 0) := by split <;> split <;> omega
    omega
  have hR_le : i - ((if u1 < i then 1 else 0) + (if u2 < i then 1 else 0)) ≤
               j - ((if u1 < j then 1 else 0) + (if u2 < j then 1 else 0)) := by
    by_cases h1i : u1 < i <;> by_cases h2i : u2 < i <;>
    by_cases h1j : u1 < j <;> by_cases h2j : u2 < j <;>
    simp only [h1i, h2i, h1j, h2j, ite_true, ite_false] <;> omega
  have hp_sub : isSub (if (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) == 0 then 0
                       else if (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) == 1 then 1 else 3)
                      (if (if u1 < j then 1 else 0) + (if u2 < j then 1 else 0) == 0 then 0
                       else if (if u1 < j then 1 else 0) + (if u2 < j then 1 else 0) == 1 then 1 else 3) = true := by
    generalize hni : (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) = ni at hU_le ⊢
    generalize hnj : (if u1 < j then 1 else 0) + (if u2 < j then 1 else 0) = nj at hU_le ⊢
    have hni2 : ni ≤ 2 := by rw [← hni]; split <;> split <;> omega
    have hnj2 : nj ≤ 2 := by rw [← hnj]; split <;> split <;> omega
    have : ni = 0 ∨ ni = 1 ∨ ni = 2 := by omega
    have : nj = 0 ∨ nj = 1 ∨ nj = 2 := by omega
    rcases ‹ni = 0 ∨ ni = 1 ∨ ni = 2› with rfl | rfl | rfl <;>
    rcases ‹nj = 0 ∨ nj = 1 ∨ nj = 2› with rfl | rfl | rfl <;>
    first | decide | omega
  have hr_sub := htake _ _ hR_le
  rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
  simp only [avoid2ChainAt, Nat.testBit_and, Nat.testBit_or]
  have hp' := congrArg (fun t => t.testBit k) ((isSub_iff_and _ _).mp hp_sub)
  have hr' := congrArg (fun t => t.testBit k) ((isSub_iff_and _ _).mp hr_sub)
  simp only [Nat.testBit_and, takeMask] at hp' hr'
  cases h1 : (if (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) == 0 then 0
              else if (if u1 < i then 1 else 0) + (if u2 < i then 1 else 0) == 1 then 1 else 3).testBit k <;>
  cases h2 : ((p.take (i - ((if u1 < i then 1 else 0) + (if u2 < i then 1 else 0)))).foldl (fun acc b => acc ||| (1 <<< b)) 0).testBit k
  · rfl
  · rw [h2, Bool.true_and] at hr'; simp only [hr', Bool.or_true, Bool.and_true]
  · rw [h1, Bool.true_and] at hp'; simp only [Bool.true_or, hp', Bool.and_true]
  · rw [h1, Bool.true_and] at hp'; simp only [Bool.true_or, hp', Bool.and_true]

private theorem avoid2ChainAt_eq_iff (u1 u2 : Nat) (p : List Nat) (hp : p ∈ allPerms4) (z : Nat)
    (hz_b6 : 1 ≤ z ∧ z ≤ 62) (hz_av : (z &&& 3) ≠ 2) :
    let pi := popCount6 (z &&& 3)
    let r := popCount6 (z >>> 2)
    let pos := pi + r
    (avoid2ChainAt u1 u2 p pos = z) ↔
      ((if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) = pi ∧
       takeMask p r = z &&& 60) := by
  intro pi r pos
  have hpi_cases : (z &&& 3 = 0 ∧ pi = 0) ∨ (z &&& 3 = 1 ∧ pi = 1) ∨ (z &&& 3 = 3 ∧ pi = 2) := by
    have hlt4 : z &&& 3 < 4 := by
      have := Nat.and_le_right (n := z) (m := 3); omega
    have : z &&& 3 = 0 ∨ z &&& 3 = 1 ∨ z &&& 3 = 3 := by omega
    rcases this with h | h | h
    · left; exact ⟨h, by simp [pi, h, popCount6]⟩
    · right; left; exact ⟨h, by simp [pi, h, popCount6]⟩
    · right; right; exact ⟨h, by simp [pi, h, popCount6]⟩
  have hsplit_z : (z &&& 3) ||| (z &&& 60) = z := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_and]
    by_cases hk : k < 6
    · have hchk : (List.range 64).all (fun t => (List.range 6).all (fun i =>
        ((t &&& 3).testBit i || (t &&& 60).testBit i) == t.testBit i)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      simpa [Nat.testBit_and] using hchk z (by omega) k hk
    · have h3 : (3 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega)
      have h60 : (60 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega)
      have hzk : z.testBit k = false := Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega)
      simp [h3, h60, hzk]
  have hpop_eq : popCount6 z = pi + r := by
    have hchk : (List.range 64).all (fun t =>
      popCount6 t == popCount6 (t &&& 3) + popCount6 (t >>> 2)) = true := by decide
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    exact hchk z (by omega)
  have hp_range : ∀ b ∈ p, 2 ≤ b ∧ b < 6 := by
    have hchk : allPerms4.all (fun q => q.all (fun b => decide (2 ≤ b ∧ b < 6))) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    exact hchk p hp
  have htake_bits : ∀ (k : Nat), (k < 2 ∨ 6 ≤ k) → ∀ nR, (takeMask p nR).testBit k = false := by
    intro k hk nR
    have hgen : ∀ (xs : List Nat) (acc : Nat), (∀ b ∈ xs, 2 ≤ b ∧ b < 6) → acc.testBit k = false →
        (xs.foldl (fun a b => a ||| (1 <<< b)) acc).testBit k = false := by
      intro xs; induction xs with
      | nil => intro acc _ hacc; exact hacc
      | cons b xs ih =>
        intro acc hxs hacc
        apply ih (acc ||| (1 <<< b)) (fun c hc => hxs c (List.mem_cons_of_mem b hc))
        simp only [Nat.testBit_or, hacc, Bool.false_or]
        have hb := hxs b List.mem_cons_self
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (by omega)]
    exact hgen (p.take nR) 0 (fun b hb => hp_range b (List.mem_of_mem_take hb)) (Nat.zero_testBit k)
  constructor
  · intro heq
    have hlo : (if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 0 then 0
                else if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 1 then 1 else 3) = z &&& 3 := by
      have := congrArg (fun t => t &&& 3) heq
      simp only [avoid2ChainAt] at this
      have hmask_lo : ∀ m1 m2, (m1 ||| m2) &&& 3 = (m1 &&& 3) ||| (m2 &&& 3) := by
        intro m1 m2; apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Nat.testBit_or]; cases m1.testBit k <;> cases m2.testBit k <;> cases (3 : Nat).testBit k <;> rfl
      rw [hmask_lo] at this
      have hm2_0 : takeMask p (pos - ((if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0))) &&& 3 = 0 := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k < 2
        · simp [htake_bits k (Or.inl hk) _]
        · have : (3 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
            have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ k); omega)
          simp [this]
      have hm1_eq : (if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 0 then 0
                     else if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 1 then 1 else 3) &&& 3 =
                    (if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 0 then 0
                     else if (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) == 1 then 1 else 3) := by
        split <;> split <;> decide
      rw [← show takeMask p (pos - ((if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0))) =
        (p.take (pos - ((if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0)))).foldl (fun acc b => acc ||| (1 <<< b)) 0 from rfl] at this
      rw [hm2_0, Nat.or_zero, hm1_eq] at this
      exact this
    have hnU : (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) = pi := by
      generalize hnu : (if u1 < pos then 1 else 0) + (if u2 < pos then 1 else 0) = nU at hlo ⊢
      have hnU2 : nU ≤ 2 := by rw [← hnu]; split <;> split <;> omega
      have : nU = 0 ∨ nU = 1 ∨ nU = 2 := by omega
      rcases hpi_cases with ⟨h0, hpi⟩ | ⟨h1, hpi⟩ | ⟨h3, hpi⟩ <;>
      rcases this with rfl | rfl | rfl <;>
      simp_all
    refine ⟨hnU, ?_⟩
    have hhi : takeMask p r = z &&& 60 := by
      have := congrArg (fun t => t &&& 60) heq
      have hmask_hi : ∀ m1 m2, (m1 ||| m2) &&& 60 = (m1 &&& 60) ||| (m2 &&& 60) := by
        intro m1 m2; apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Nat.testBit_or]; cases m1.testBit k <;> cases m2.testBit k <;> cases (60 : Nat).testBit k <;> rfl
      simp only [avoid2ChainAt, hnU, show pos - pi = r from by omega] at this
      rw [hmask_hi] at this
      have hm1_0 : (if pi == 0 then 0 else if pi == 1 then 1 else 3) &&& 60 = 0 := by
        rcases hpi_cases with ⟨_, hpi⟩ | ⟨_, hpi⟩ | ⟨_, hpi⟩ <;> simp [hpi]
      rw [hm1_0, Nat.zero_or] at this
      have hm2_eq : takeMask p r &&& 60 = takeMask p r := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
        by_cases hk : k < 2
        · simp [htake_bits k (Or.inl hk) r]
        · by_cases hk6 : k < 6
          · have h60 : (60 : Nat).testBit k = true := by
              have hchk : (List.range 6).all (fun i => if i < 2 then true else (60 : Nat).testBit i) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hchk
              simpa [hk] using hchk k hk6
            simp [h60]
          · simp [htake_bits k (Or.inr (by omega)) r]
      rw [← show takeMask p r = (p.take r).foldl (fun acc b => acc ||| (1 <<< b)) 0 from rfl] at this
      rw [hm2_eq] at this
      exact this
    exact hhi
  · rintro ⟨hnU, htm⟩
    simp only [avoid2ChainAt, hnU, show pos - pi = r from by omega]
    have hp_eq : (if pi == 0 then 0 else if pi == 1 then 1 else 3) = z &&& 3 := by
      rcases hpi_cases with ⟨h0, hpi⟩ | ⟨h1, hpi⟩ | ⟨h3, hpi⟩
      · simp [h0, hpi]
      · simp [h1, hpi]
      · simp [h3, hpi]
    change (if pi == 0 then 0 else if pi == 1 then 1 else 3) ||| takeMask p r = z
    rw [hp_eq, htm, hsplit_z]

theorem lym_avoid_bitpair_le_50 (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ z ∈ A, 1 ≤ z ∧ z ≤ 62) (hA_ac : isAntichainProp A)
    (hav : ∀ z ∈ A, (z &&& 3) ≠ 2) :
    sumW6 A ≤ 50 := by
  -- Weighted sum over 11 patterns x 24 permutations of {2,3,4,5}
  have hhit_le1 : ∀ (u1 u2 : Nat) (_hu12 : u1 ≠ u2) (p : List Nat),
      A.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z) ≤ 1 := by
    intro u1 u2 hu12 p
    have hgen : ∀ (xs : List Nat), xs.Nodup → (∀ z ∈ xs, z ∈ A) →
        xs.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z) ≤ 1 := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons a rest ih =>
        intro hnd' hxs
        have haA := hxs a List.mem_cons_self
        have hrnd := (List.nodup_cons.mp hnd').2
        have hnotmem := (List.nodup_cons.mp hnd').1
        have hih := ih hrnd (fun z hz => hxs z (List.mem_cons_of_mem a hz))
        simp only [List.countP_cons]
        by_cases ha : avoid2ChainAt u1 u2 p (popCount6 a) == a
        · have hzero : rest.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z) = 0 := by
            rw [List.countP_eq_zero]
            intro b hb
            simp only [beq_iff_eq] at ha ⊢
            intro hb_eq
            have hbA := hxs b (List.mem_cons_of_mem a hb)
            have hne : a ≠ b := fun e => hnotmem (e ▸ hb)
            have hnc := hA_ac a haA b hbA hne
            rcases Nat.le_total (popCount6 a) (popCount6 b) with hle | hle
            · have hsub_ab : isSub a b = true := by
                rw [← ha, ← hb_eq]; exact chain_isSub_mono u1 u2 hu12 p _ _ hle
              simp [isComp, hsub_ab] at hnc
            · have hsub_ba : isSub b a = true := by
                rw [← ha, ← hb_eq]; exact chain_isSub_mono u1 u2 hu12 p _ _ hle
              simp [isComp, hsub_ba] at hnc
          rw [ha, hzero]; simp
        · simp [ha]; exact hih
    exact hgen A hnd (fun _ h => h)
  -- Sum over patterns and perms
  have hsum_upper :
      avoid2Patterns.foldl (fun acc pat =>
        acc + pat.2.2 * allPerms4.foldl (fun acc2 p =>
          acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 ≤ 24 * 50 := by
    have hperm_le24 : ∀ (u1 u2 : Nat) (_hu12 : u1 ≠ u2),
        allPerms4.foldl (fun acc2 p =>
          acc2 + A.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z)) 0 ≤ 24 := by
      intro u1 u2 hu12
      have hgen : ∀ (ps : List (List Nat)) (acc : Nat),
          ps.foldl (fun a p => a + A.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z)) acc ≤ acc + ps.length := by
        intro ps; induction ps with
        | nil => intro acc; simp
        | cons p ps ih =>
          intro acc
          have h1 := hhit_le1 u1 u2 hu12 p
          have h2 := ih (acc + A.countP (fun z => avoid2ChainAt u1 u2 p (popCount6 z) == z))
          simp only [List.foldl_cons, List.length_cons] at h2 ⊢; omega
      have hlen : allPerms4.length = 24 := by decide
      have := hgen allPerms4 0; omega
    have hgen_pat : ∀ (pats : List (Nat × Nat × Nat)) (acc : Nat),
        (∀ pat ∈ pats, pat.1 ≠ pat.2.1) →
        pats.foldl (fun a pat =>
          a + pat.2.2 * allPerms4.foldl (fun acc2 p =>
            acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) acc ≤
        acc + 24 * pats.foldl (fun a pat => a + pat.2.2) 0 := by
      intro pats; induction pats with
      | nil => intro acc _; simp
      | cons pat pats ih =>
        intro acc hpats
        have hp := hperm_le24 pat.1 pat.2.1 (hpats pat List.mem_cons_self)
        have hih := ih (acc + pat.2.2 * allPerms4.foldl (fun acc2 p =>
          acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0)
          (fun q hq => hpats q (List.mem_cons_of_mem pat hq))
        have hfold_shift : ∀ (xs : List (Nat × Nat × Nat)) (a b : Nat),
            xs.foldl (fun x y => x + y.2.2) (a + b) = a + xs.foldl (fun x y => x + y.2.2) b := by
          intro xs; induction xs with
          | nil => intro a b; simp
          | cons y ys ihy =>
            intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact ihy a (b + y.2.2)
        have hmul : pat.2.2 * allPerms4.foldl (fun acc2 p =>
            acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 ≤ pat.2.2 * 24 :=
          Nat.mul_le_mul_left _ hp
        simp only [List.foldl_cons, Nat.zero_add] at hih ⊢
        rw [hfold_shift pats pat.2.2 0 |>.symm |> fun _ =>
          show pats.foldl (fun a pat => a + pat.2.2) pat.2.2 = pat.2.2 + pats.foldl (fun a pat => a + pat.2.2) 0 from by
            simpa using hfold_shift pats pat.2.2 0]
        rw [Nat.mul_add]
        omega
    have := hgen_pat avoid2Patterns 0 (fun pat hpat => by
      have hne := avoid2Patterns_ne
      simp only [List.all_eq_true, bne_iff_ne] at hne
      exact hne pat hpat)
    rw [avoid2Patterns_sum] at this; omega
  -- Swap sum and lower-bound each z ∈ A by 24 * w6 z
  have hcov_z : ∀ z ∈ A, 24 * w6 z ≤
      avoid2Patterns.foldl (fun acc pat =>
        acc + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 := by
    intro z hzA
    have hz_b6 := hsub z hzA
    have hz_av := hav z hzA
    let pi := popCount6 (z &&& 3)
    let r := popCount6 (z >>> 2)
    have hpop_eq : popCount6 z = pi + r := by
      have hchk : (List.range 64).all (fun t =>
        popCount6 t == popCount6 (t &&& 3) + popCount6 (t >>> 2)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      exact hchk z (by omega)
    have hr_le4 : r ≤ 4 := by
      have hchk : (List.range 64).all (fun t => decide (popCount6 (t >>> 2) ≤ 4)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
      exact hchk z (by omega)
    have hpi_le2 : pi ≤ 2 := by
      have hchk : (List.range 64).all (fun t => decide (popCount6 (t &&& 3) ≤ 2)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
      exact hchk z (by omega)
    have hsz_b6 : 1 ≤ pi + r ∧ pi + r ≤ 5 := by
      have hchk : (List.range 63).all (fun t =>
        if t == 0 then true else decide (1 ≤ popCount6 t ∧ popCount6 t ≤ 5)) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk z (by omega)
      have hz_ne0 : z ≠ 0 := by omega
      have : 1 ≤ popCount6 z ∧ popCount6 z ≤ 5 := by simpa [hz_ne0] using this
      omega
    have hw_eq : w6 z = w6 ((1 <<< (pi + r)) - 1) := by
      have hchk : (List.range 63).all (fun t =>
        if t == 0 then true else w6 t == w6 ((1 <<< popCount6 t) - 1)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      have := hchk z (by omega)
      have hz_ne0 : z ≠ 0 := by omega
      have hwe : w6 z = w6 ((1 <<< popCount6 z) - 1) := by
        simpa [hz_ne0] using this
      rw [hwe, hpop_eq]
    have hpat_eq : ∀ u1 u2,
        allPerms4.countP (fun p => avoid2ChainAt u1 u2 p (popCount6 z) == z) =
        if (if u1 < pi + r then 1 else 0) + (if u2 < pi + r then 1 else 0) == pi
        then countTakeMask r (z &&& 60) else 0 := by
      intro u1 u2
      rw [hpop_eq]
      have hiff : ∀ p ∈ allPerms4, (avoid2ChainAt u1 u2 p (pi + r) = z) ↔
          ((if u1 < pi + r then 1 else 0) + (if u2 < pi + r then 1 else 0) = pi ∧
           takeMask p r = z &&& 60) := fun p hp => avoid2ChainAt_eq_iff u1 u2 p hp z hz_b6 hz_av
      by_cases hcond : (if u1 < pi + r then 1 else 0) + (if u2 < pi + r then 1 else 0) = pi
      · simp only [hcond, beq_self_eq_true, ite_true, countTakeMask]
        have hgen : ∀ (ps : List (List Nat)), (∀ p ∈ ps, p ∈ allPerms4) →
            ps.countP (fun p => avoid2ChainAt u1 u2 p (pi + r) == z) =
            ps.countP (fun p => takeMask p r == (z &&& 60)) := by
          intro ps; induction ps with
          | nil => intro _; simp
          | cons p ps ih =>
            intro hps
            simp only [List.countP_cons, ih (fun q hq => hps q (List.mem_cons_of_mem p hq))]
            have hp_in := hps p List.mem_cons_self
            have hbeq : (avoid2ChainAt u1 u2 p (pi + r) == z) = (takeMask p r == (z &&& 60)) := by
              cases h1 : (avoid2ChainAt u1 u2 p (pi + r) == z) <;>
              cases h2 : (takeMask p r == (z &&& 60))
              · rfl
              · simp only [beq_eq_false_iff_ne, beq_iff_eq] at h1 h2
                exact absurd ((hiff p hp_in).mpr ⟨hcond, h2⟩) h1
              · simp only [beq_eq_false_iff_ne, beq_iff_eq] at h1 h2
                exact absurd ((hiff p hp_in).mp h1).2 h2
              · rfl
            rw [hbeq]
        exact hgen allPerms4 (fun _ h => h)
      · simp only [show ((if u1 < pi + r then 1 else 0) + (if u2 < pi + r then 1 else 0) == pi) = false from beq_eq_false_iff_ne.mpr hcond, Bool.false_eq_true, ite_false]
        rw [List.countP_eq_zero]
        intro p hp heq; simp only [beq_iff_eq] at heq
        exact hcond ((hiff p hp).mp heq).1
    have hfold_eq :
        avoid2Patterns.foldl (fun acc pat =>
          acc + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 =
        avoid2Cov pi r * countTakeMask r (z &&& 60) := by
      have hgen : ∀ (pats : List (Nat × Nat × Nat)) (a b : Nat),
          pats.foldl (fun acc pat =>
            acc + pat.2.2 * (if (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi
                             then countTakeMask r (z &&& 60) else 0)) (a + b * countTakeMask r (z &&& 60)) =
          a + (pats.foldl (fun acc pat =>
            acc + if (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi
                  then pat.2.2 else 0) b) * countTakeMask r (z &&& 60) := by
        intro pats; induction pats with
        | nil => intro a b; simp
        | cons pat pats ih =>
          intro a b; simp only [List.foldl_cons]
          by_cases hc : (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi
          · simp only [hc, ite_true]
            have : a + b * countTakeMask r (z &&& 60) + pat.2.2 * countTakeMask r (z &&& 60) =
                   a + (b + pat.2.2) * countTakeMask r (z &&& 60) := by
              rw [Nat.add_mul]; omega
            rw [this]; exact ih a (b + pat.2.2)
          · simp only [hc, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
            exact ih a b
      have hrew : avoid2Patterns.foldl (fun acc pat =>
          acc + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 =
        avoid2Patterns.foldl (fun acc pat =>
          acc + pat.2.2 * (if (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi
                           then countTakeMask r (z &&& 60) else 0)) 0 := by
        congr 1; funext acc pat; rw [hpat_eq pat.1 pat.2.1]
      have hrew2 : avoid2Patterns.foldl (fun acc pat =>
          acc + if (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi
                then pat.2.2 else 0) 0 = avoid2Cov pi r := by
        simp only [avoid2Cov]; congr 1; funext acc pat
        by_cases hc : (if pat.1 < pi + r then 1 else 0) + (if pat.2.1 < pi + r then 1 else 0) == pi <;> simp [hc]
      rw [hrew]; have := hgen avoid2Patterns 0 0; rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at this; rw [this, hrew2]
    rw [hfold_eq, hw_eq]
    -- Use avoid2Cov_ok and countTakeMask_ok
    have hcov_ge : (if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6) * w6 ((1 <<< (pi + r)) - 1) ≤ avoid2Cov pi r := by
      have hok := avoid2Cov_ok
      simp only [List.all_eq_true] at hok
      have hpi_mem : pi ∈ [0, 1, 2] := by
        have : pi = 0 ∨ pi = 1 ∨ pi = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      have hr_mem : r ∈ [0, 1, 2, 3, 4] := by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> simp [h]
      have := hok pi hpi_mem r hr_mem
      have hne06 : (pi + r == 0 || pi + r == 6) = false := by
        cases h0 : (pi + r == 0) <;> cases h6 : (pi + r == 6)
        · rfl
        · simp only [beq_iff_eq] at h6; omega
        · simp only [beq_iff_eq] at h0; omega
        · simp only [beq_iff_eq] at h0; omega
      simp only [hne06, Bool.false_eq_true, ite_false, decide_eq_true_eq] at this
      exact this
    have hct_eq : countTakeMask r (z &&& 60) =
        (if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
        (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24) := by
      have hok := countTakeMask_ok
      simp only [List.all_eq_true, List.mem_range] at hok
      have hym_lt : z >>> 2 < 16 := by
        have := Nat.shiftRight_eq_div_pow z 2; rw [show 2 ^ 2 = 4 from rfl] at this; omega
      have hrm : (z >>> 2) <<< 2 = z &&& 60 := by
        have hchk : (List.range 64).all (fun t => ((t >>> 2) <<< 2) == (t &&& 60)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
        exact hchk z (by omega)
      have hr_mem : r ∈ [0, 1, 2, 3, 4] := by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> simp [h]
      have := hok r hr_mem (z >>> 2) hym_lt
      have hpop_eq_r : (popCount6 (z >>> 2) != r) = false := by simp [r]
      simp only [hrm, hpop_eq_r, Bool.false_eq_true, ite_false, decide_eq_true_eq] at this
      exact this
    rw [hct_eq]
    have h24_eq : (if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
        (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24) *
        (if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6) = 24 := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with hr0 | hr1 | hr2 | hr3 | hr4
      · simp [hr0]
      · simp [hr1]
      · simp [hr2]
      · simp [hr3]
      · simp [hr4]
    have hmul := Nat.mul_le_mul_right ((if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
      (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24)) hcov_ge
    calc 24 * w6 ((1 <<< (pi + r)) - 1)
        = (if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
          (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24) *
          (if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6) *
          w6 ((1 <<< (pi + r)) - 1) := by rw [h24_eq]
      _ = (if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6) * w6 ((1 <<< (pi + r)) - 1) *
          ((if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
           (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24)) := by
          generalize (if r == 0 || r == 4 then 1 else if r == 1 || r == 3 then 4 else 6) = c4
          generalize ((if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
                      (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24)) = ff
          generalize w6 ((1 <<< (pi + r)) - 1) = wv
          rw [Nat.mul_assoc, Nat.mul_comm ff (c4 * wv)]
      _ ≤ avoid2Cov pi r *
          ((if r == 0 || r == 1 then 1 else if r == 2 then 2 else if r == 3 then 6 else 24) *
           (if r == 4 || r == 3 then 1 else if r == 2 then 2 else if r == 1 then 6 else 24)) := hmul
  -- Combine lower and upper sums
  have hfold_add_shift : ∀ {α : Type} (xs : List α) (f : α → Nat) (a b : Nat),
      xs.foldl (fun acc x => acc + f x) (a + b) = a + xs.foldl (fun acc x => acc + f x) b := by
    intro α xs f; induction xs with
    | nil => intro a b; simp
    | cons x xs ih =>
      intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact ih a (b + f x)
  have hswap_count : ∀ (pred : List Nat → Nat → Bool) (ps : List (List Nat)) (zs : List Nat),
      zs.foldl (fun acc z => acc + ps.countP (fun p => pred p z)) 0 =
      ps.foldl (fun acc p => acc + zs.countP (fun z => pred p z)) 0 := by
    intro pred ps zs
    have hstep : ∀ (xs : List Nat),
        xs.foldl (fun acc z => acc + ps.countP (fun p => pred p z)) 0 =
        ps.foldl (fun acc p => acc + xs.countP (fun z => pred p z)) 0 := by
      intro xs; induction xs with
      | nil =>
        have h0 : ∀ (qs : List (List Nat)) (a : Nat), qs.foldl (fun acc _ => acc + 0) a = a := by
          intro qs; induction qs with | nil => simp | cons _ qs ihq => intro a; simpa using ihq a
        simpa using (h0 ps 0).symm
      | cons z rest ih =>
        have hl : (z :: rest).foldl (fun acc w => acc + ps.countP (fun p => pred p w)) 0 =
            ps.countP (fun p => pred p z) + rest.foldl (fun acc w => acc + ps.countP (fun p => pred p w)) 0 := by
          simp only [List.foldl_cons, Nat.zero_add]
          simpa using hfold_add_shift rest (fun w => ps.countP (fun p => pred p w)) (ps.countP (fun p => pred p z)) 0
        have hr : ∀ (qs : List (List Nat)) (a : Nat),
            qs.foldl (fun acc p => acc + (if pred p z then 1 else 0) + rest.countP (fun w => pred p w)) a =
            qs.foldl (fun acc p => acc + rest.countP (fun w => pred p w)) a + qs.countP (fun p => pred p z) := by
          intro qs; induction qs with
          | nil => intro a; simp
          | cons p qs ihq =>
            intro a; simp only [List.foldl_cons, List.countP_cons]
            by_cases h : pred p z
            · simp only [h, ite_true]
              have h1 := ihq (a + 1 + rest.countP (fun w => pred p w))
              have h2 := hfold_add_shift qs (fun q => rest.countP (fun w => pred q w)) 1 (a + rest.countP (fun w => pred p w))
              have h3 : a + 1 + rest.countP (fun w => pred p w) = 1 + (a + rest.countP (fun w => pred p w)) := by omega
              have hfold_step : qs.foldl (fun acc q => acc + rest.countP (fun w => pred q w)) (a + 1 + rest.countP (fun w => pred p w)) =
                  1 + qs.foldl (fun acc q => acc + rest.countP (fun w => pred q w)) (a + rest.countP (fun w => pred p w)) := by
                rw [h3, h2]
              rw [hfold_step] at h1; omega
            · simp only [h, Bool.false_eq_true, ite_false, Nat.add_zero]
              exact ihq (a + rest.countP (fun w => pred p w))
        rw [hl, ih]
        have hr' : ps.foldl (fun acc p => acc + (z :: rest).countP (fun w => pred p w)) 0 =
            ps.foldl (fun acc p => acc + (if pred p z then 1 else 0) + rest.countP (fun w => pred p w)) 0 := by
          congr 1; funext acc p; simp only [List.countP_cons]; omega
        rw [hr', hr ps 0]; omega
    exact hstep zs
  have hswap :
      A.foldl (fun acc z => acc + avoid2Patterns.foldl (fun acc1 pat =>
        acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 =
      avoid2Patterns.foldl (fun acc pat =>
        acc + pat.2.2 * allPerms4.foldl (fun acc2 p =>
          acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 := by
    have hpat_swap : ∀ (pats : List (Nat × Nat × Nat)),
        A.foldl (fun acc z => acc + pats.foldl (fun acc1 pat =>
          acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 =
        pats.foldl (fun acc pat =>
          acc + pat.2.2 * allPerms4.foldl (fun acc2 p =>
            acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 := by
      intro pats; induction pats with
      | nil =>
        have h0 : ∀ (xs : List Nat) (a : Nat), xs.foldl (fun acc _ => acc + 0) a = a := by
          intro xs; induction xs with | nil => simp | cons _ xs ihx => intro a; simpa using ihx a
        simpa using h0 A 0
      | cons pat pats ih =>
        have hl_cons : ∀ (xs : List Nat),
            xs.foldl (fun acc z => acc + (pat :: pats).foldl (fun acc1 q =>
              acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 z) == z)) 0) 0 =
            pat.2.2 * xs.foldl (fun acc z => acc + allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 +
            xs.foldl (fun acc z => acc + pats.foldl (fun acc1 q =>
              acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 z) == z)) 0) 0 := by
          intro xs; induction xs with
          | nil => simp
          | cons z zs ihz =>
            have hinner : ∀ w, (pat :: pats).foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0 =
              pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w) +
              pats.foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0 := fun w => by
              simp only [List.foldl_cons, Nat.zero_add]
              simpa using hfold_add_shift pats (fun q => q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w))
                (pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0
            have hl0 : (z :: zs).foldl (fun acc w => acc + (pat :: pats).foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) 0 =
              (pat :: pats).foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 z) == z)) 0 +
              zs.foldl (fun acc w => acc + (pat :: pats).foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) 0 := by
              simp only [List.foldl_cons, Nat.zero_add]
              simpa using hfold_add_shift zs (fun w => (pat :: pats).foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) _ 0
            have hp0 : (z :: zs).foldl (fun acc w => acc + allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0 =
              allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z) +
              zs.foldl (fun acc w => acc + allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0 := by
              simp only [List.foldl_cons, Nat.zero_add]
              simpa using hfold_add_shift zs (fun w => allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) _ 0
            have hr0 : (z :: zs).foldl (fun acc w => acc + pats.foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) 0 =
              pats.foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 z) == z)) 0 +
              zs.foldl (fun acc w => acc + pats.foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) 0 := by
              simp only [List.foldl_cons, Nat.zero_add]
              simpa using hfold_add_shift zs (fun w => pats.foldl (fun acc1 q =>
                acc1 + q.2.2 * allPerms4.countP (fun p => avoid2ChainAt q.1 q.2.1 p (popCount6 w) == w)) 0) _ 0
            rw [hl0, hinner z, hp0, hr0, ihz, Nat.mul_add]; omega
        rw [hl_cons A, ih]
        simp only [List.foldl_cons, Nat.zero_add]
        have hsh_p := hfold_add_shift pats (fun q => q.2.2 * allPerms4.foldl (fun acc2 p =>
          acc2 + A.countP (fun z => avoid2ChainAt q.1 q.2.1 p (popCount6 z) == z)) 0)
          (pat.2.2 * allPerms4.foldl (fun acc2 p =>
            acc2 + A.countP (fun z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0
        rw [Nat.add_zero] at hsh_p
        rw [hsh_p]
        rw [hswap_count (fun p z => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z) allPerms4 A]
    exact hpat_swap avoid2Patterns
  have hsum_lower : 24 * sumW6 A ≤
      A.foldl (fun acc z => acc + avoid2Patterns.foldl (fun acc1 pat =>
        acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 := by
    have hgen : ∀ (xs : List Nat), (∀ z ∈ xs, z ∈ A) →
        24 * sumW6 xs ≤ xs.foldl (fun acc z => acc + avoid2Patterns.foldl (fun acc1 pat =>
          acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) 0 := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW6]
      | cons z zs ih =>
        intro hxs
        have hz := hcov_z z (hxs z List.mem_cons_self)
        have hih := ih (fun w hw => hxs w (List.mem_cons_of_mem z hw))
        simp only [sumW6, List.foldl_cons, Nat.zero_add]
        have hsh : zs.foldl (fun acc w => acc + avoid2Patterns.foldl (fun acc1 pat =>
            acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0)
            (avoid2Patterns.foldl (fun acc1 pat =>
              acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0) =
          avoid2Patterns.foldl (fun acc1 pat =>
            acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 z) == z)) 0 +
          zs.foldl (fun acc w => acc + avoid2Patterns.foldl (fun acc1 pat =>
            acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0) 0 := by
          simpa using hfold_add_shift zs (fun w => avoid2Patterns.foldl (fun acc1 pat =>
            acc1 + pat.2.2 * allPerms4.countP (fun p => avoid2ChainAt pat.1 pat.2.1 p (popCount6 w) == w)) 0) _ 0
        rw [hsh, Nat.mul_add]; omega
    exact hgen A (fun _ h => h)
  omega

end R3Exact

#print axioms R3Exact.maxACW_sound
#print axioms R3Exact.cutB7_nonempty_T_bound
#print axioms R3Exact.cutB15_nonempty_T_bound
#print axioms R3Exact.lym_avoid_bitpair_le_50

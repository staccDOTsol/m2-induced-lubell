/-
  R3SmallCases.lean - Complete unconditional case-bound theorems for all 6
  small families: h2(1,3), h2(1,4), h2(1,5), ab(1,3), ab(2,4), ab(1,4).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3CertsSmall
import R3SmallOrbitCover
import R3SmallDispatch
import R3Sym
import R3CoverSound
import R3Lambda6

namespace R3Exact

-- Generic helper: sumW6 of a nodup list equals sumW6 of a mapped nodup list
private theorem orSubA1_eq_of_mem_iff (A1 : Nat) {A B : List Nat}
    (hiff : ∀ z, z ∈ A ↔ z ∈ B) : orSubA1 A1 A = orSubA1 A1 B := by
  apply Nat.eq_of_testBit_eq; intro k
  have htb : ∀ (L : List Nat),
      (L.foldl (fun a x => if isSub x A1 then a ||| x else a) 0).testBit k =
      L.any (fun x => isSub x A1 && x.testBit k) := by
    intro L
    have hgen : ∀ (acc : Nat),
        (L.foldl (fun a x => if isSub x A1 then a ||| x else a) acc).testBit k =
        (acc.testBit k || L.any (fun x => isSub x A1 && x.testBit k)) := by
      induction L with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
        by_cases ha : isSub a A1 = true <;> simp [ha, Nat.testBit_or, Bool.or_assoc]
    simpa [Nat.zero_testBit] using hgen 0
  rw [orSubA1, orSubA1, htb, htb]
  cases h1 : A.any (fun x => isSub x A1 && x.testBit k)
  · cases h2 : B.any (fun x => isSub x A1 && x.testBit k)
    · rfl
    · obtain ⟨z, hz, hp⟩ := List.any_eq_true.mp h2
      have : A.any (fun x => isSub x A1 && x.testBit k) = true :=
        List.any_eq_true.mpr ⟨z, (hiff z).mpr hz, hp⟩
      rw [h1] at this; exact absurd this (by decide)
  · obtain ⟨z, hz, hp⟩ := List.any_eq_true.mp h1
    exact (List.any_eq_true.mpr ⟨z, (hiff z).mp hz, hp⟩).symm

private theorem getD_mem_of_lt' {α : Type} [Inhabited α] (L : List α) (i : Nat) (d : α)
    (hi : i < L.length) : L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ j =>
      simp only [List.length_cons] at hi
      exact List.mem_cons_of_mem x (ih j (by omega))

private theorem antichain_pair_le_60 {A B : List Nat}
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hsubA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) (hsubB : ∀ y ∈ B, 1 ≤ y ∧ y ≤ 62)
    (hacA : isAntichainProp A) (hacB : isAntichainProp B)
    (hdisj : ∀ y ∈ B, ∀ x ∈ A, isComp x y = false) :
    sumW6 A + sumW6 B ≤ 60 := by
  have hnd : (A ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndA, hndB, fun a haA _ haB he => ?_⟩
    subst he; have := hdisj a haB a haA; simp [isComp, isSub_refl] at this
  have hsub : ∀ z ∈ A ++ B, 1 ≤ z ∧ z ≤ 62 := fun z hz =>
    (List.mem_append.mp hz).elim (hsubA z) (hsubB z)
  have hac : isAntichainProp (A ++ B) := by
    intro a ha b hb hne
    rcases List.mem_append.mp ha with haA | haB <;> rcases List.mem_append.mp hb with hbA | hbB
    · exact hacA a haA b hbA hne
    · exact hdisj b hbB a haA
    · rw [isComp_symm]; exact hdisj a haB b hbA
    · exact hacB a haB b hbB hne
  have h := lym_antichain6 (A ++ B) hnd hsub hac
  rwa [sumW6_append] at h

private theorem h2_13_meta_ok :
    h2_13Table.all (fun r => (r.2.1 < 1) && (r.2.2 < h2_13Perms.length)) = true := by decide

private theorem h2_13_stab_T : ∀ q ∈ h2_13Perms, ∀ y ∈ [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61], permMask6 q y ∈ [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61] := by
  have h : h2_13Perms.all (fun q => [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61].all (fun y => [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_13_stab_I : ∀ q ∈ h2_13Perms, ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], permMask6 q z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := by
  have h : h2_13Perms.all (fun q => [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].all (fun z => [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_13_pools_b6 :
    ([1, 2, 4, 6] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ((7 :: [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61]) : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem h2_13_o0_I_complete : ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [8, 16, 24, 32, 40, 48, 56] := by
  have h : ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([8, 16, 24, 32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem h2_13_case_bound (N T I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6] : List Nat))
    (hN_ac : isAntichainProp N)
    (hndT : T.Nodup) (hy0T : 7 ∈ T)
    (hsubT : ∀ y ∈ T, y ∈ (7 :: [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61]))
    (hT_ac : isAntichainProp T)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hfb : isFishburnProp (N ++ T)) :
    sumW6 N + sumW6 T + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := h2_13_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := h2_13_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := h2_13_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6] : List Nat) := fun y hy => by
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have := hsubN y (List.mem_of_mem_erase hy)
    simp only [List.mem_cons] at this ⊢; exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hcov := checkACCoverF_sound 28 (h2_13Table.map Prod.fst) 3 [2, 4, 6] [1] S
    (by decide) h2_13_cover_ok hndS hsubS hdisjS hN_ac'
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := h2_13_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := h2_13_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := h2_13Perms.getD pi id
  have hpmem : p ∈ h2_13Perms := getD_mem_of_lt' h2_13Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := h2_13Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hy0_fix : permMask6 p 7 = 7 := by
    have hv := h2_13Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    exact (hv p hpmem).2
  let pT := T.map (permMask6 p); let pTS := pT.erase 7; let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hy0_pT : 7 ∈ pT := List.mem_map.mpr ⟨7, hy0T, hy0_fix⟩
  have hpTS_nd : pTS.Nodup := hpT_nd.erase 7
  have hpTS_sub : ∀ y ∈ pTS, y ∈ [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61] := fun y hy => by
    have hne : y ≠ 7 := ((List.Nodup.mem_erase_iff hpT_nd).mp hy).1
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hy)
    rcases List.mem_cons.mp (hsubT t htT) with rfl | htO
    · exact absurd hy0_fix hne
    · exact h2_13_stab_T p hpmem t htO
  have hmem_pT := filter_nodup_mem_iff_erase pT 7 hpT_nd hy0_pT
  have hw_pT : sumW6 (7 :: pTS) = sumW6 T := by
    rw [sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self pT 7 hpT_nd, hpTS_nd⟩) hpT_nd hmem_pT, sumW6_map_permMask6 p hp T hT_lt64]
  have hpT_ac : isAntichainProp (7 :: pTS) := isAntichainProp_of_mem_iff (fun z => (hmem_pT z).symm) (map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac)
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ (7 :: pTS), isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp ((hmem_pT y).mp hy)
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ h2_13Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
  have hcases : oi = 0 := by omega
  have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hcases] at this; exact this
  have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
    rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
  have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
  have hpI_sub : ∀ z ∈ pI, z ∈ [8, 16, 24, 32, 40, 48, 56] := fun z hz => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
    apply h2_13_o0_I_complete _ (h2_13_stab_I p hpmem w (hsubI w hwI))
    simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
    obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
    rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
  have hp_fb : isFishburnProp ([1, 2, 4] ++ (7 :: pTS)) := by
    have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
      have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
      exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
    apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
    constructor
    · rintro ⟨u, huN | huT, rfl⟩
      · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
      · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
    · rintro (hzN | hzT)
      · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
      · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
  have hres := h2_13_o0_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
  omega

private theorem h2_14_meta_ok :
    h2_14Table.all (fun r => (r.2.1 < 2) && (r.2.2 < h2_14Perms.length)) = true := by decide

private theorem h2_14_stab_T : ∀ q ∈ h2_14Perms, ∀ y ∈ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61], permMask6 q y ∈ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] := by
  have h : h2_14Perms.all (fun q => [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61].all (fun y => [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_14_stab_I : ∀ q ∈ h2_14Perms, ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], permMask6 q z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := by
  have h : h2_14Perms.all (fun q => [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].all (fun z => [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_14_pools_b6 :
    ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ((15 :: [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61]) : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem h2_14_o0_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 24, 32, 40, 48, 56] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([16, 24, 32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_14_o1_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 32, 48] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 32, 48] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem h2_14_case_bound (N T I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat))
    (hN_ac : isAntichainProp N)
    (hndT : T.Nodup) (hy0T : 15 ∈ T)
    (hsubT : ∀ y ∈ T, y ∈ (15 :: [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61]))
    (hT_ac : isAntichainProp T)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hfb : isFishburnProp (N ++ T)) :
    sumW6 N + sumW6 T + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := h2_14_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := h2_14_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := h2_14_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6, 8, 10, 12, 14] : List Nat) := fun y hy => by
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have := hsubN y (List.mem_of_mem_erase hy)
    simp only [List.mem_cons] at this ⊢; exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hcov := checkACCoverF_sound 28 (h2_14Table.map Prod.fst) 7 [2, 4, 6, 8, 10, 12, 14] [1] S
    (by decide) h2_14_cover_ok hndS hsubS hdisjS hN_ac'
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := h2_14_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := h2_14_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := h2_14Perms.getD pi id
  have hpmem : p ∈ h2_14Perms := getD_mem_of_lt' h2_14Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := h2_14Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hy0_fix : permMask6 p 15 = 15 := by
    have hv := h2_14Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    exact (hv p hpmem).2
  let pT := T.map (permMask6 p); let pTS := pT.erase 15; let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hy0_pT : 15 ∈ pT := List.mem_map.mpr ⟨15, hy0T, hy0_fix⟩
  have hpTS_nd : pTS.Nodup := hpT_nd.erase 15
  have hpTS_sub : ∀ y ∈ pTS, y ∈ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
    have hne : y ≠ 15 := ((List.Nodup.mem_erase_iff hpT_nd).mp hy).1
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hy)
    rcases List.mem_cons.mp (hsubT t htT) with rfl | htO
    · exact absurd hy0_fix hne
    · exact h2_14_stab_T p hpmem t htO
  have hmem_pT := filter_nodup_mem_iff_erase pT 15 hpT_nd hy0_pT
  have hw_pT : sumW6 (15 :: pTS) = sumW6 T := by
    rw [sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self pT 15 hpT_nd, hpTS_nd⟩) hpT_nd hmem_pT, sumW6_map_permMask6 p hp T hT_lt64]
  have hpT_ac : isAntichainProp (15 :: pTS) := isAntichainProp_of_mem_iff (fun z => (hmem_pT z).symm) (map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac)
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ (15 :: pTS), isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp ((hmem_pT y).mp hy)
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ h2_14Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
  have hcases : oi = 0 ∨ oi = 1 := by omega
  rcases hcases with hoeq | hoeq
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 24, 32, 40, 48, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_14_o0_I_complete _ (h2_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4] ++ (15 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_14_o0_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4, 8] : List Nat) = 40 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 32, 48] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_14_o1_I_complete _ (h2_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4, 8] ++ (15 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_14_o1_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega

private theorem h2_15_meta_ok :
    h2_15Table.all (fun r => (r.2.1 < 7) && (r.2.2 < h2_15Perms.length)) = true := by decide

private theorem h2_15_stab_T : ∀ q ∈ h2_15Perms, ∀ y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61], permMask6 q y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by
  have h : h2_15Perms.all (fun q => [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].all (fun y => [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_15_stab_I : ∀ q ∈ h2_15Perms, ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], permMask6 q z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := by
  have h : h2_15Perms.all (fun q => [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].all (fun z => [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem h2_15_pools_b6 :
    ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ((31 :: [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61]) : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem h2_15_o0_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 40, 48, 56] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o1_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 48] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z)) || ([32, 48] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o2_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4, 8, 16] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4, 8, 16] : List Nat).all (fun x => !isComp x z)) || ([32] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o3_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 8, 16] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 34, 36] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 8, 16] : List Nat).all (fun x => !isComp x z)) || ([32, 34, 36] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o4_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 10, 12, 16] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 34, 36, 40] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 10, 12, 16] : List Nat).all (fun x => !isComp x z)) || ([32, 34, 36, 40] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o5_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 10, 12, 18, 20] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 34, 36, 40, 48, 56] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 10, 12, 18, 20] : List Nat).all (fun x => !isComp x z)) || ([32, 34, 36, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem h2_15_o6_I_complete : ∀ z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 10, 12, 18, 20, 24] : List Nat).all (fun x => !isComp x z) = true → z ∈ [32, 34, 36, 40, 48] := by
  have h : ([32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 10, 12, 18, 20, 24] : List Nat).all (fun x => !isComp x z)) || ([32, 34, 36, 40, 48] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem h2_15_case_bound (N T I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat))
    (hN_ac : isAntichainProp N)
    (hndT : T.Nodup) (hy0T : 31 ∈ T)
    (hsubT : ∀ y ∈ T, y ∈ (31 :: [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61]))
    (hT_ac : isAntichainProp T)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hfb : isFishburnProp (N ++ T)) :
    sumW6 N + sumW6 T + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := h2_15_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := h2_15_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := h2_15_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat) := fun y hy => by
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have := hsubN y (List.mem_of_mem_erase hy)
    simp only [List.mem_cons] at this ⊢; exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hcov := checkACCoverF_sound 28 (h2_15Table.map Prod.fst) 15 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] [1] S
    (by decide) h2_15_cover_ok hndS hsubS hdisjS hN_ac'
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := h2_15_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := h2_15_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := h2_15Perms.getD pi id
  have hpmem : p ∈ h2_15Perms := getD_mem_of_lt' h2_15Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := h2_15Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hy0_fix : permMask6 p 31 = 31 := by
    have hv := h2_15Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    exact (hv p hpmem).2
  let pT := T.map (permMask6 p); let pTS := pT.erase 31; let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hy0_pT : 31 ∈ pT := List.mem_map.mpr ⟨31, hy0T, hy0_fix⟩
  have hpTS_nd : pTS.Nodup := hpT_nd.erase 31
  have hpTS_sub : ∀ y ∈ pTS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
    have hne : y ≠ 31 := ((List.Nodup.mem_erase_iff hpT_nd).mp hy).1
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hy)
    rcases List.mem_cons.mp (hsubT t htT) with rfl | htO
    · exact absurd hy0_fix hne
    · exact h2_15_stab_T p hpmem t htO
  have hmem_pT := filter_nodup_mem_iff_erase pT 31 hpT_nd hy0_pT
  have hw_pT : sumW6 (31 :: pTS) = sumW6 T := by
    rw [sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self pT 31 hpT_nd, hpTS_nd⟩) hpT_nd hmem_pT, sumW6_map_permMask6 p hp T hT_lt64]
  have hpT_ac : isAntichainProp (31 :: pTS) := isAntichainProp_of_mem_iff (fun z => (hmem_pT z).symm) (map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac)
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ (31 :: pTS), isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp ((hmem_pT y).mp hy)
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ h2_15Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
  have hcases : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 := by omega
  rcases hcases with hoeq | hoeq | hoeq | hoeq | hoeq | hoeq | hoeq
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 40, 48, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o0_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o0_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4, 8] : List Nat) = 40 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 48] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o1_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4, 8] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o1_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4, 8, 16] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4, 8, 16] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4, 8, 16] : List Nat) = 50 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o2_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4, 8, 16] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o2_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 8, 16] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 8, 16] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 8, 16] : List Nat) = 34 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 34, 36] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o3_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 8, 16] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o3_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 10, 12, 16] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 10, 12, 16] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 10, 12, 16] : List Nat) = 32 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 34, 36, 40] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o4_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 10, 12, 16] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o4_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 10, 12, 18, 20] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 10, 12, 18, 20] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 10, 12, 18, 20] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 34, 36, 40, 48, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o5_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 10, 12, 18, 20] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o5_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 10, 12, 18, 20, 24] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 10, 12, 18, 20, 24] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 10, 12, 18, 20, 24] : List Nat) = 34 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [32, 34, 36, 40, 48] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply h2_15_o6_I_complete _ (h2_15_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 10, 12, 18, 20, 24] ++ (31 :: pTS)) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T, x < 64 := fun x hx => (List.mem_append.mp hx).elim (hN_lt64 x) (hT_lt64 x)
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, huN | huT, rfl⟩
        · exact Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩))
        · exact Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · rintro (hzN | hzT)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl huN, rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT); exact ⟨u, Or.inr huT, rfl⟩
    have hres := h2_15_o6_bound pTS pI hpTS_nd hpTS_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hp_fb (by omega) (by omega) (by omega)
    omega

private theorem ab_13_meta_ok :
    ab_13Table.all (fun r => (r.2.1 < 1) && (r.2.2 < ab_13Perms.length)) = true := by decide

private theorem ab_13_stab_T : ∀ q ∈ ab_13Perms, ∀ y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61], permMask6 q y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by
  have h : ab_13Perms.all (fun q => [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].all (fun y => [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_13_stab_M : ∀ q ∈ ab_13Perms, ∀ y ∈ [3, 5], permMask6 q y ∈ [3, 5] := by
  have h : ab_13Perms.all (fun q => [3, 5].all (fun y => [3, 5].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_13_stab_I : ∀ q ∈ ab_13Perms, ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], permMask6 q z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := by
  have h : ab_13Perms.all (fun q => [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].all (fun z => [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_13_pools_b6 :
    ([1, 2, 4, 6] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem ab_13_n0_I_complete : ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [8, 16, 24, 32, 40, 48, 56] := by
  have h : ([8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([8, 16, 24, 32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem ab_13_case_bound (N T M I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6] : List Nat))
    (hN_ac : isAntichainProp N)
    (hU : orSubA1 1 N = 1)
    (hndT : T.Nodup) (hsubT : ∀ y ∈ T, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hT_ac : isAntichainProp T)
    (hndM : M.Nodup) (hsubM : ∀ y ∈ M, y ∈ [3, 5])
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hIM : ∀ z ∈ I, ∀ y ∈ M, isComp y z = false)
    (hfb : isFishburnProp (N ++ T ++ M)) :
    sumW6 N + sumW6 T + sumW6 M + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := ab_13_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := ab_13_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := ab_13_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  have hMcap : sumW6 M ≤ 8 := maxM_13_proof M hndM hsubM
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6] : List Nat) := fun y hy => by
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have := hsubN y (List.mem_of_mem_erase hy)
    simp only [List.mem_cons] at this ⊢; exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hU' : orSubA1 1 ([1] ++ S) = 1 := (orSubA1_eq_of_mem_iff 1 hmemN).trans hU
  have hcov := checkACCoverUnionF_sound 20 1 (ab_13Table.map Prod.fst) 3 [2, 4, 6] [1] S
    (by decide) ab_13_cover_ok hndS hsubS hdisjS hN_ac' hU'
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := ab_13_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := ab_13_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := ab_13Perms.getD pi id
  have hpmem : p ∈ ab_13Perms := getD_mem_of_lt' ab_13Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := ab_13Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hM_lt64 : ∀ y ∈ M, y < 64 := fun y hy => mem_list_lt64 (by decide) (hsubM y hy)
  let pT := T.map (permMask6 p); let pM := M.map (permMask6 p); let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hpT_sub : ∀ y ∈ pT, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy; exact ab_13_stab_T p hpmem t (hsubT t htT)
  have hpM_nd : pM.Nodup := permMask6_nodup_of_lt64 p hp hndM hM_lt64
  have hpM_sub : ∀ y ∈ pM, y ∈ [3, 5] := fun y hy => by
    obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy; exact ab_13_stab_M p hpmem m (hsubM m hmM)
  have hw_pT : sumW6 pT = sumW6 T := sumW6_map_permMask6 p hp T hT_lt64
  have hw_pM : sumW6 pM = sumW6 M := sumW6_map_permMask6 p hp M hM_lt64
  have hpT_ac : isAntichainProp pT := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac
  have hpIM : ∀ z ∈ pI, ∀ y ∈ pM, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp m w (hM_lt64 m hmM) (hI_lt64 w hwI)]; exact hIM w hwI m hmM
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ pT, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ ab_13Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
  have hcases : oi = 0 := by omega
  have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hcases] at this; exact this
  have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
    rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
  have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
  have hpI_sub : ∀ z ∈ pI, z ∈ [8, 16, 24, 32, 40, 48, 56] := fun z hz => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
    apply ab_13_n0_I_complete _ (ab_13_stab_I p hpmem w (hsubI w hwI))
    simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
    obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
    rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
  have hp_fb : isFishburnProp ([1, 2, 4] ++ pT ++ pM) := by
    have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
      have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
        rcases List.mem_append.mp hx with hnt | hm
        · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
        · exact hM_lt64 x hm
      exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
    apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
    constructor
    · rintro ⟨u, (huN | huT) | huM, rfl⟩
      · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
      · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
    · rintro ((hzN | hzT) | hzM)
      · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
      · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
      · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
  have hres := ab_13_n0_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
  omega

private theorem ab_24_meta_ok :
    ab_24Table.all (fun r => (r.2.1 < 6) && (r.2.2 < ab_24Perms.length)) = true := by decide

private theorem ab_24_stab_T : ∀ q ∈ ab_24Perms, ∀ y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59], permMask6 q y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] := by
  have h : ab_24Perms.all (fun q => [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59].all (fun y => [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_24_stab_M : ∀ q ∈ ab_24Perms, ∀ y ∈ [7, 11], permMask6 q y ∈ [7, 11] := by
  have h : ab_24Perms.all (fun q => [7, 11].all (fun y => [7, 11].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_24_stab_I : ∀ q ∈ ab_24Perms, ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62], permMask6 q z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] := by
  have h : ab_24Perms.all (fun q => [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62].all (fun z => [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_24_pools_b6 :
    ([1, 2, 4, 5, 6, 8, 9, 10, 12] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem ab_24_n0_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 24, 32, 40, 48, 56] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([16, 24, 32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_24_n1_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 32, 48] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 32, 48] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_24_n2_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([1, 2, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 20, 32, 36, 48, 52] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([1, 2, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 20, 32, 36, 48, 52] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_24_n3_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([1, 2, 12] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 20, 24, 32, 36, 40, 48, 52, 56] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([1, 2, 12] : List Nat).all (fun x => !isComp x z)) || ([16, 20, 24, 32, 36, 40, 48, 52, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_24_n4_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([3, 4, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 17, 18, 32, 33, 34, 48, 49, 50] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([3, 4, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 17, 18, 32, 33, 34, 48, 49, 50] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_24_n5_I_complete : ∀ z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62],
    ([3, 5, 6, 9, 10, 12] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56] := by
  have h : ([16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62] : List Nat).all (fun z =>
    !(([3, 5, 6, 9, 10, 12] : List Nat).all (fun x => !isComp x z)) || ([16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem ab_24_case_bound (N T M I : List Nat)
    (hndN : N.Nodup)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 5, 6, 8, 9, 10, 12] : List Nat))
    (hN_ac : isAntichainProp N)
    (hU : orSubA1 3 N = 3)
    (hndT : T.Nodup) (hsubT : ∀ y ∈ T, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hT_ac : isAntichainProp T)
    (hndM : M.Nodup) (hsubM : ∀ y ∈ M, y ∈ [7, 11])
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hIM : ∀ z ∈ I, ∀ y ∈ M, isComp y z = false)
    (hfb : isFishburnProp (N ++ T ++ M)) :
    sumW6 N + sumW6 T + sumW6 M + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := ab_24_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := ab_24_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := ab_24_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  have hMcap : sumW6 M ≤ 6 := maxM_24_proof M hndM hsubM
  have hcov := checkACCoverUnionF_sound 22 3 (ab_24Table.map Prod.fst) 9 [1, 2, 4, 5, 6, 8, 9, 10, 12] [] N
    (by decide) ab_24_cover_ok hndN hsubN (fun _ _ hm => by simp at hm) (by simpa using hN_ac) (by simpa using hU)
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · simp only [List.nil_append] at hle; omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := ab_24_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := ab_24_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := ab_24Perms.getD pi id
  have hpmem : p ∈ ab_24Perms := getD_mem_of_lt' ab_24Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := ab_24Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hM_lt64 : ∀ y ∈ M, y < 64 := fun y hy => mem_list_lt64 (by decide) (hsubM y hy)
  let pT := T.map (permMask6 p); let pM := M.map (permMask6 p); let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hpT_sub : ∀ y ∈ pT, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] := fun y hy => by
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy; exact ab_24_stab_T p hpmem t (hsubT t htT)
  have hpM_nd : pM.Nodup := permMask6_nodup_of_lt64 p hp hndM hM_lt64
  have hpM_sub : ∀ y ∈ pM, y ∈ [7, 11] := fun y hy => by
    obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy; exact ab_24_stab_M p hpmem m (hsubM m hmM)
  have hw_pT : sumW6 pT = sumW6 T := sumW6_map_permMask6 p hp T hT_lt64
  have hw_pM : sumW6 pM = sumW6 M := sumW6_map_permMask6 p hp M hM_lt64
  have hpT_ac : isAntichainProp pT := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac
  have hpIM : ∀ z ∈ pI, ∀ y ∈ pM, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp m w (hM_lt64 m hmM) (hI_lt64 w hwI)]; exact hIM w hwI m hmM
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ pT, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ ab_24Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hrowIff u).mpr huRow, rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp huN, rfl⟩)
  have hcases : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 := by omega
  rcases hcases with hoeq | hoeq | hoeq | hoeq | hoeq | hoeq
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 24, 32, 40, 48, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n0_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n0_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4, 8] : List Nat) = 40 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 32, 48] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n1_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4, 8] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n1_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 8] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 20, 32, 36, 48, 52] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n2_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 8] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n2_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 12] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 12] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 12] : List Nat) = 24 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 20, 24, 32, 36, 40, 48, 52, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n3_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 12] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n3_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([3, 4, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([3, 4, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([3, 4, 8] : List Nat) = 24 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 17, 18, 32, 33, 34, 48, 49, 50] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n4_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([3, 4, 8] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n4_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([3, 5, 6, 9, 10, 12] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([3, 5, 6, 9, 10, 12] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([3, 5, 6, 9, 10, 12] : List Nat) = 24 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_24_n5_I_complete _ (ab_24_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([3, 5, 6, 9, 10, 12] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_24_n5_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega

private theorem ab_14_meta_ok :
    ab_14Table.all (fun r => (r.2.1 < 7) && (r.2.2 < ab_14Perms.length)) = true := by decide

private theorem ab_14_stab_T : ∀ q ∈ ab_14Perms, ∀ y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61], permMask6 q y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by
  have h : ab_14Perms.all (fun q => [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].all (fun y => [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_14_stab_M : ∀ q ∈ ab_14Perms, ∀ y ∈ [3, 5, 7, 9, 11, 13], permMask6 q y ∈ [3, 5, 7, 9, 11, 13] := by
  have h : ab_14Perms.all (fun q => [3, 5, 7, 9, 11, 13].all (fun y => [3, 5, 7, 9, 11, 13].contains (permMask6 q y))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_14_stab_I : ∀ q ∈ ab_14Perms, ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], permMask6 q z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] := by
  have h : ab_14Perms.all (fun q => [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].all (fun z => [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62].contains (permMask6 q z))) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem ab_14_pools_b6 :
    ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true ∧
    ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun x => (1 ≤ x) && (x ≤ 62)) = true := by decide

private theorem ab_14_n0_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2] : List Nat).all (fun x => !isComp x z)) || ([16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n1_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 24, 32, 40, 48, 56] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4] : List Nat).all (fun x => !isComp x z)) || ([16, 24, 32, 40, 48, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n2_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 32, 48] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 2, 4, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 32, 48] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n3_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 8] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 18, 20, 32, 34, 36, 48, 50, 52] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 8] : List Nat).all (fun x => !isComp x z)) || ([16, 18, 20, 32, 34, 36, 48, 50, 52] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n4_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6] : List Nat).all (fun x => !isComp x z)) || ([16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n5_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 10] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 10] : List Nat).all (fun x => !isComp x z)) || ([16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

private theorem ab_14_n6_I_complete : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62],
    ([1, 6, 10, 12] : List Nat).all (fun x => !isComp x z) = true → z ∈ [16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 56] := by
  have h : ([16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62] : List Nat).all (fun z =>
    !(([1, 6, 10, 12] : List Nat).all (fun x => !isComp x z)) || ([16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 56] : List Nat).contains z) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro z hz hok; rcases h z hz with hf | hin
  · rw [hok] at hf; cases hf
  · exact hin

theorem ab_14_case_bound (N T M I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14] : List Nat))
    (hN_ac : isAntichainProp N)
    (hU : orSubA1 1 N = 1)
    (hndT : T.Nodup) (hsubT : ∀ y ∈ T, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hT_ac : isAntichainProp T)
    (hndM : M.Nodup) (hsubM : ∀ y ∈ M, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62])
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hIM : ∀ z ∈ I, ∀ y ∈ M, isComp y z = false)
    (hfb : isFishburnProp (N ++ T ++ M)) :
    sumW6 N + sumW6 T + sumW6 M + sumW6 I ≤ 88 := by
  have hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    have h := ab_14_pools_b6.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h x (hsubN x hx)
  have hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 62 := fun y hy => by
    have h := ab_14_pools_b6.2.1; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h y (hsubT y hy)
  have hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 62 := fun z hz => by
    have h := ab_14_pools_b6.2.2; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h z (hsubI z hz)
  have hTI60 := antichain_pair_le_60 hndT hndI hbT hbI hT_ac hI_ac hIT
  have hNI60 := antichain_pair_le_60 hndN hndI hbN hbI hN_ac hI_ac hIN
  have hT60 : sumW6 T ≤ 60 := by omega
  have hM_fb : isFishburnProp M := isFishburnProp_mono (fun y hy => List.mem_append_right _ hy) hfb
  have hMcap : sumW6 M ≤ 15 := by
    have hsum_le : ∀ (L : List Nat), L.Nodup → (∀ y ∈ L, y ∈ [3, 5, 9, 7, 11, 13]) →
        sumW6 L ≤ (if 3 ∈ L then 4 else 0) + (if 5 ∈ L then 4 else 0) +
                  (if 9 ∈ L then 4 else 0) + (if 7 ∈ L then 3 else 0) +
                  (if 11 ∈ L then 3 else 0) + (if 13 ∈ L then 3 else 0) := by
      intro L; induction L with
      | nil => intro _ _; simp [sumW6]
      | cons y ys ih =>
        intro hndL hsubL
        have hndL' := List.nodup_cons.mp hndL
        have hy := hsubL y List.mem_cons_self
        have hys := ih hndL'.2 (fun z hz => hsubL z (List.mem_cons_of_mem y hz))
        have hmono : ∀ (a : Nat), (if a ∈ ys then 1 else 0) ≤ (if a ∈ y :: ys then 1 else 0) := by
          intro a; by_cases h : a ∈ ys
          · simp [h]
          · simp [h]
        have hm3 := hmono 3; have hm5 := hmono 5; have hm9 := hmono 9
        have hm7 := hmono 7; have hm11 := hmono 11; have hm13 := hmono 13
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · have hne : 3 ∉ ys := hndL'.1
          have h1 : (if (3 : Nat) ∈ (3 : Nat) :: ys then 4 else 0) = 4 := by simp
          have h2 : (if (3 : Nat) ∈ ys then 4 else 0) = 0 := by simp [hne]
          have h3 : (if (5 : Nat) ∈ ys then 4 else 0) ≤ (if (5 : Nat) ∈ (3 : Nat) :: ys then 4 else 0) := by by_cases h : 5 ∈ ys <;> simp [h]
          have h4 : (if (9 : Nat) ∈ ys then 4 else 0) ≤ (if (9 : Nat) ∈ (3 : Nat) :: ys then 4 else 0) := by by_cases h : 9 ∈ ys <;> simp [h]
          have h5 : (if (7 : Nat) ∈ ys then 3 else 0) ≤ (if (7 : Nat) ∈ (3 : Nat) :: ys then 3 else 0) := by by_cases h : 7 ∈ ys <;> simp [h]
          have h6 : (if (11 : Nat) ∈ ys then 3 else 0) ≤ (if (11 : Nat) ∈ (3 : Nat) :: ys then 3 else 0) := by by_cases h : 11 ∈ ys <;> simp [h]
          have h7 : (if (13 : Nat) ∈ ys then 3 else 0) ≤ (if (13 : Nat) ∈ (3 : Nat) :: ys then 3 else 0) := by by_cases h : 13 ∈ ys <;> simp [h]
          change w6 3 + sumW6 ys ≤ _
          rw [show w6 3 = 4 from rfl]; omega
        · have hne : 5 ∉ ys := hndL'.1
          have h1 : (if (5 : Nat) ∈ (5 : Nat) :: ys then 4 else 0) = 4 := by simp
          have h2 : (if (5 : Nat) ∈ ys then 4 else 0) = 0 := by simp [hne]
          have h3 : (if (3 : Nat) ∈ ys then 4 else 0) ≤ (if (3 : Nat) ∈ (5 : Nat) :: ys then 4 else 0) := by by_cases h : 3 ∈ ys <;> simp [h]
          have h4 : (if (9 : Nat) ∈ ys then 4 else 0) ≤ (if (9 : Nat) ∈ (5 : Nat) :: ys then 4 else 0) := by by_cases h : 9 ∈ ys <;> simp [h]
          have h5 : (if (7 : Nat) ∈ ys then 3 else 0) ≤ (if (7 : Nat) ∈ (5 : Nat) :: ys then 3 else 0) := by by_cases h : 7 ∈ ys <;> simp [h]
          have h6 : (if (11 : Nat) ∈ ys then 3 else 0) ≤ (if (11 : Nat) ∈ (5 : Nat) :: ys then 3 else 0) := by by_cases h : 11 ∈ ys <;> simp [h]
          have h7 : (if (13 : Nat) ∈ ys then 3 else 0) ≤ (if (13 : Nat) ∈ (5 : Nat) :: ys then 3 else 0) := by by_cases h : 13 ∈ ys <;> simp [h]
          change w6 5 + sumW6 ys ≤ _
          rw [show w6 5 = 4 from rfl]; omega
        · have hne : 9 ∉ ys := hndL'.1
          have h1 : (if (9 : Nat) ∈ (9 : Nat) :: ys then 4 else 0) = 4 := by simp
          have h2 : (if (9 : Nat) ∈ ys then 4 else 0) = 0 := by simp [hne]
          have h3 : (if (3 : Nat) ∈ ys then 4 else 0) ≤ (if (3 : Nat) ∈ (9 : Nat) :: ys then 4 else 0) := by by_cases h : 3 ∈ ys <;> simp [h]
          have h4 : (if (5 : Nat) ∈ ys then 4 else 0) ≤ (if (5 : Nat) ∈ (9 : Nat) :: ys then 4 else 0) := by by_cases h : 5 ∈ ys <;> simp [h]
          have h5 : (if (7 : Nat) ∈ ys then 3 else 0) ≤ (if (7 : Nat) ∈ (9 : Nat) :: ys then 3 else 0) := by by_cases h : 7 ∈ ys <;> simp [h]
          have h6 : (if (11 : Nat) ∈ ys then 3 else 0) ≤ (if (11 : Nat) ∈ (9 : Nat) :: ys then 3 else 0) := by by_cases h : 11 ∈ ys <;> simp [h]
          have h7 : (if (13 : Nat) ∈ ys then 3 else 0) ≤ (if (13 : Nat) ∈ (9 : Nat) :: ys then 3 else 0) := by by_cases h : 13 ∈ ys <;> simp [h]
          change w6 9 + sumW6 ys ≤ _
          rw [show w6 9 = 4 from rfl]; omega
        · have hne : 7 ∉ ys := hndL'.1
          have h1 : (if (7 : Nat) ∈ (7 : Nat) :: ys then 3 else 0) = 3 := by simp
          have h2 : (if (7 : Nat) ∈ ys then 3 else 0) = 0 := by simp [hne]
          have h3 : (if (3 : Nat) ∈ ys then 4 else 0) ≤ (if (3 : Nat) ∈ (7 : Nat) :: ys then 4 else 0) := by by_cases h : 3 ∈ ys <;> simp [h]
          have h4 : (if (5 : Nat) ∈ ys then 4 else 0) ≤ (if (5 : Nat) ∈ (7 : Nat) :: ys then 4 else 0) := by by_cases h : 5 ∈ ys <;> simp [h]
          have h5 : (if (9 : Nat) ∈ ys then 4 else 0) ≤ (if (9 : Nat) ∈ (7 : Nat) :: ys then 4 else 0) := by by_cases h : 9 ∈ ys <;> simp [h]
          have h6 : (if (11 : Nat) ∈ ys then 3 else 0) ≤ (if (11 : Nat) ∈ (7 : Nat) :: ys then 3 else 0) := by by_cases h : 11 ∈ ys <;> simp [h]
          have h7 : (if (13 : Nat) ∈ ys then 3 else 0) ≤ (if (13 : Nat) ∈ (7 : Nat) :: ys then 3 else 0) := by by_cases h : 13 ∈ ys <;> simp [h]
          change w6 7 + sumW6 ys ≤ _
          rw [show w6 7 = 3 from rfl]; omega
        · have hne : 11 ∉ ys := hndL'.1
          have h1 : (if (11 : Nat) ∈ (11 : Nat) :: ys then 3 else 0) = 3 := by simp
          have h2 : (if (11 : Nat) ∈ ys then 3 else 0) = 0 := by simp [hne]
          have h3 : (if (3 : Nat) ∈ ys then 4 else 0) ≤ (if (3 : Nat) ∈ (11 : Nat) :: ys then 4 else 0) := by by_cases h : 3 ∈ ys <;> simp [h]
          have h4 : (if (5 : Nat) ∈ ys then 4 else 0) ≤ (if (5 : Nat) ∈ (11 : Nat) :: ys then 4 else 0) := by by_cases h : 5 ∈ ys <;> simp [h]
          have h5 : (if (9 : Nat) ∈ ys then 4 else 0) ≤ (if (9 : Nat) ∈ (11 : Nat) :: ys then 4 else 0) := by by_cases h : 9 ∈ ys <;> simp [h]
          have h6 : (if (7 : Nat) ∈ ys then 3 else 0) ≤ (if (7 : Nat) ∈ (11 : Nat) :: ys then 3 else 0) := by by_cases h : 7 ∈ ys <;> simp [h]
          have h7 : (if (13 : Nat) ∈ ys then 3 else 0) ≤ (if (13 : Nat) ∈ (11 : Nat) :: ys then 3 else 0) := by by_cases h : 13 ∈ ys <;> simp [h]
          change w6 11 + sumW6 ys ≤ _
          rw [show w6 11 = 3 from rfl]; omega
        · have hne : 13 ∉ ys := hndL'.1
          have h1 : (if (13 : Nat) ∈ (13 : Nat) :: ys then 3 else 0) = 3 := by simp
          have h2 : (if (13 : Nat) ∈ ys then 3 else 0) = 0 := by simp [hne]
          have h3 : (if (3 : Nat) ∈ ys then 4 else 0) ≤ (if (3 : Nat) ∈ (13 : Nat) :: ys then 4 else 0) := by by_cases h : 3 ∈ ys <;> simp [h]
          have h4 : (if (5 : Nat) ∈ ys then 4 else 0) ≤ (if (5 : Nat) ∈ (13 : Nat) :: ys then 4 else 0) := by by_cases h : 5 ∈ ys <;> simp [h]
          have h5 : (if (9 : Nat) ∈ ys then 4 else 0) ≤ (if (9 : Nat) ∈ (13 : Nat) :: ys then 4 else 0) := by by_cases h : 9 ∈ ys <;> simp [h]
          have h6 : (if (7 : Nat) ∈ ys then 3 else 0) ≤ (if (7 : Nat) ∈ (13 : Nat) :: ys then 3 else 0) := by by_cases h : 7 ∈ ys <;> simp [h]
          have h7 : (if (11 : Nat) ∈ ys then 3 else 0) ≤ (if (11 : Nat) ∈ (13 : Nat) :: ys then 3 else 0) := by by_cases h : 11 ∈ ys <;> simp [h]
          change w6 13 + sumW6 ys ≤ _
          rw [show w6 13 = 3 from rfl]; omega
    have hno : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ d ∈ M,
        isLt a b = true → isLt c d = true → isLt c b = false → isLt a d = false → False :=
      fun a ha b hb c hc d hd hab hcd hcb had => by
        rcases hM_fb a ha c hc with hl | hr
        · have := hl b hb hab; rw [hcb] at this; exact Bool.false_ne_true this
        · have := hr d hd hcd; rw [had] at this; exact Bool.false_ne_true this
    have hb1 : ¬(3 ∈ M ∧ 5 ∈ M ∧ 11 ∈ M ∧ 13 ∈ M) := fun ⟨h3, h5, h11, h13⟩ =>
      hno 3 h3 11 h11 5 h5 13 h13 (by decide) (by decide) (by decide) (by decide)
    have hb2 : ¬(3 ∈ M ∧ 9 ∈ M ∧ 7 ∈ M ∧ 13 ∈ M) := fun ⟨h3, h9, h7, h13⟩ =>
      hno 3 h3 7 h7 9 h9 13 h13 (by decide) (by decide) (by decide) (by decide)
    have hb3 : ¬(5 ∈ M ∧ 9 ∈ M ∧ 7 ∈ M ∧ 11 ∈ M) := fun ⟨h5, h9, h7, h11⟩ =>
      hno 5 h5 7 h7 9 h9 11 h11 (by decide) (by decide) (by decide) (by decide)
    have hsum := hsum_le M hndM (fun y hy => by
      have := hsubM y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    have hbool : ∀ (a b c d e f : Bool),
        ¬(a ∧ b ∧ e ∧ f) → ¬(a ∧ c ∧ d ∧ f) → ¬(b ∧ c ∧ d ∧ e) →
        (if a then 4 else 0) + (if b then 4 else 0) + (if c then 4 else 0) +
        (if d then 3 else 0) + (if e then 3 else 0) + (if f then 3 else 0) ≤ 15 := by decide
    have := hbool (decide (3 ∈ M)) (decide (5 ∈ M)) (decide (9 ∈ M))
                  (decide (7 ∈ M)) (decide (11 ∈ M)) (decide (13 ∈ M))
      (by simpa using hb1) (by simpa using hb2) (by simpa using hb3)
    simp only [decide_eq_true_eq] at this
    exact Nat.le_trans hsum this
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6, 8, 10, 12, 14] : List Nat) := fun y hy => by
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have := hsubN y (List.mem_of_mem_erase hy)
    simp only [List.mem_cons] at this ⊢; exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) := isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hU' : orSubA1 1 ([1] ++ S) = 1 := (orSubA1_eq_of_mem_iff 1 hmemN).trans hU
  have hcov := checkACCoverUnionF_sound 13 1 (ab_14Table.map Prod.fst) 7 [2, 4, 6, 8, 10, 12, 14] [1] S
    (by decide) ab_14_cover_ok hndS hsubS hdisjS hN_ac' hU'
  rcases hcov with hle | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
  have htab := ab_14_orbit_table_ok
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
  have hmatch := htab row hrowIn
  have hmeta := ab_14_meta_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
  let oi := row.2.1; let pi := row.2.2; let p := ab_14Perms.getD pi id
  have hpmem : p ∈ ab_14Perms := getD_mem_of_lt' ab_14Perms pi id hpi
  have hp : isPerm6 p := by
    have hv := ab_14Perms_valid; simp only [List.all_eq_true, Bool.and_eq_true] at hv
    exact isPerm6_of_checks p (List.all_eq_true.mpr (hv p hpmem).1.1.1) (List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr ((hv p hpmem).1.1.2 i hi)))
  have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx => by have := hbN x hx; omega
  have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy => by have := hbT y hy; omega
  have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz => by have := hbI z hz; omega
  have hM_lt64 : ∀ y ∈ M, y < 64 := fun y hy => mem_list_lt64 (by decide) (hsubM y hy)
  let pT := T.map (permMask6 p); let pM := M.map (permMask6 p); let pI := I.map (permMask6 p)
  have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
  have hpT_sub : ∀ y ∈ pT, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := fun y hy => by
    obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy; exact ab_14_stab_T p hpmem t (hsubT t htT)
  have hpM_nd : pM.Nodup := permMask6_nodup_of_lt64 p hp hndM hM_lt64
  have hpM_sub : ∀ y ∈ pM, y ∈ [3, 5, 7, 9, 11, 13] := fun y hy => by
    obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy; exact ab_14_stab_M p hpmem m (hsubM m hmM)
  have hw_pT : sumW6 pT = sumW6 T := sumW6_map_permMask6 p hp T hT_lt64
  have hw_pM : sumW6 pM = sumW6 M := sumW6_map_permMask6 p hp M hM_lt64
  have hpT_ac : isAntichainProp pT := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac
  have hpIM : ∀ z ∈ pI, ∀ y ∈ pM, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp m w (hM_lt64 m hmM) (hI_lt64 w hwI)]; exact hIM w hwI m hmM
  have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
  have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
  have hpI_ac : isAntichainProp pI := map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
  have hpIT : ∀ z ∈ pI, ∀ y ∈ pT, isComp y z = false := fun z hz y hy => by
    obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz; obtain ⟨t, htT, rfl⟩ := List.mem_map.mp hy
    rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]; exact hIT w hwI t htT
  have hmem_pN : ∀ z, z ∈ ab_14Orbits.getD oi [] ↔ z ∈ N.map (permMask6 p) := fun z => by
    constructor
    · intro hz; obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
      exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
    · intro hz; obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
      exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
  have hcases : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 := by omega
  rcases hcases with hoeq | hoeq | hoeq | hoeq | hoeq | hoeq | hoeq
  · have hN_orb : ∀ z, z ∈ ([1, 2] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2] : List Nat) = 20 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n0_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n0_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4] : List Nat) = 30 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 24, 32, 40, 48, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n1_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n1_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 2, 4, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 2, 4, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 2, 4, 8] : List Nat) = 40 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 32, 48] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n2_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 2, 4, 8] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n2_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 8] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 8] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 8] : List Nat) = 24 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 18, 20, 32, 34, 36, 48, 50, 52] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n3_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 8] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n3_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6] : List Nat) = 14 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n4_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n4_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 10] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 10] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 10] : List Nat) = 18 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n5_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 10] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n5_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN_orb : ∀ z, z ∈ ([1, 6, 10, 12] : List Nat) ↔ z ∈ N.map (permMask6 p) := fun z => by have := hmem_pN z; rw [hoeq] at this; exact this
    have hw_orb : sumW6 ([1, 6, 10, 12] : List Nat) = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (by decide) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hN_orb, sumW6_map_permMask6 p hp N hN_lt64]
    have _hwv : sumW6 ([1, 6, 10, 12] : List Nat) = 22 := rfl
    have hpI_sub : ∀ z ∈ pI, z ∈ [16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 56] := fun z hz => by
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      apply ab_14_n6_I_complete _ (ab_14_stab_I p hpmem w (hsubI w hwI))
      simp only [List.all_eq_true, Bool.not_eq_true']; intro x hx
      obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb x).mp hx)
      rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]; exact hIN w hwI u huN
    have hp_fb : isFishburnProp ([1, 6, 10, 12] ++ pT ++ pM) := by
      have hmap_fb := map_isFishburnProp_iso (fun a ha b hb => by
        have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with hnt | hm
          · exact (List.mem_append.mp hnt).elim (hN_lt64 x) (hT_lt64 x)
          · exact hM_lt64 x hm
        exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb; intro z; simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hN_orb _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u, huT, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hN_orb z).mp hzN); exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hzT; exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM; exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab_14_n6_bound pT pM pI hpT_nd hpT_sub hpM_nd hpM_sub hpI_nd hpI_sub hpT_ac hpI_ac hpIT hpIM hp_fb (by omega) (by omega) (by omega) (by omega)
    omega

end R3Exact

#print axioms R3Exact.h2_13_case_bound
#print axioms R3Exact.h2_14_case_bound
#print axioms R3Exact.h2_15_case_bound
#print axioms R3Exact.ab_13_case_bound
#print axioms R3Exact.ab_24_case_bound
#print axioms R3Exact.ab_14_case_bound

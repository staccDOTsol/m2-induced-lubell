/-
  R3Lambda6.lean - Assembles the unconditional zero-Mathlib Lean 4.37.1 proof of
  `lambda_6(M_2) <= 22/15` (`sumW6 F <= 88` for every Fishburn family F in B_6).
  Combines R3Sym, R3CoverSound, R3OrbitCover, R3SmallOrbitCover, R3Dispatch,
  R3SmallDispatch, and R3Core.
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

namespace R3Exact

-- ============================================================
-- Set-equality transport helpers
-- ============================================================

theorem sumW6_eq_of_mem_iff {A B : List Nat} (hndA : A.Nodup) (hndB : B.Nodup)
    (hiff : ∀ z, z ∈ A ↔ z ∈ B) : sumW6 A = sumW6 B := by
  have h1 := sumW6_sublist_le A B hndA (fun y hy => (hiff y).mp hy)
  have h2 := sumW6_sublist_le B A hndB (fun y hy => (hiff y).mpr hy)
  omega

theorem isAntichainProp_of_mem_iff {A B : List Nat}
    (hiff : ∀ z, z ∈ A ↔ z ∈ B) (hac : isAntichainProp A) : isAntichainProp B :=
  fun a ha b hb hne => hac a ((hiff a).mpr ha) b ((hiff b).mpr hb) hne

theorem isFishburnProp_of_mem_iff {A B : List Nat}
    (hiff : ∀ z, z ∈ A ↔ z ∈ B) (hfb : isFishburnProp A) : isFishburnProp B := by
  intro a ha c hc
  rcases hfb a ((hiff a).mpr ha) c ((hiff c).mpr hc) with h | h
  · left; intro b hb hab; exact h b ((hiff b).mpr hb) hab
  · right; intro d hd hcd; exact h d ((hiff d).mpr hd) hcd

theorem permMask6_nodup_of_lt64 (p : Nat → Nat) (hp : isPerm6 p) {L : List Nat}
    (hnd : L.Nodup) (hbnd : ∀ x ∈ L, x < 64) : (L.map (permMask6 p)).Nodup :=
  map_nodup_of_inj hnd (fun a ha b hb he => permMask6_inj p hp a b (hbnd a ha) (hbnd b hb) he)

theorem isPerm6_of_checks (p : Nat → Nat)
    (h1 : (List.range 6).all (fun i => p i < 6) = true)
    (h2 : (List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j))) = true) :
    isPerm6 p := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
             beq_iff_eq, decide_eq_true_eq] at h1 h2
  refine ⟨h1, fun i j hi hj he => ?_⟩
  rcases h2 i hi j hj with hne | heq
  · simp [he] at hne
  · exact heq

private theorem getD_mem_of_lt {α : Type} [Inhabited α] (L : List α) (i : Nat) (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ j =>
      simp only [List.length_cons] at hi
      exact List.mem_cons_of_mem x (ih j (by omega))

-- Extract isPerm6 from s4Perms
theorem s4Perms_isPerm6 (pi : Nat) (hpi : pi < s4Perms.length) :
    isPerm6 (s4Perms.getD pi id) := by
  have h1 := s4Perms_lt6
  have h2 := s4Perms_inj
  simp only [List.all_eq_true] at h1 h2
  have hmem : s4Perms.getD pi id ∈ s4Perms := getD_mem_of_lt s4Perms pi id hpi
  have h1' : ((List.range 6).all fun i => s4Perms.getD pi id i < 6) = true :=
    List.all_eq_true.mpr (h1 _ hmem)
  have h2' : ((List.range 6).all fun i => (List.range 6).all fun j =>
      !(s4Perms.getD pi id i == s4Perms.getD pi id j) || (i == j)) = true :=
    List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr (h2 _ hmem i hi))
  exact isPerm6_of_checks (s4Perms.getD pi id) h1' h2'

-- Helper: any member of outerT / innerM / i15Pool / pool is < 64
theorem mem_list_lt64 {L : List Nat} (hL : L.all (fun x => x < 64) = true)
    {x : Nat} (hx : x ∈ L) : x < 64 := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hL
  exact hL x hx

theorem mem_mapped_of_subset {p : Nat → Nat} {L Pool : List Nat}
    (hPool : Pool.all (fun x => L.contains (permMask6 p x)) = true)
    {x : Nat} (hx : x ∈ Pool) : permMask6 p x ∈ L := by
  simp only [List.all_eq_true, List.contains_iff_mem] at hPool
  exact hPool x hx

theorem filter_nodup_mem_iff_erase (L : List Nat) (x : Nat) (_hnd : L.Nodup) (hx : x ∈ L) :
    ∀ z, z ∈ (x :: L.erase x) ↔ z ∈ L := by
  intro z; constructor
  · intro hz
    rcases List.mem_cons.mp hz with rfl | he
    · exact hx
    · exact List.mem_of_mem_erase he
  · intro hz
    by_cases hzx : z = x
    · subst hzx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x ((List.mem_erase_of_ne hzx).mpr hz)

theorem erase_not_mem_self (L : List Nat) (x : Nat) (hnd : L.Nodup) :
    x ∉ L.erase x := fun h => ((List.Nodup.mem_erase_iff hnd).mp h).1 rfl

-- Helper: ab15Orbits[i] is Nodup and bounded < 64
theorem ab15Orbits_nodup (oi : Nat) (hoi : oi < 13) : (ab15Orbits.getD oi []).Nodup := by
  have h : (List.range 13).all (fun i =>
    let L := ab15Orbits.getD i []
    L.eraseDups.length == L.length) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have _ := h oi hoi
  have hall : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 ∨
              oi = 7 ∨ oi = 8 ∨ oi = 9 ∨ oi = 10 ∨ oi = 11 ∨ oi = 12 := by omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem ab15Certs_I_lt64 (oi : Nat) (hoi : oi < 13) :
    (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1.all (fun z => z < 64) = true := by
  have hall : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 ∨
              oi = 7 ∨ oi = 8 ∨ oi = 9 ∨ oi = 10 ∨ oi = 11 ∨ oi = 12 := by omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

-- Check that every row in ab15ACTable has valid (oi < 13, pi < 24) and I-pool of orb_oi
-- contains all of i15Pool elements incomparable with orb_oi!
-- Wait: for ab(1,5), every z in I is in i15Pool, and incomparable with N (in orb_oi).
-- Check directly that for every oi < 13, every z in i15Pool incomparable with ab15Orbits[oi]
-- lies in ab15Certs[oi].I!
theorem ab15Certs_I_complete :
    (List.range 13).all (fun oi =>
      let Nm := ab15Orbits.getD oi []
      let Iav := (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1
      i15Pool.all (fun z =>
        Nm.all (fun x => !isComp x z) |> fun ok => !ok || Iav.contains z)) = true := by
  decide

-- Exact ab(1,5) master theorem for ANY valid (N, T, M, I) with 1 in N, 31 in T, w(N) >= w(T)!
theorem ab15Certs_maxWT_eq (oi : Nat) (hoi : oi < 13) :
    (ab15Certs.getD oi (0, 0, [], .prune)).1 = sumW6 (ab15Orbits.getD oi []) := by
  have hall : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 3 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 ∨
              oi = 7 ∨ oi = 8 ∨ oi = 9 ∨ oi = 10 ∨ oi = 11 ∨ oi = 12 := by omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem ab15Certs_maxWI_18 (oi : Nat) (hoi : oi < 13) (hne3 : oi ≠ 3) :
    (ab15Certs.getD oi (0, 0, [], .prune)).2.1 = 18 := by
  have hall : oi = 0 ∨ oi = 1 ∨ oi = 2 ∨ oi = 4 ∨ oi = 5 ∨ oi = 6 ∨
              oi = 7 ∨ oi = 8 ∨ oi = 9 ∨ oi = 10 ∨ oi = 11 ∨ oi = 12 := by omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem innerM_sub_innerB4 : ∀ y ∈ innerM, y ∈ innerB4 := by
  have h : innerM.all (fun z => innerB4.contains z) = true := by decide
  simp only [List.all_eq_true, List.contains_iff_mem] at h
  exact h

theorem ab15_s4_fix_31 : ∀ q ∈ s4Perms, permMask6 q 31 = 31 := by
  have h : s4Perms.all (fun q => permMask6 q 31 == 31) = true := by decide
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h

theorem ab15_b6_bounds :
    ((31 :: outerT).all (fun z => (1 ≤ z) && (z ≤ 62)) = true) ∧
    (i15Pool.all (fun z => (1 ≤ z) && (z ≤ 62)) = true) := by decide

theorem ab15_meta_ok :
    ab15ACTable.all (fun r => (r.2.1 < 13) && (r.2.2 < s4Perms.length)) = true := by decide

theorem ab15_lt64_pools :
    ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat).all (fun x => x < 64) = true ∧
    (31 :: outerT).all (fun x => x < 64) = true ∧
    innerM.all (fun x => x < 64) = true ∧
    i15Pool.all (fun x => x < 64) = true := by decide

theorem ab15_cert3_I : (ab15Certs.getD 3 (0, 0, [], .prune)).2.2.1 = [32] := rfl
theorem ab15_cert3_maxWI : (ab15Certs.getD 3 (0, 0, [], .prune)).2.1 = 10 := rfl

theorem ab15_case_bound (N T M I : List Nat)
    (hndN : N.Nodup) (h1N : 1 ∈ N)
    (hsubN : ∀ x ∈ N, x ∈ ([1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat))
    (hN_ac : isAntichainProp N)
    (hU : orSubA1 1 N = 1)
    (hndT : T.Nodup) (h31T : 31 ∈ T)
    (hsubT : ∀ y ∈ T, y ∈ (31 :: outerT))
    (hT_ac : isAntichainProp T)
    (hndM : M.Nodup) (hsubM : ∀ y ∈ M, y ∈ innerM)
    (hndI : I.Nodup) (hsubI : ∀ z ∈ I, z ∈ i15Pool)
    (hI_ac : isAntichainProp I)
    (hIN : ∀ z ∈ I, ∀ x ∈ N, isComp x z = false)
    (hIT : ∀ z ∈ I, ∀ y ∈ T, isComp y z = false)
    (hIM : ∀ z ∈ I, ∀ y ∈ M, isComp y z = false)
    (hfb : isFishburnProp (N ++ T ++ M))
    (hwNT : sumW6 T ≤ sumW6 N) :
    sumW6 N + sumW6 T + sumW6 M + sumW6 I ≤ 88 := by
  -- Step 1: Bound M <= 26 (by maxM_b4_le_26) and I <= 18 (by lym_I15)
  have hM_fb : isFishburnProp M :=
    isFishburnProp_mono (fun y hy => List.mem_append_right _ hy) hfb
  have hM_b4 : ∀ y ∈ M, y ∈ innerB4 := fun y hy => innerM_sub_innerB4 y (hsubM y hy)
  have hM26 : sumW6 M ≤ 26 := maxM_b4_le_26 M hndM hM_b4 hM_fb
  have hI18 : sumW6 I ≤ 18 := lym_I15 I hndI hsubI hI_ac
  -- Step 2: Check antichain completeness against ab15ACTable (cap = 22)
  let S := N.erase 1
  have hndS : S.Nodup := hndN.erase 1
  have hsubS : ∀ y ∈ S, y ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] : List Nat) := by
    intro y hy
    have hne : y ≠ 1 := ((List.Nodup.mem_erase_iff hndN).mp hy).1
    have hyN := List.mem_of_mem_erase hy
    have := hsubN y hyN
    simp only [List.mem_cons] at this ⊢
    exact this.resolve_left hne
  have hdisjS : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact erase_not_mem_self N 1 hndN hy
  have hmemN := filter_nodup_mem_iff_erase N 1 hndN h1N
  have hN_ac' : isAntichainProp ([1] ++ S) :=
    isAntichainProp_of_mem_iff (fun z => (hmemN z).symm) hN_ac
  have hU' : orSubA1 1 ([1] ++ S) = 1 := by
    have heq : orSubA1 1 ([1] ++ S) = orSubA1 1 N := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [orSubA1, orSubA1]
      have htb : ∀ (L : List Nat),
          (L.foldl (fun a x => if isSub x 1 then a ||| x else a) 0).testBit k =
          L.any (fun x => isSub x 1 && x.testBit k) := by
        intro L
        have hgen : ∀ (acc : Nat),
            (L.foldl (fun a x => if isSub x 1 then a ||| x else a) acc).testBit k =
            (acc.testBit k || L.any (fun x => isSub x 1 && x.testBit k)) := by
          induction L with
          | nil => intro acc; simp
          | cons a as ih =>
            intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
            by_cases ha : isSub a 1 = true <;> simp [ha, Nat.testBit_or, Bool.or_assoc]
        simpa [Nat.zero_testBit] using hgen 0
      rw [htb, htb]
      cases h1 : ([1] ++ S).any (fun x => isSub x 1 && x.testBit k)
      · cases h2 : N.any (fun x => isSub x 1 && x.testBit k)
        · rfl
        · obtain ⟨z, hz, hp⟩ := List.any_eq_true.mp h2
          have : ([1] ++ S).any (fun x => isSub x 1 && x.testBit k) = true :=
            List.any_eq_true.mpr ⟨z, (hmemN z).mpr hz, hp⟩
          rw [h1] at this; exact absurd this (by decide)
      · obtain ⟨z, hz, hp⟩ := List.any_eq_true.mp h1
        exact (List.any_eq_true.mpr ⟨z, (hmemN z).mp hz, hp⟩).symm
    exact heq.trans hU
  have hcov := checkACCoverUnionF_sound 22 1 (ab15ACTable.map (fun r => 1 :: r.1)) 15
    [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] [1] S
    (by decide) ab_15_cover_ok hndS hsubS hdisjS hN_ac' hU'
  rcases hcov with hle22 | ⟨rowMem, hrowM, hrowIff⟩
  · have hN_eq : sumW6 ([1] ++ S) = sumW6 N :=
      sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self N 1 hndN, hndS⟩) hndN hmemN
    omega
  · -- Step 3: Pull matching row from ab15ACTable and apply S_4 perm to land on ab15Orbits[oi]
    obtain ⟨row, hrowIn, rfl⟩ := List.mem_map.mp hrowM
    have htab := ab15_orbit_table_ok
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at htab
    have hmatch := htab row hrowIn
    let oi := row.2.1
    let pi := row.2.2
    let p := s4Perms.getD pi id
    have hmeta := ab15_meta_ok
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmeta
    obtain ⟨hoi, hpi⟩ := hmeta row hrowIn
    have hp : isPerm6 p := s4Perms_isPerm6 pi hpi
    have hpmem : p ∈ s4Perms := getD_mem_of_lt s4Perms pi id hpi
    -- Map N, T, M, I by permMask6 p
    have hN_lt64 : ∀ x ∈ N, x < 64 := fun x hx =>
      mem_list_lt64 ab15_lt64_pools.1 (hsubN x hx)
    have hT_lt64 : ∀ y ∈ T, y < 64 := fun y hy =>
      mem_list_lt64 ab15_lt64_pools.2.1 (hsubT y hy)
    have hM_lt64 : ∀ y ∈ M, y < 64 := fun y hy =>
      mem_list_lt64 ab15_lt64_pools.2.2.1 (hsubM y hy)
    have hI_lt64 : ∀ z ∈ I, z < 64 := fun z hz =>
      mem_list_lt64 ab15_lt64_pools.2.2.2 (hsubI z hz)
    let pT := T.map (permMask6 p)
    let pTS := pT.erase 31
    let pM := M.map (permMask6 p)
    let pI := I.map (permMask6 p)
    let orbN := ab15Orbits.getD oi []
    have h31_fix : permMask6 p 31 = 31 := ab15_s4_fix_31 p hpmem
    have hpT_nd : pT.Nodup := permMask6_nodup_of_lt64 p hp hndT hT_lt64
    have h31_pT : 31 ∈ pT := List.mem_map.mpr ⟨31, h31T, h31_fix⟩
    have hpTS_nd : pTS.Nodup := hpT_nd.erase 31
    have hpTS_sub : ∀ y ∈ pTS, y ∈ outerT := by
      intro y hy
      have hne : y ≠ 31 := ((List.Nodup.mem_erase_iff hpT_nd).mp hy).1
      obtain ⟨t, htT, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hy)
      have ht := hsubT t htT
      rcases List.mem_cons.mp ht with rfl | htO
      · exact absurd h31_fix hne
      · have hO := permMask6_s4_outerT
        simp only [List.all_eq_true, List.contains_iff_mem] at hO
        exact hO p hpmem t htO
    have hpM_nd : pM.Nodup := permMask6_nodup_of_lt64 p hp hndM hM_lt64
    have hpM_sub : ∀ y ∈ pM, y ∈ innerM := by
      intro y hy
      obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy
      have hIM := permMask6_s4_innerM
      simp only [List.all_eq_true, List.contains_iff_mem] at hIM
      exact hIM p hpmem m (hsubM m hmM)
    have hpI_nd : pI.Nodup := permMask6_nodup_of_lt64 p hp hndI hI_lt64
    have hpI_sub : ∀ z ∈ pI, z ∈ (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1 := by
      intro z hz
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      have hI15 := permMask6_s4_i15
      simp only [List.all_eq_true, List.contains_iff_mem] at hI15
      have hpw_pool : permMask6 p w ∈ i15Pool := hI15 p hpmem w (hsubI w hwI)
      have hcomp_ok : orbN.all (fun x => !isComp x (permMask6 p w)) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']
        intro x hxOrb
        have hxMapped : x ∈ (1 :: row.1).map (permMask6 p) := hmatch.2 x hxOrb
        obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp hxMapped
        have huN : u ∈ N := (hmemN u).mp ((hrowIff u).mpr huRow)
        rw [permMask6_isComp p hp u w (hN_lt64 u huN) (hI_lt64 w hwI)]
        exact hIN w hwI u huN
      have hIC := ab15Certs_I_complete
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                 List.contains_iff_mem] at hIC
      rcases hIC oi hoi (permMask6 p w) hpw_pool with hfalse | hin
      · rw [hcomp_ok] at hfalse; cases hfalse
      · exact hin
    have hmem_pT := filter_nodup_mem_iff_erase pT 31 hpT_nd h31_pT
    have hmem_pN : ∀ z, z ∈ orbN ↔ z ∈ N.map (permMask6 p) := by
      intro z; constructor
      · intro hz
        obtain ⟨u, huRow, rfl⟩ := List.mem_map.mp (hmatch.2 z hz)
        exact List.mem_map.mpr ⟨u, (hmemN u).mp ((hrowIff u).mpr huRow), rfl⟩
      · intro hz
        obtain ⟨u, huN, rfl⟩ := List.mem_map.mp hz
        exact hmatch.1 (permMask6 p u) (List.mem_map.mpr ⟨u, (hrowIff u).mp ((hmemN u).mpr huN), rfl⟩)
    -- Weight equalities
    have hw_pN : sumW6 orbN = sumW6 N := by
      rw [sumW6_eq_of_mem_iff (ab15Orbits_nodup oi hoi) (permMask6_nodup_of_lt64 p hp hndN hN_lt64) hmem_pN,
          sumW6_map_permMask6 p hp N hN_lt64]
    have hw_pT : sumW6 (31 :: pTS) = sumW6 T := by
      rw [sumW6_eq_of_mem_iff (List.nodup_cons.mpr ⟨erase_not_mem_self pT 31 hpT_nd, hpTS_nd⟩) hpT_nd hmem_pT,
          sumW6_map_permMask6 p hp T hT_lt64]
    have hw_pM : sumW6 pM = sumW6 M := sumW6_map_permMask6 p hp M hM_lt64
    have hw_pI : sumW6 pI = sumW6 I := sumW6_map_permMask6 p hp I hI_lt64
    -- Every orb has maxWT = sumW6 orbN and (maxWI = 18 or oi = 3 with Iav = [32])
    have hmaxWT_eq : (ab15Certs.getD oi (0, 0, [], .prune)).1 = sumW6 orbN := ab15Certs_maxWT_eq oi hoi
    have hTcap : sumW6 (31 :: pTS) ≤ (ab15Certs.getD oi (0, 0, [], .prune)).1 := by
      rw [hmaxWT_eq, hw_pT, hw_pN]; exact hwNT
    have hIcap : sumW6 pI ≤ (ab15Certs.getD oi (0, 0, [], .prune)).2.1 := by
      by_cases h3 : oi = 3
      · have hsub32 : ∀ z ∈ pI, z ∈ [32] := fun z hz => by
          have := hpI_sub z hz; rw [h3, ab15_cert3_I] at this; exact this
        have hle32 : sumW6 pI ≤ 10 := sumW6_sublist_le pI [32] hpI_nd hsub32
        rw [h3, ab15_cert3_maxWI]; exact hle32
      · rw [ab15Certs_maxWI_18 oi hoi h3, hw_pI]; exact hI18
    have hTI_ac : isAntichainProp (T ++ I) := by
      intro a ha b hb hne
      rcases List.mem_append.mp ha with haT | haI <;> rcases List.mem_append.mp hb with hbT | hbI
      · exact hT_ac a haT b hbT hne
      · exact hIT b hbI a haT
      · rw [isComp_symm]; exact hIT a haI b hbT
      · exact hI_ac a haI b hbI hne
    have hTI_nd : (T ++ I).Nodup := by
      rw [List.nodup_append]
      refine ⟨hndT, hndI, fun a haT _ haI he => ?_⟩
      subst he
      have h := hIT a haI a haT
      simp [isComp, isSub_refl] at h
    have hTI_b6 : ∀ x ∈ T ++ I, 1 ≤ x ∧ x ≤ 62 := by
      intro x hx
      have hc := ab15_b6_bounds
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_append.mp hx with h | h
      · exact hc.1 x (hsubT x h)
      · exact hc.2 x (hsubI x h)
    have hTI60 : sumW6 (31 :: pTS) + sumW6 pI ≤ 60 := by
      have := lym_antichain6 (T ++ I) hTI_nd hTI_b6 hTI_ac
      rw [sumW6_append] at this; omega
    have hpT_ac : isAntichainProp (31 :: pTS) :=
      isAntichainProp_of_mem_iff (fun z => (hmem_pT z).symm)
        (map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hT_lt64 a ha) (hT_lt64 b hb)) hT_ac)
    have hpI_ac : isAntichainProp pI :=
      map_isAntichainProp (fun a ha b hb => permMask6_isComp p hp a b (hI_lt64 a ha) (hI_lt64 b hb)) hI_ac
    have hpIT : ∀ z ∈ pI, ∀ y ∈ (31 :: pTS), isComp y z = false := by
      intro z hz y hy
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      obtain ⟨t, htT, rfl⟩ := List.mem_map.mp ((hmem_pT y).mp hy)
      rw [permMask6_isComp p hp t w (hT_lt64 t htT) (hI_lt64 w hwI)]
      exact hIT w hwI t htT
    have hpIM : ∀ z ∈ pI, ∀ y ∈ pM, isComp y z = false := by
      intro z hz y hy
      obtain ⟨w, hwI, rfl⟩ := List.mem_map.mp hz
      obtain ⟨m, hmM, rfl⟩ := List.mem_map.mp hy
      rw [permMask6_isComp p hp m w (hM_lt64 m hmM) (hI_lt64 w hwI)]
      exact hIM w hwI m hmM
    have hp_fb : isFishburnProp (orbN ++ (31 :: pTS) ++ pM) := by
      have hmap_fb : isFishburnProp ((N ++ T ++ M).map (permMask6 p)) :=
        map_isFishburnProp_iso (fun a ha b hb => by
          have hlt64 : ∀ x ∈ N ++ T ++ M, x < 64 := fun x hx => by
            rcases List.mem_append.mp hx with hnt | hm
            · rcases List.mem_append.mp hnt with hn | ht
              · exact hN_lt64 x hn
              · exact hT_lt64 x ht
            · exact hM_lt64 x hm
          exact permMask6_isLt p hp a b (hlt64 a ha) (hlt64 b hb)) hfb
      apply isFishburnProp_of_mem_iff _ hmap_fb
      intro z
      simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, (huN | huT) | huM, rfl⟩
        · exact Or.inl (Or.inl ((hmem_pN _).mpr (List.mem_map.mpr ⟨u, huN, rfl⟩)))
        · exact Or.inl (Or.inr ((hmem_pT _).mpr (List.mem_map.mpr ⟨u, huT, rfl⟩)))
        · exact Or.inr (List.mem_map.mpr ⟨u, huM, rfl⟩)
      · rintro ((hzN | hzT) | hzM)
        · obtain ⟨u, huN, rfl⟩ := List.mem_map.mp ((hmem_pN z).mp hzN)
          exact ⟨u, Or.inl (Or.inl huN), rfl⟩
        · obtain ⟨u, huT, rfl⟩ := List.mem_map.mp ((hmem_pT z).mp hzT)
          exact ⟨u, Or.inl (Or.inr huT), rfl⟩
        · obtain ⟨u, huM, rfl⟩ := List.mem_map.mp hzM
          exact ⟨u, Or.inr huM, rfl⟩
    have hres := ab15_orbit_bound oi hoi pTS pM pI
      hpTS_nd hpTS_sub hpM_nd hpM_sub hpI_nd hpI_sub
      hpT_ac hpI_ac hpIT hpIM hp_fb hTcap (by rw [hw_pM]; exact hM26) hIcap hTI60
    rw [hw_pN, hw_pT, hw_pM, hw_pI] at hres
    exact hres

end R3Exact
